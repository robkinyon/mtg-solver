import Mtg.Turn

/-! The one strategy: which of the legal moves is made. Reviewed by a person.

It is asked again before each move and remembers nothing, so what it is in the middle of is read
from the view. With priority it makes the first of these it can: finish the opponent, answer what
they are doing, clear a blocker, play a land, pump, cast a creature, burn, pass. Mana is made for
a spell or ability one land at a time, when it is to be used.

The creatures are chosen afresh before each move, the mana in the pool counting. Making mana for a
cast and casting it are one action (CR 601.2), so no land is played while the pool holds mana. A
land that is wanted once a creature has been cast is played before the next; MANA-1.3 shows that the
same creatures come out all the same. -/

namespace Mtg

open TurnGame

/-! ## Mana -/

/-- The ability the strategy makes mana with: tapping for one mana of this colour. -/
def tapAbility (color : Color) : Ability := ⟨[.tap], .addMana [color], rfl⟩

/-- The colours the card can be tapped for. -/
def Card.taps (card : Card) : List Color :=
  Color.all.filter fun color => decide (tapAbility color ∈ card.abilities)

/-- The untapped lands that can be tapped for mana, in card order; among lands of one card, the
lower number first, as they stand on the battlefield. -/
def untappedLands (battlefield : List Permanent) : List Permanent :=
  (battlefield.filter fun permanent =>
    permanent.card.isLand && !permanent.card.taps.isEmpty && !permanent.tapped).mergeSort
      fun first second => first.card.le second.card

/-- What these lands can give, as sources of mana. -/
def sources (lands : List Permanent) : List (List Color) := lands.map (·.card.taps)

/-- The mana to be had: what is in the pool and what the untapped lands can make. -/
def available (battlefield : List Permanent) (pool : List Color) : List (List Color) :=
  pool.map ([·]) ++ sources (untappedLands battlefield)

/-- What of a cost is still to be made, when the pool holds what has been made for it: its
letters not yet in the pool, and the generic mana the rest of the pool does not cover. -/
def still (cost : ManaCost) (pool : List Color) : ManaCost :=
  let colored := pool.foldl List.erase cost.colored
  ⟨cost.generic - (pool.length - (cost.colored.length - colored.length)), colored⟩

/-- The next land to tap for `need`, and for which colour: for its first letter, or else for a
generic mana, the first untapped land in card order that makes it and leaves all still to be paid
payable, `others` being what else must stay payable. A generic mana is made in the first colour
the land makes. `none` when nothing is needed. -/
def tapFor (others need : ManaCost) (lands : List Permanent) : Option (Nat × Color) :=
  match need.colored with
  | color :: colored =>
    (lands.find? fun land => decide (color ∈ land.card.taps) &&
      payable ⟨need.generic + others.generic, colored ++ others.colored⟩
        (sources (lands.erase land))).map fun land => (land.number, color)
  | [] =>
    if need.generic = 0 then none
    else
      (lands.find? fun land =>
        payable ⟨need.generic - 1 + others.generic, others.colored⟩
          (sources (lands.erase land))).bind fun land =>
            land.card.taps.head?.map ((land.number, ·))

/-! ## Spells and abilities -/

/-- A spell to cast or an ability to activate, and where to aim it. -/
inductive Use where
  | spell (card : Card) (target : Option Target)
  | ability (number : Nat) (ability : Ability) (target : Target)

def Use.cost : Use → ManaCost
  | .spell card _ => card.cost
  | .ability _ used _ => used.cost.mana

/-- The untapped lands that can make mana for it: all but a land whose own ability it is. -/
def Use.lands (view : View) : Use → List Permanent
  | .spell .. => untappedLands view.battlefield
  | .ability number _ _ => (untappedLands view.battlefield).filter (·.number ≠ number)

/-- Whether its cost can be paid now, leaving `hold` payable. -/
def Use.payable (hold : ManaCost) (view : View) (use : Use) : Bool :=
  Mtg.payable (use.cost.add hold) (view.pool.map ([·]) ++ sources (use.lands view)) &&
    match use with
    | .spell .. => true
    | .ability number used _ =>
      match lookup view.battlefield number with
      | none => false
      | some permanent =>
        !(pay (used.cost.filter fun component => !(component matches .mana _))
          (some permanent) []).isEmpty

/-- What the strategy wants to do next: a particular move, or a use, paying from the pool in
whichever way the rules list first. -/
inductive Aim where
  | make (move : Move)
  | perform (use : Use)

def Aim.is : Aim → Move → Bool
  | .make wanted, move => decide (move = wanted)
  | .perform (.spell card target), .cast other _ at_ => decide (other = card ∧ at_ = target)
  | .perform (.ability number ability target), .activate other used _ at_ =>
    decide (other = number ∧ used = ability ∧ at_ = some target)
  | .perform _, _ => false

/-- Making the next mana for a use, or the use itself once its mana is made. -/
def toward (others : ManaCost) (view : View) (use : Use) : Aim :=
  match tapFor others (still use.cost view.pool) (use.lands view) with
  | some (number, color) => .make (.activate number (tapAbility color) [] none)
  | none => .perform use

/-! ## Creatures on the battlefield, and cards held -/

/-- In card order; among permanents of one card, the lower number first, as they stand. -/
def inCardOrder (permanents : List Permanent) : List Permanent :=
  permanents.mergeSort fun first second => first.card.le second.card

/-- The strongest: highest power, then card order, then lowest number. -/
def strongest (permanents : List Permanent) : Option Permanent :=
  ((inCardOrder permanents).mergeSort fun first second =>
    decide (second.power ≤ first.power)).head?

/-- Whether so much damage kills it. -/
def killable (damage : Nat) (permanent : Permanent) : Bool :=
  decide (permanent.toughness - permanent.damage ≤ damage)

def creaturesAmong (battlefield : List Permanent) : List Permanent :=
  battlefield.filter (·.card.isCreature)

/-- The instants held, in card order. -/
def instants (view : View) : List Card :=
  (view.hand.filter (·.kind matches .instant)).mergeSort Card.le

/-- The player's permanents, in card order, each with each of its abilities. -/
def abilitiesOf (permanents : List Permanent) : List (Permanent × Ability) :=
  (inCardOrder permanents).flatMap fun permanent =>
    permanent.card.abilities.map (permanent, ·)

/-! ## The steps with priority -/

/-- 1. Damage that takes the opponent's life to 0: instants first, then abilities. -/
def finishes (view : View) : List Use :=
  let opponent := Target.player view.side.other
  let kills (effect : Option Effect) : Bool :=
    match effect with
    | some (.damage amount) => decide (view.theirLife ≤ amount)
    | _ => false
  ((instants view).filter (kills ·.effect)).map (.spell · (some opponent))
    ++ ((abilitiesOf view.battlefield).filter fun entry => kills (some entry.2.effect)).map
      fun (permanent, ability) => .ability permanent.number ability opponent

/-- The strongest creature of the opponent that the effect destroys or can kill. -/
def victim (view : View) (effect : Effect) : Option Permanent :=
  strongest ((creaturesAmong view.theirBattlefield).filter fun creature =>
    match effect with
    | .destroy _ => effect.reaches creature
    | .damage amount => killable amount creature
    | _ => false)

/-- 2. An instant held that destroys or can kill a creature of theirs, or else a creature with a
sacrifice ability whose damage can kill one. -/
def answers (view : View) : List Use :=
  (instants view).filterMap (fun card =>
      card.effect.bind fun effect =>
        (victim view effect).map fun creature =>
          .spell card (some (.permanent creature.number)))
    ++ (abilitiesOf (creaturesAmong view.battlefield)).filterMap fun (permanent, ability) =>
      if .sacrifice ∈ ability.cost ∧ ability.effect matches .damage _ then
        (victim view ability.effect).map fun creature =>
          .ability permanent.number ability (.permanent creature.number)
      else none

/-- Whether to answer: something is on the stack, or creatures of the opponent are attacking. -/
def threatened (view : View) : Bool :=
  !view.stack.isEmpty ||
    (decide (view.active ≠ view.side) &&
      (creaturesAmong view.theirBattlefield).any (·.number ∈ view.attackers))

/-- 3. Whether to clear a blocker: in the player's own first main, with something to attack with
and an untapped creature in the way. -/
def clearing (view : View) : Bool :=
  decide (view.active = view.side) && view.phase matches .firstMain && view.stack.isEmpty &&
    view.battlefield.any Permanent.attacks &&
    (creaturesAmong view.theirBattlefield).any (!·.tapped)

/-- What comes before playing a land. -/
def urgent (view : View) : List Use :=
  finishes view ++ if threatened view || clearing view then answers view else []

/-- 5. The pump spells for the first attacker, or on the opponent's turn the first blocker. -/
def pumps (view : View) : List Use :=
  if view.phase matches .blockers ∧ view.stack.isEmpty then
    let fighting := (creaturesAmong view.battlefield).filter fun creature =>
      if view.active = view.side then decide (creature.number ∈ view.attackers)
      else view.blocks.any (·.1 = creature.number)
    match (inCardOrder fighting).head? with
    | none => []
    | some creature =>
      ((instants view).filter fun card => card.effect matches some (.pump ..)).map
        (.spell · (some (.permanent creature.number)))
  else []

/-- 7. In a second main, the damage spells, each at the strongest creature it can kill, or else at
the opponent. -/
def burns (view : View) : List Use :=
  if view.phase matches .secondMain ∧ view.stack.isEmpty then
    (instants view).filterMap fun card =>
      match card.effect with
      | some (.damage amount) =>
        some (.spell card (some (match victim view (.damage amount) with
          | some creature => .permanent creature.number
          | none => .player view.side.other)))
      | _ => none
  else []

/-! ## Creatures -/

/-- The costs of these cards added together. -/
def combined (cards : List Card) : ManaCost :=
  ⟨(cards.map (·.cost.generic)).sum, cards.flatMap (·.cost.colored)⟩

def creatureCards (view : View) : List Card := view.hand.filter Card.isCreature

/-- The order creatures are chosen and cast in: highest power, then lowest total cost, then card
order. -/
def castsFirst (first second : Card) : Bool :=
  decide (second.power < first.power) ||
    (decide (first.power = second.power) &&
      (decide (first.cost.total < second.cost.total) ||
        (decide (first.cost.total = second.cost.total) && first.le second)))

/-- Each card in turn whose cost, combined with those already chosen and the held one, can be
paid. -/
def pick (mana : List (List Color)) (hold : ManaCost) (chosen : List Card) :
    List Card → List Card
  | [] => []
  | card :: rest =>
    if payable ((combined (chosen ++ [card])).add hold) mana then
      card :: pick mana hold (chosen ++ [card]) rest
    else pick mana hold chosen rest

/-- 6. The creatures to cast, in order, in the player's own second main with the stack empty. The
lands are not put in order when there is no creature to choose. -/
def chosen (hold : ManaCost) (view : View) : List Card :=
  if view.phase matches .secondMain ∧ view.active = view.side ∧ view.stack.isEmpty then
    match (creatureCards view).mergeSort castsFirst with
    | [] => []
    | cards => pick (available view.battlefield view.pool) hold [] cards
  else []

/-! ## Lands -/

/-- Whether a land is wanted, in a main phase: some creature of `own`, the player's deck, could
not be paid for, or the creatures held could not all be paid for at once. -/
def wanted (own : List Card) (view : View) : Bool :=
  let lands := sources (untappedLands view.battlefield)
  view.phase.isMain && (own.any (fun card => !payable card.cost lands)
    || !payable (combined (creatureCards view)) lands)

/-- `a × (d + 1) + m` for the creature cards `held`, with `land` counted as if on the battlefield
beside the sources `untapped`. -/
def landScore (held : List Card) (untapped : List (List Color)) (land : Card) : Nat :=
  let lands := land.taps :: untapped
  let alone := held.countP fun card => payable card.cost lands
  let letters := held.flatMap (·.cost.colored)
  let matched := (Color.all.map fun color =>
    min (lands.countP (color ∈ ·)) (letters.count color)).sum
  alone * (letters.length + 1) + matched

/-- Whether `first` is a land play no worse than `second`: by score, then card order. -/
def betterLand (held : List Card) (untapped : List (List Color)) (first second : Move) : Bool :=
  match first, second with
  | .land a, .land b =>
    let score := landScore held untapped
    decide (score b < score a) || (decide (score a = score b) && a.le b)
  | _, _ => true

/-- Whether the move plays a land that has a mana ability; no other land is played. -/
def Move.playsSource : Move → Bool
  | .land card => !card.makes.isEmpty
  | _ => false

/-- 4. The land play to make, if one is to be made. -/
def landMove (own : List Card) (view : View) (moves : List Move) : Option Move :=
  if view.pool.isEmpty && wanted own view then
    ((moves.filter Move.playsSource).mergeSort
      (betterLand (creatureCards view) (sources (untappedLands view.battlefield)))).head?
  else none

/-! ## Choosing -/

/-- Whether the player's own spell or ability is the next to resolve. -/
def waiting (view : View) : Bool :=
  match view.stack with
  | .spell controller .. :: _ | .ability controller .. :: _ => decide (controller = view.side)
  | [] => false

/-- What to do with priority. -/
def priorityAim (own : List Card) (hold : ManaCost) (view : View) (moves : List Move) : Aim :=
  if waiting view then .make .pass
  else
    match (urgent view).find? (Use.payable hold view) with
    | some use => toward hold view use
    | none =>
      match landMove own view moves with
      | some land => .make land
      | none =>
        match (pumps view).find? (Use.payable hold view) with
        | some use => toward hold view use
        | none =>
          match chosen hold view with
          | card :: rest => toward ((combined rest).add hold) view (.spell card none)
          | [] =>
            match (burns view).find? (Use.payable hold view) with
            | some use => toward hold view use
            | none => .make .pass

/-- Every creature that may attack does. -/
def attackAim (view : View) : Aim :=
  match view.battlefield.find? Permanent.attacks with
  | some creature => .make (.attack creature.number)
  | none => .make .done

/-- Attackers in card order are paired with blockers in card order, one each. -/
def blockAim (view : View) : Aim :=
  let attackers := inCardOrder ((creaturesAmong view.theirBattlefield).filter fun creature =>
    decide (creature.number ∈ view.attackers) && !view.blocks.any (·.2 = creature.number))
  let blockers := inCardOrder ((creaturesAmong view.battlefield).filter fun creature =>
    !creature.tapped && !view.blocks.any (·.1 = creature.number))
  match blockers, attackers with
  | blocker :: _, attacker :: _ => .make (.block blocker.number attacker.number)
  | _, _ => .make .done

/-- The last card in card order. -/
def discardAim (view : View) : Aim :=
  match (view.hand.mergeSort Card.le).getLast? with
  | some card => .make (.discard card)
  | none => .make .done

/-- What to do next. Its own blocks are one to an attacker, so it has no damage to divide: asked
to, it takes the first way. -/
def aim (own : List Card) (hold : ManaCost) (view : View) (moves : List Move) : Aim :=
  match view.stage with
  | .priority _ => priorityAim own hold view moves
  | .attacking => attackAim view
  | .blocking => blockAim view
  | .discarding => discardAim view
  | .dividing => .make .done

/-- Whether `hold`, if it can be paid before the move, can be paid after it. -/
def keeps (hold : ManaCost) (view : View) (move : Move) : Bool :=
  !payable hold (available view.battlefield view.pool) ||
    match move with
    | .cast _ spent _ =>
      payable hold (available view.battlefield (spent.foldl List.erase view.pool))
    | .activate number ability spent _ =>
      match useAbility view.battlefield view.pool number ability spent with
      | some used => payable hold (available used.battlefield used.pool)
      | none => true
    | _ => true

/-- The strategy of a player whose own deck holds the creature cards `own`, who holds the cost
`hold` back. It makes the first legal move that does what it wants and keeps the held cost
payable, and passes if there is none. The last fallback is for moves that are not this game's.

What is wanted is worked out once, before the moves are looked through.

Not inlined, so that the coverage check sees it run. -/
@[noinline] def strategy (own : List Card) (hold : ManaCost) : Strategy View Move :=
  fun view moves nonEmpty =>
    let wanted := aim own hold view moves
    match found : (moves.find? fun move => wanted.is move && keeps hold view move).or
        (moves.find? (· = .pass)) with
    | some move => ⟨move, by
        rcases Option.or_eq_some_iff.mp found with found | ⟨_, found⟩
        · exact List.mem_of_find?_eq_some found
        · exact List.mem_of_find?_eq_some found⟩
    | none => ⟨moves.head nonEmpty, List.head_mem nonEmpty⟩

end Mtg
