import Mtg.Turn

/-! The one strategy: which of the legal moves is made. Reviewed by a person.

It is asked again before each move and remembers nothing, so what it is in the middle of is read
from the view. With priority it makes the first of these it can: finish the opponent, answer what
they are doing, clear a blocker, ready a pump, pump, cast a mana spell, cast a creature, burn,
play a land, pass. A spell or ability counts when it can be paid with the sources and the lands
that could be played first; the lands it needs are played just before it. Mana is made when it is
to be used, one ability at a time. -/

namespace Mtg

open TurnGame

/-! ## Mana -/

/-- What one use of the ability adds, when its one cost is tapping. -/
def Ability.tapped? (ability : Ability) : Option (List Color) :=
  if ability.cost = [.tap] ∧ ability.isMana = true then
    some (ability.effects.flatMap Effect.adds)
  else none

/-- What each such ability of the card adds, in the order of the abilities. -/
def Card.yields (card : Card) : List (List Color) := card.abilities.filterMap Ability.tapped?

/-- What of a cost the mana leaves wanting: the letters it lacks, and the generic mana the rest
of it does not cover. -/
def still (cost : ManaCost) (mana : List Color) : ManaCost :=
  let colored := mana.foldl List.erase cost.colored
  ⟨cost.generic - (mana.length - (cost.colored.length - colored.length)), colored⟩

/-- Whether the pool, with one ability of each of some of these sources, pays the cost. Each entry
of `offers` is what one source's abilities add. Only what is still wanted is carried from source
to source. -/
def payable (cost : ManaCost) (pool : List Color) (offers : List (List (List Color))) : Bool :=
  (offers.foldl (fun wanted offer =>
      (wanted.flatMap fun need => need :: offer.map (still need)).eraseDups)
    [still cost pool]).any (·.total = 0)

/-! ## Creatures on the battlefield, and cards held -/

/-- In card order; among permanents of one card, the one that entered first, as they stand. -/
def inCardOrder (permanents : List Permanent) : List Permanent :=
  permanents.mergeSort fun first second => first.card.le second.card

/-- The sources: the untapped permanents with a mana ability whose one cost is tapping, which may
be used now; in card order, then the one that entered first. -/
def sources (battlefield : List Permanent) : List Permanent :=
  inCardOrder (battlefield.filter fun permanent => permanent.canTap && !permanent.card.yields.isEmpty)

/-- What each of them can add. -/
def offers (permanents : List Permanent) : List (List (List Color)) := permanents.map (·.card.yields)

/-- Strongest first: highest power, then card order, then lowest number. -/
def byStrength (permanents : List Permanent) : List Permanent :=
  (inCardOrder permanents).mergeSort fun first second => decide (second.power ≤ first.power)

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

/-- Skip legends already controlled or already included in this plan. -/
def available (seen : List Card) : List Card → List Card
  | [] => []
  | card :: rest =>
    let later := available (card :: seen) rest
    if card.legendary ∧ card ∈ seen then later else card :: later

def View.candidates (view : View) := available (view.battlefield.map (·.card)) view.hand

def creatureCards (view : View) : List Card := view.candidates.filter Card.isCreature

/-- The creatures and instants held: every card but a land. -/
def spellCards (view : View) : List Card := view.hand.filter (!·.isLand)

/-! ## Playable lands -/

/-- The lands held that could be played now, in card order: in the player's own main phase with
the stack empty, those with a mana ability whose one cost is tapping. -/
def playable (view : View) : List Card :=
  if view.active = view.side ∧ view.phase.isMain ∧ view.stack.isEmpty then
    (view.candidates.filter fun card => card.isLand && !card.yields.isEmpty).mergeSort Card.le
  else []

/-- The choices of `n` of these, in order: those with the first before those without. -/
def picks : Nat → List Card → List (List Card)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, card :: rest => (picks n rest).map (card :: ·) ++ picks (n + 1) rest

/-- The sets of playable lands there are land plays for: the fewest first, and among as many, the
earliest in card order first. -/
def landSets (view : View) : List (List Card) :=
  let lands := playable view
  (List.range (min (view.allowance - view.landsPlayed) lands.length + 1)).flatMap (picks · lands)

/-- Whether the cost is payable once these lands are played, from these sources. -/
def payableWith (view : View) (from_ : List Permanent) (lands : List Card) (cost : ManaCost) :
    Bool :=
  payable cost view.pool (offers from_ ++ lands.map Card.yields)

/-- Whether it counts: payable from the sources with the lands that can be played. -/
def counts (view : View) (from_ : List Permanent) (cost : ManaCost) : Bool :=
  (landSets view).any (payableWith view from_ · cost)

/-- The lands to play first: as few as will pay; among equal numbers, those with which the most
of the `others` are payable, each alone; then the earliest in card order. `none` when it does not
count. -/
def landsFor (view : View) (from_ : List Permanent) (others : List Card) (cost : ManaCost) :
    Option (List Card) :=
  let paying := (landSets view).filter (payableWith view from_ · cost)
  paying.head?.bind fun fewest =>
    let most (lands : List Card) : Nat :=
      others.countP fun other => payableWith view from_ lands other.cost
    ((paying.filter (·.length = fewest.length)).mergeSort fun first second =>
      decide (most second ≤ most first)).head?

/-! ## Spells and abilities -/

/-- A spell to cast or an ability to activate, and where to aim it. -/
inductive Use where
  | spell (card : Card) (target : Option Target)
  | ability (number : Nat) (ability : Ability) (target : Option Target)

def Use.cost (view : View) : Use → ManaCost
  | .spell card target => card.price target view.battlefield view.theirBattlefield
  | .ability _ used _ => used.cost.mana

/-- The sources that can make mana for it. The permanent whose own ability it is makes none if the
ability taps it, or if `hold` must stay payable after it may be gone. -/
def Use.sources (hold : ManaCost) (view : View) : Use → List Permanent
  | .spell .. => Mtg.sources view.battlefield
  | .ability number used _ =>
    (Mtg.sources view.battlefield).filter fun source =>
      source.number ≠ number || (!used.cost.contains .tap && hold.total = 0)

/-- The other spells held. -/
def Use.others (view : View) : Use → List Card
  | .spell card _ => (spellCards view).erase card
  | .ability .. => spellCards view

/-- Whether what its cost asks besides mana can be paid. -/
def Use.ready (view : View) : Use → Bool
  | .spell .. => true
  | .ability number used _ =>
    match lookup view.battlefield number with
    | none => false
    | some permanent =>
      !(pay (used.cost.filter fun component => !(component matches .mana _))
        (some permanent) []).isEmpty

/-- The lands to play before it, leaving `hold` payable; `none` when it does not count. -/
def Use.lands (hold : ManaCost) (view : View) (use : Use) : Option (List Card) :=
  if use.ready view then
    landsFor view (use.sources hold view) (use.others view) ((use.cost view).add hold)
  else none

/-- What the strategy wants to do next: a particular move, or a use, spending this mana. -/
inductive Aim where
  | make (move : Move)
  | perform (use : Use) (spent : List Color)

def Aim.is : Aim → Move → Bool
  | .make wanted, move => decide (move = wanted)
  | .perform (.spell card target) spent, .cast other paid at_ =>
    decide (other = card ∧ at_ = target ∧ Color.sorted paid = Color.sorted spent)
  | .perform (.ability number ability target) spent, .activate other used paid at_ =>
    decide (other = number ∧ used = ability ∧ at_ = target ∧
      Color.sorted paid = Color.sorted spent)
  | .perform .., _ => false

/-! ## Paying -/

/-- Make mana: the first ability that adds a fitting mana and leaves all of `need` payable,
sources in order and then abilities in order. -/
@[noinline]
def makeMana (fits : List Color → Bool) (need : ManaCost) (pool : List Color)
    (from_ : List Permanent) : Option (Nat × Ability) :=
  from_.findSome? fun source =>
    (source.card.abilities.find? fun ability =>
      match ability.tapped? with
      | some added => fits added && payable need (pool ++ added) (offers (from_.erase source))
      | none => false).map (source.number, ·)

/-- The next thing to do to pay a use. Mana of the pool is set aside for the cost's letters in
order, then for its generic mana, for which the first colour that leaves the rest payable is
taken; when none fits, mana is made. `others` is what else must stay payable. -/
def setAside (others : ManaCost) (from_ : List Permanent) (use : Use) :
    List Color → Nat → List Color → List Color → Aim
  | letter :: letters, generic, pool, spent =>
    if letter ∈ pool then
      setAside others from_ use letters generic (pool.erase letter) (letter :: spent)
    else
      match makeMana (decide <| letter ∈ ·)
          ⟨generic + others.generic, letter :: letters ++ others.colored⟩ pool from_ with
      | some (number, ability) => .make (.activate number ability [] none)
      | none => .perform use spent
  | [], generic + 1, pool, spent =>
    match Color.all.find? fun color => decide (color ∈ pool) &&
        payable ⟨generic + others.generic, others.colored⟩ (pool.erase color) (offers from_) with
    | some color => setAside others from_ use [] generic (pool.erase color) (color :: spent)
    | none =>
      match makeMana (!·.isEmpty) ⟨generic + 1 + others.generic, others.colored⟩ pool from_ with
      | some (number, ability) => .make (.activate number ability [] none)
      | none => .perform use spent
  | [], 0, _, spent => .perform use spent
termination_by letters generic => (letters.length, generic)

/-- Play the first of the lands, or with none to play make mana for the use, or use it. -/
def toward (others : ManaCost) (view : View) (use : Use) : List Card → Aim
  | land :: _ => .make (.land land)
  | [] => setAside others (use.sources others view) use (Color.sorted (use.cost view).colored) (use.cost view).generic
      view.pool []

/-- The first of these that counts, with the lands it needs. -/
@[noinline]
def attempt (hold : ManaCost) (view : View) (uses : List Use) : Option Aim :=
  uses.findSome? fun use => (use.lands hold view).map (toward hold view use)

/-! ## The steps with priority -/

/-- The damage all of the effects do. -/
def damageTotal (effects : List Effect) : Nat :=
  (effects.map fun
    | .damage amount => amount
    | _ => 0).sum

/-- Whether an effect destroys or damages. -/
def harmful (effects : List Effect) : Bool :=
  effects.any (· matches .destroy ..) || decide (0 < damageTotal effects)

/-- The creatures of the opponent that every aimed effect may affect, the strongest first. -/
def exposed (view : View) (effects : List Effect) : List Permanent :=
  byStrength ((creaturesAmong view.theirBattlefield).filter fun creature =>
    decide (.hexproof ∉ creature.keywords) &&
    effects.all fun effect => match effect with
      | .destroy .. => effect.reaches creature
      | _ => true)

/-- Those that a destroy effect or the damage takes. -/
def victims (view : View) (effects : List Effect) (deathtouch : Bool := false) :
    List Permanent :=
  if harmful effects then
    (exposed view effects).filter fun creature =>
      decide (.indestructible ∉ creature.keywords) &&
      (effects.any (· matches .destroy ..) || deathtouch || killable (damageTotal effects) creature)
  else []

/-- The targets that get rid of a creature of theirs. -/
def removals (view : View) (deathtouch : Bool) (effects : List Effect) : List Target :=
  (victims view effects deathtouch).map (.permanent ·.number)

/-- The targets the aimed effects may share, the preferred first: `harms` for a destroy effect,
else for damage `harms` and then the opponent, else the first of `recipients`. The first that
counts is taken. -/
def aimed (view : View) (harms : List Target) (recipients : List Permanent)
    (effects : List Effect) : List Target :=
  if effects.any (· matches .destroy ..) then harms
  else if 0 < damageTotal effects then harms ++ [.player view.side.other]
  else (recipients.head?.map (.permanent ·.number)).toList

def allies (view : View) : List Permanent := inCardOrder (creaturesAmong view.battlefield)

/-- 1. Damage that takes the opponent's life to 0: instants first, then abilities. -/
def finishes (view : View) : List Use :=
  let lethal (effects : List Effect) : List Target :=
    if view.theirLife ≤ damageTotal effects then aimed view [] (allies view) effects
    else []
  (instants view).flatMap (fun card => (lethal card.effects).map (.spell card <| some ·))
    ++ (abilitiesOf view.battlefield).flatMap fun (permanent, ability) =>
      (lethal ability.effects).map (.ability permanent.number ability <| some ·)

/-- 2. An instant held that destroys or can kill a creature of theirs, or else a creature with a
sacrifice ability whose damage can kill one. -/
def answers (view : View) : List Use :=
  (instants view).flatMap (fun card =>
      (removals view (card.keywords.contains .deathtouch) card.effects).map
        (.spell card <| some ·))
    ++ (abilitiesOf (creaturesAmong view.battlefield)).flatMap fun (permanent, ability) =>
      if .sacrifice ∈ ability.cost ∧ 0 < damageTotal ability.effects then
        (removals view (permanent.keywords.contains .deathtouch) ability.effects).map
          (.ability permanent.number ability <| some ·)
      else []

/-- Whether to answer: something is on the stack, or creatures of the opponent are attacking. -/
def threatened (view : View) : Bool :=
  !view.stack.isEmpty ||
    (decide (view.active ≠ view.side) &&
      (creaturesAmong view.theirBattlefield).any (·.number ∈ view.attackers))

/-- A creature tapped to make the mana still in the pool can finish the
blocker removal it started. This affects planning in first main only. -/
def preparingAttack (view : View) : Bool :=
  let ready := view.battlefield.filter fun permanent =>
    permanent.attacks || (!view.pool.isEmpty && { permanent with tapped := false }.attacks &&
      !permanent.card.yields.isEmpty)
  -- One that needs a companion attacks only beside another.
  ready.any fun permanent => decide (.needsCompanion ∉ permanent.keywords ∨ 2 ≤ ready.length)

/-- 3. Whether to clear a blocker: in the player's own first main, with something to attack with
and an untapped creature in the way. -/
def clearing (view : View) : Bool :=
  decide (view.active = view.side) && view.phase matches .firstMain && view.stack.isEmpty &&
    preparingAttack view &&
    (creaturesAmong view.theirBattlefield).any (!·.tapped)

/-- What comes before playing a land. -/
def urgent (view : View) : List Use :=
  finishes view ++ if threatened view || clearing view then answers view else []

/-- The pump spells held. -/
def pumpCards (view : View) : List Card :=
  (instants view).filter fun card =>
    card.effects.any fun
      | .pump .. | .grant _ => true
      | _ => false

/-- 4. The lands to play to ready a pump, in the player's own first main with something to attack
with: those of the first pump spell that counts. -/
def readying (hold : ManaCost) (view : View) : Option (List Card) :=
  if view.active = view.side ∧ view.phase matches .firstMain ∧
      preparingAttack view then
    (pumpCards view).findSome? fun card => (Use.spell card none).lands hold view
  else none

/-- 5. The pump spells for the first attacker, or on the opponent's turn the first blocker. -/
def pumps (view : View) : List Use :=
  if view.phase matches .blockers ∧ view.stack.isEmpty then
    let fighting := (creaturesAmong view.battlefield).filter fun creature =>
      if view.active = view.side then decide (creature.number ∈ view.attackers)
      else view.blocks.any (·.1 = creature.number)
    (pumpCards view).flatMap fun card =>
      (aimed view (removals view (card.keywords.contains .deathtouch) card.effects)
        (inCardOrder fighting) card.effects).map (.spell card <| some ·)
  else []

/-! ## Mana spells and creatures -/

/-- The costs of these cards added together. -/
def combined (cards : List Card) : ManaCost :=
  ⟨(cards.map (·.cost.generic)).sum, cards.flatMap (·.cost.colored)⟩

/-- The order creatures are chosen and cast in: highest power, then lowest total cost, then card
order. -/
def castsFirst (first second : Card) : Bool :=
  decide (second.power < first.power) ||
    (decide (first.power = second.power) &&
      (decide (first.cost.total < second.cost.total) ||
        (decide (first.cost.total = second.cost.total) && first.le second)))

/-- Where a mana spell aims: nowhere if it only adds mana, a pump or grant at the first creature
of the player's own, and a destroy or damage at a creature of theirs it takes, else for damage the
opponent, else any creature of theirs. Never where the rest would help the opponent. -/
def manaTargets (view : View) (card : Card) : List (Option Target) :=
  if manaOnly card.effects then [none]
  else
    let boosts := card.effects.any fun
      | .pump .. | .grant _ => true
      | _ => false
    let others := if harmful card.effects && !boosts then
        (exposed view card.effects).map (.permanent ·.number)
      else []
    (aimed view (removals view (card.keywords.contains .deathtouch) card.effects)
      (allies view) card.effects ++ others).map some

/-- 6. In a second main with the stack empty, the instants that add mana, count, and after which
some creature held that does not count now would. Each comes with what must stay payable while it
is paid for: `hold`, and what its mana leaves of the first such creature in casting order. -/
def manaSpells (hold : ManaCost) (view : View) : List (Use × ManaCost) :=
  if view.active = view.side ∧ view.phase matches .secondMain ∧ view.stack.isEmpty then
    let from_ := sources view.battlefield
    ((instants view).filter fun spell => !spell.spellMana.isEmpty).flatMap fun spell =>
      (manaTargets view spell).filterMap fun target =>
        ((creatureCards view).mergeSort castsFirst).findSome? fun creature =>
          let keep := (still creature.cost spell.spellMana).add hold
          if !counts view from_ (creature.cost.add hold) &&
              counts view from_ (((Use.spell spell target).cost view).add keep) then
            some (.spell spell target, keep)
          else none
  else []

/-- Each card in turn whose cost, combined with those already chosen, `can` be paid. -/
def pick (can : ManaCost → Bool) (chosen : List Card) : List Card → List Card
  | [] => []
  | card :: rest =>
    if can (combined (chosen ++ [card])) then card :: pick can (chosen ++ [card]) rest
    else pick can chosen rest

/-- 7. The creatures to cast, in order, in the player's own second main with the stack empty. The
sources are not put in order when there is no creature to choose. -/
def chosen (hold : ManaCost) (view : View) : List Card :=
  if view.phase matches .secondMain ∧ view.active = view.side ∧ view.stack.isEmpty then
    match (creatureCards view).mergeSort castsFirst with
    | [] => []
    | cards => pick (fun cost => counts view (sources view.battlefield) (cost.add hold)) [] cards
  else []

/-- Play the lands the chosen creatures need together, or make mana for the first, or cast it. -/
def creatureAim (hold : ManaCost) (view : View) (card : Card) (rest : List Card) : Aim :=
  let lands := landsFor view (sources view.battlefield) ((card :: rest).foldl List.erase
    (spellCards view)) ((combined (card :: rest)).add hold)
  toward ((combined rest).add hold) view (.spell card none) (lands.getD [])

/-- 8. In a second main, the damage spells, each at the strongest creature it can kill, or else at
the opponent. -/
def burns (view : View) : List Use :=
  if view.phase matches .secondMain ∧ view.stack.isEmpty then
    (instants view).flatMap fun card =>
      if 0 < damageTotal card.effects then
        (aimed view (removals view (card.keywords.contains .deathtouch) card.effects)
          (allies view) card.effects).map (.spell card <| some ·)
      else []
  else []

/-! ## The land drop -/

/-- Whether a land is wanted: some spell of `own`, the player's deck, or the spells held all
together, could not be paid from the sources. -/
def wanted (own : List Card) (view : View) : Bool :=
  let from_ := offers (sources view.battlefield)
  own.any (fun card => !payable card.cost [] from_)
    || !payable (combined (spellCards view)) [] from_

/-- `a × (d + 1) + m` for the spells `held`, with `land` counted as if on the battlefield beside
the sources `untapped`. -/
def landScore (held : List Card) (untapped : List (List (List Color))) (land : Card) : Nat :=
  let from_ := land.yields :: untapped
  let alone := held.countP fun card => payable card.cost [] from_
  let letters := held.flatMap (·.cost.colored)
  let matched := (Color.all.map fun color =>
    min (from_.countP (·.any (color ∈ ·))) (letters.count color)).sum
  alone * (letters.length + 1) + matched

/-- Whether `first` is a land play no worse than `second`: by score, then card order. -/
def betterLand (held : List Card) (untapped : List (List (List Color))) (first second : Move) :
    Bool :=
  match first, second with
  | .land a, .land b =>
    let score := landScore held untapped
    decide (score b < score a) || (decide (score a = score b) && a.le b)
  | _, _ => true

/-- Whether the move plays a land with a mana ability whose one cost is tapping; no other land is
played. A second copy of a legend is played only where the one controlled is tapped: the new one
is kept. -/
def Move.playsSource (view : View) : Move → Bool
  | .land card => !card.yields.isEmpty
      && !(card.legendary && view.battlefield.any fun p => p.card == card && !p.tapped)
  | _ => false

/-- 9. The land play to make, if one is to be made, in the player's own second main with the stack
empty. A legal land play says a land play is left. -/
def landMove (own : List Card) (view : View) (moves : List Move) : Option Move :=
  if view.phase matches .secondMain ∧ view.active = view.side ∧ view.stack.isEmpty ∧
      wanted own view then
    ((moves.filter (Move.playsSource view)).mergeSort
      (betterLand (spellCards view) (offers (sources view.battlefield)))).head?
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
    match attempt hold view (urgent view) with
    | some aim => aim
    | none =>
      match readying hold view with
      | some (land :: _) => .make (.land land)
      | _ =>
        match attempt hold view (pumps view) <|>
            (manaSpells hold view).findSome? fun (use, keep) => attempt keep view [use] with
        | some aim => aim
        | none =>
          match chosen hold view with
          | card :: rest => creatureAim hold view card rest
          | [] =>
            match attempt hold view (burns view) with
            | some aim => aim
            | none => .make ((landMove own view moves).getD .pass)

/-- Every creature that may attack does. -/
def attackAim (view : View) : Aim :=
  match view.battlefield.find? (Permanent.mayDeclare view.attackers) with
  | some creature => .make (.attack creature.number)
  | none => .make .done

/-- The damage it would deal the player unblocked. -/
def hurt (attacker : Permanent) : Nat :=
  if .doubleStrike ∈ attacker.keywords then 2 * attacker.power else attacker.power

/-- Each attacker in turn gets the first blocker left that can block it. -/
def pairUp (blockers : List Permanent) : List Permanent → List (Permanent × Permanent)
  | [] => []
  | attacker :: rest =>
    match blockers.find? (·.canReach attacker) with
    | some blocker => (blocker, attacker) :: pairUp (blockers.erase blocker) rest
    | none => pairUp blockers rest

/-- The blocks to declare, from these attackers, the most hurtful first, and these blockers: one
blocker each, those that cannot block a flyer before those that can. A lone creature that needs a
companion cannot block, so the blocks are then planned without such creatures, or two of them
block one attacker. -/
def blockPlan (attackers blockers : List Permanent) : List (Permanent × Permanent) :=
  let flies (b : Permanent) : Bool := decide (.flying ∈ b.keywords ∨ .reach ∈ b.keywords)
  let ordered := blockers.filter (!flies ·) ++ blockers.filter flies
  let alone (b : Permanent) : Bool := decide (.needsCompanion ∈ b.keywords)
  match pairUp ordered attackers with
  | [(blocker, attacker)] =>
    if alone blocker then
      match pairUp (ordered.filter (!alone ·)) attackers with
      | [] =>
        (attackers.findSome? fun attacker =>
          match ordered.filter (·.canReach attacker) with
          | first :: second :: _ => some [(first, attacker), (second, attacker)]
          | _ => none).getD []
      | plan => plan
    else [(blocker, attacker)]
  | plan => plan

/-- The first block of the plan not yet declared. -/
def blockAim (view : View) : Aim :=
  let attackers := (inCardOrder ((creaturesAmong view.theirBattlefield).filter fun creature =>
    decide (creature.number ∈ view.attackers))).mergeSort fun first second =>
      decide (hurt second ≤ hurt first)
  let blockers := inCardOrder ((creaturesAmong view.battlefield).filter (!·.tapped))
  let next := (blockPlan attackers blockers).find? fun (blocker, _) =>
    !view.blocks.any (·.1 = blocker.number)
  .make ((next.map fun (blocker, attacker) => .block blocker.number attacker.number).getD .done)

/-- The last card in card order. -/
def discardAim (view : View) : Aim :=
  match (view.hand.mergeSort Card.le).getLast? with
  | some card => .make (.discard card)
  | none => .make .done

/-- Keep an untapped legend if there is one, and among those the one that entered last. -/
def keepAim (view : View) : Aim :=
  let shares := fun p : Permanent =>
    p.card.legendary && decide (1 < (view.battlefield.map (·.card)).count p.card)
  match view.battlefield.find? shares with
  | none => .make .done
  | some first =>
    let same := view.battlefield.filter (·.card = first.card)
    let untapped := same.filter (!·.tapped)
    let pick := if untapped.isEmpty then same else untapped
    .make (.keep (pick.foldl (fun best p => max best p.number) 0))

/-- Finish assigning when possible, otherwise take the first required assignment. -/
def aim (own : List Card) (hold : ManaCost) (view : View) (moves : List Move) : Aim :=
  match view.stage with
  | .priority _ => priorityAim own hold view moves
  | .attacking => attackAim view
  | .blocking => blockAim view
  | .discarding => discardAim view
  | .dividing => .make .done
  | .keeping _ => keepAim view

/-- Whether `hold`, if it can be paid before the move, can be paid after it. -/
def keeps (hold : ManaCost) (view : View) (move : Move) : Bool :=
  !payable hold view.pool (offers (sources view.battlefield)) ||
    match move with
    | .cast _ spent _ =>
      payable hold (spent.foldl List.erase view.pool) (offers (sources view.battlefield))
    | .activate number ability spent _ =>
      match useAbility view.battlefield view.pool number ability spent with
      | some used => payable hold used.pool (offers (sources used.battlefield))
      | none => true
    | _ => true

/-- The strategy of a player whose own deck holds the spells `own`, who holds the cost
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
