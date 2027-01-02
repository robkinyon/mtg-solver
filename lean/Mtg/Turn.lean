import Mtg.Cards
import TurnGame

/-! The rules: what the game holds between two moves, which moves are legal and what they do.
Which legal move is made is the strategy's business (`Strategy.lean`). Reviewed by a person.

A turn is twelve steps and phases. At most one player moves at a time: the one with priority, or
the one declaring, dividing damage or discarding. The libraries are part of the state, so their
order is settled from the start.

SAFE-1: permanents are looked up by number and replaced or removed at the place found, which the
list operations allow to be past the end; life, a `Nat`, stops at 0. -/

namespace Mtg

open TurnGame

deriving instance DecidableEq for TurnGame.Side

/-! ## Permanents -/

/-- One thing on a battlefield. -/
structure Permanent where
  /-- Its own, never used before in the game. -/
  number : Nat
  card : Card
  tapped : Bool
  /-- Whether its controller has had it since their turn began. -/
  since : Bool
  /-- The damage marked on it. -/
  damage : Nat
  /-- What it has been given until end of turn. -/
  bonusPower : Nat
  bonusToughness : Nat
  touched : Bool
  granted : List Keyword
  struckEarly : Bool
deriving DecidableEq

/-- A card as it enters the battlefield. -/
def Permanent.entering (number : Nat) (card : Card) : Permanent :=
  ⟨number, card, false, false, 0, 0, 0, false, [], false⟩

def Permanent.keywords (p : Permanent) : List Keyword := p.card.keywords ++ p.granted

def Permanent.power (permanent : Permanent) : Nat := permanent.card.power + permanent.bonusPower

def Permanent.toughness (permanent : Permanent) : Nat :=
  permanent.card.toughness + permanent.bonusToughness

/-- A creature that state-based actions put into the graveyard. -/
def Permanent.dies (permanent : Permanent) : Bool :=
  permanent.card.isCreature && decide (permanent.toughness = 0 ∨
    ((permanent.toughness ≤ permanent.damage ∨ permanent.touched = true) ∧ .indestructible ∉ permanent.keywords))

/-- Whether it may be declared as an attacker: an untapped creature its controller has had since
their turn began, without defender. -/
def Permanent.attacks (permanent : Permanent) : Bool :=
  permanent.card.isCreature && decide (.defender ∉ permanent.card.keywords) &&
    permanent.since && !permanent.tapped

def Permanent.mayDeclare (declared : List Nat) (p : Permanent) : Bool :=
  p.attacks && decide (p.number ∉ declared)

def Permanent.onAttack (p : Permanent) : Permanent :=
  { p with tapped := p.tapped || decide (.vigilance ∉ p.keywords) }

/-- A ground creature needs reach to block a flyer. -/
def Permanent.canReach (blocker attacker : Permanent) : Bool :=
  decide (.flying ∈ attacker.card.keywords →
    .flying ∈ blocker.card.keywords ∨ .reach ∈ blocker.card.keywords)

/-- Whether it can be tapped to pay a cost. A creature must have been its controller's since
their turn began (302.6). -/
def Permanent.canTap (permanent : Permanent) : Bool :=
  !permanent.tapped && (!permanent.card.isCreature || permanent.since)

/-- The permanent with this number. -/
@[noinline] def lookup (battlefield : List Permanent) (number : Nat) : Option Permanent :=
  battlefield.find? (·.number = number)

/-- Where it is. -/
def place (battlefield : List Permanent) (number : Nat) : Nat :=
  battlefield.findIdx (·.number = number)

/-! ## Paying a cost -/

/-- The choices of `n` of these mana, each once: with the first colour, or with none of it. -/
def choose : Nat → List Color → List (List Color)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, color :: rest =>
    if rest.length < n then []
    else (choose n rest).map (color :: ·) ++ choose (n + 1) (rest.removeAll [color])
termination_by _ pool => pool.length
decreasing_by
  · simp
  · exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- The mana of `pool` that can pay the cost: as much as its total, with each letter's colour. -/
def spends (cost : ManaCost) (pool : List Color) : List (List Color) :=
  (choose cost.total pool).filter fun spent =>
    cost.colored.all fun color => cost.colored.count color ≤ spent.count color

/-- A cost as far as it is paid: the permanent that has it, if one does and it has not been
sacrificed, the mana left in the pool and the mana taken. -/
structure Paid where
  source : Option Permanent
  pool : List Color
  spent : List Color

/-- The ways to pay one more thing. -/
def Component.pay (paid : Paid) : Component → List Paid
  | .mana cost => (spends cost paid.pool).map fun spent =>
      { paid with pool := spent.foldl List.erase paid.pool, spent := paid.spent ++ spent }
  | .tap => (paid.source.filter Permanent.canTap).toList.map fun permanent =>
      { paid with source := some { permanent with tapped := true } }
  | .sacrifice => paid.source.toList.map fun _ => { paid with source := none }

/-- The ways to pay every thing of a cost, from as far as it is paid. -/
def payFrom : Cost → Paid → List Paid
  | [], paid => [paid]
  | component :: rest, paid => (component.pay paid).flatMap (payFrom rest)

/-- Every way to pay the whole cost; none if it cannot be paid. -/
def pay (cost : Cost) (source : Option Permanent) (pool : List Color) : List Paid :=
  payFrom cost ⟨source, pool, []⟩

/-- What using an ability leaves of its controller's battlefield and pool, and the card it puts
in their graveyard, if it does. -/
structure Used where
  battlefield : List Permanent
  buried : List Card
  pool : List Color

/-- Pay an ability's cost with the permanent numbered `number`, taking the mana `spent`; a mana
ability adds its mana. `none` if it cannot be done. The strategy uses this too, to see what a use
would leave. -/
def useAbility (battlefield : List Permanent) (pool : List Color) (number : Nat)
    (ability : Ability) (spent : List Color) : Option Used := do
  let permanent ← lookup battlefield number
  let paid ← (pay ability.cost (some permanent) pool).find? (·.spent = spent)
  let pool := if ability.isMana then
      Color.sorted (ability.effects.flatMap Effect.adds ++ paid.pool)
    else paid.pool
  return match paid.source with
    | some after => ⟨battlefield.set (place battlefield number) after, [], pool⟩
    | none => ⟨battlefield.eraseIdx (place battlefield number), [permanent.card], pool⟩

/-! ## The state -/

/-- The cards not yet drawn, front first. Their number is kept too, so that a view costs the same
however many there are. -/
structure Library where
  cards : List Card
  size : Nat
  sized : size = cards.length

def Library.ofList (cards : List Card) : Library := ⟨cards, cards.length, rfl⟩

structure Player where
  life : Nat
  hand : List Card
  battlefield : List Permanent
  /-- Their unspent mana, a colour for each, in the order `W`, `U`, `B`, `R`, `G`. -/
  pool : List Color
  /-- How many lands they may play in a turn. -/
  allowance : Nat
  /-- How many they have played this turn. -/
  landsPlayed : Nat
  library : Library
  /-- In the order the cards arrived. -/
  graveyard : List Card

def Player.enter (player : Player) (number : Nat) (card : Card) : Player :=
  { player with battlefield := player.battlefield ++ [.entering number card] }

/-- A legendary permanent of which the player controls more than one. CARDS-1 gives each name
one card. -/
def Player.shares (player : Player) (permanent : Permanent) : Bool :=
  permanent.card.legendary && decide (1 < (player.battlefield.map (·.card)).count permanent.card)

def Player.conflicted (player : Player) : Bool :=
  let cards := player.battlefield.map (·.card)
  cards.any fun card => card.legendary && decide (1 < cards.count card)

/-- The permanents the legend rule lets the player keep. -/
def Player.keepable (player : Player) : List Nat :=
  (player.battlefield.map (·.number)).filter fun number =>
    (lookup player.battlefield number).any player.shares

/-- Keep this one: the others with its name go to the graveyard. -/
def Player.keep (player : Player) (number : Nat) : Player :=
  match lookup player.battlefield number with
  | none => player
  | some kept =>
    let at_ := place player.battlefield number
    let before := player.battlefield.take at_
    let after := player.battlefield.drop (at_ + 1)
    let other := fun p : Permanent => decide (p.card ≠ kept.card)
    { player with
      battlefield := before.filter other ++ kept :: after.filter other
      graveyard := player.graveyard
        ++ (before.filter (!other ·) ++ after.filter (!other ·)).map (·.card) }

def startingLife : Nat := 20

def handSize : Nat := 7

def landAllowance : Nat := 1

/-- A player at the start, holding the first cards of their library. -/
def Player.deal (library : List Card) : Player :=
  ⟨startingLife, library.take handSize, [], [], landAllowance, 0, .ofList (library.drop handSize),
    []⟩

/-- The front card of the library goes to the hand; `none` if the library is empty. -/
def Player.draw (player : Player) : Option Player :=
  match player.library with
  | ⟨[], _, _⟩ => none
  | ⟨card :: rest, size, sized⟩ =>
    some { player with library := ⟨rest, size - 1, by simp [sized]⟩, hand := card :: player.hand }

/-- Their permanents untap and are now theirs since the turn began; no land has been played. -/
def Player.untap (player : Player) : Player :=
  { player with
    battlefield := player.battlefield.map fun permanent =>
      { permanent with tapped := false, since := true }
    landsPlayed := 0 }

/-- Marked damage is removed and bonuses end. -/
def Player.heal (player : Player) : Player :=
  { player with battlefield := player.battlefield.map fun permanent =>
      { permanent with damage := 0, touched := false, granted := [], struckEarly := false, bonusPower := 0, bonusToughness := 0 } }

/-- State-based actions: every creature that dies goes to the graveyard, all at once. -/
def Player.sweep (player : Player) : Player :=
  { player with
    battlefield := player.battlefield.filter (!·.dies)
    graveyard := player.graveyard ++ (player.battlefield.filter Permanent.dies).map (·.card) }

/-- The permanent with this number, if this player has it, goes to their graveyard. -/
def Player.bury (player : Player) (number : Nat) : Player :=
  match lookup player.battlefield number with
  | none => player
  | some permanent =>
    { player with
      battlefield := player.battlefield.eraseIdx (place player.battlefield number)
      graveyard := player.graveyard ++ [permanent.card] }

/-- Change every permanent with this number. -/
def Player.change (player : Player) (number : Nat) (change : Permanent → Permanent) : Player :=
  { player with battlefield := player.battlefield.map fun permanent =>
      if permanent.number = number then change permanent else permanent }

/-- What a spell or ability is aimed at. -/
inductive Target where
  | player (side : Side)
  | permanent (number : Nat)
deriving DecidableEq

/-- One thing on the stack: a card cast and not yet resolved, or an ability of the permanent
that was `card`. A creature is a spell while there. -/
inductive Object where
  | spell (controller : Side) (card : Card) (target : Option Target)
  | ability (controller : Side) (source : Nat × List Keyword) (effects : List Effect)
      (target : Option Target)

/-- The steps and phases of a turn, in order. -/
inductive Phase where
  | untap
  | upkeep
  | draw
  | firstMain
  | beginCombat
  | attackers
  | blockers
  | damage (early : Bool)
  | endCombat
  | secondMain
  | ending
  | cleanup
deriving DecidableEq

def Phase.isMain : Phase → Bool
  | .firstMain | .secondMain => true
  | _ => false

/-- What kind of move is awaited. -/
inductive Stage where
  /-- A move with priority; `passed` when the other player has just passed. -/
  | priority (passed : Bool)
  | attacking
  | blocking
  | dividing
  | discarding
  /-- A choice of which legend to keep; `side` receives priority after it. -/
  | keeping (side : Side)

/-- The game between two moves. -/
structure State where
  /-- The turn number, 1 on the first turn. -/
  turn : Nat
  phase : Phase
  /-- Whose turn it is. -/
  active : Side
  /-- Who moves. -/
  acting : Side
  stage : Stage
  /-- The object put there last is first. -/
  stack : List Object
  /-- The numbers of the creatures declared as attackers. -/
  attackers : List Nat
  /-- Each blocker with the attacker it blocks. -/
  blocks : List (Nat × Nat)
  /-- The blocker given each point of divided combat damage. -/
  assigned : List Nat
  /-- The number of the next permanent. -/
  number : Nat
  a : Player
  b : Player
  /-- Grants stay associated with a source number even after sacrifice or destruction. -/
  grants : List (Nat × Keyword) := []

def State.sourceTraits (state : State) (source : Nat × List Keyword) : List Keyword :=
  source.2 ++ state.grants.filterMap fun (n, trait) => if n = source.1 then some trait else none

def State.player (state : State) : Side → Player
  | .a => state.a
  | .b => state.b

def State.update (state : State) (side : Side) (change : Player → Player) : State :=
  match side with
  | .a => { state with a := change state.a }
  | .b => { state with b := change state.b }

/-- Change both players. -/
def State.both (state : State) (change : Player → Player) : State :=
  { state with a := change state.a, b := change state.b }

/-- The permanent with this number, on either battlefield. -/
def State.find (state : State) (number : Nat) : Option Permanent :=
  (lookup state.a.battlefield number).or (lookup state.b.battlefield number)

/-! ## Targets -/

/-- Whether the effect may be aimed at this permanent. -/
def Effect.reaches (effect : Effect) (permanent : Permanent) : Bool :=
  permanent.card.isCreature &&
    match effect with
    | .addMana _ => false
    | .damage _ | .pump .. | .grant _ => true
    | .destroy nonblack nonartifact limit =>
      !(nonblack && decide (.black ∈ permanent.card.colors)) &&
      !(nonartifact && permanent.card.artifact) &&
      limit.all (fun bound => decide (permanent.toughness ≤ bound))

/-- Whether the effect may be aimed there. -/
def State.legal (state : State) (controller : Side) (effect : Effect) : Target → Bool
  | .player _ => (effect matches .damage _)
  | .permanent number =>
    match state.find number with
    | none => false
    | some permanent => effect.reaches permanent &&
        !(state.player controller.other).battlefield.any (fun p =>
          p.number == number && decide (.hexproof ∈ p.keywords))

/-- Every legal target of the effect. -/
def State.targets (state : State) (effect : Effect) : List Target :=
  ([Target.player .a, .player .b]
    ++ (state.a.battlefield ++ state.b.battlefield).map (Target.permanent ·.number)).filter
      (state.legal state.acting effect)

/-! ## Combat -/

/-- The creatures attacking: those declared that are still on the battlefield. -/
def State.attacking (state : State) : List Permanent :=
  (state.player state.active).battlefield.filter fun permanent =>
    permanent.card.isCreature && decide (permanent.number ∈ state.attackers)

/-- The creatures still blocking the attacker numbered `number`. -/
def State.blockersOf (state : State) (number : Nat) : List Permanent :=
  (state.player state.active.other).battlefield.filter fun permanent =>
    permanent.card.isCreature && decide ((permanent.number, number) ∈ state.blocks)

/-- Double strike deals damage in both steps, first strike only in the earlier one. -/
def Permanent.strikes (p : Permanent) (early : Bool) : Bool :=
  decide (.doubleStrike ∈ p.card.keywords) || (if early then decide (.firstStrike ∈ p.keywords) else !p.struckEarly)

def State.hasEarly (state : State) : Bool :=
  state.attacking.any (·.strikes true) ||
    (state.player state.active.other).battlefield.any fun p =>
      p.strikes true && state.blocks.any (·.1 == p.number)

def Permanent.combatPower (p : Permanent) (phase : Phase) : Nat :=
  if p.strikes (decide (phase = .damage true)) then p.power else 0

/-- The points of this attacker's damage still to be divided. -/
def State.owed (state : State) (attacker : Permanent) : Nat :=
  let blockers := state.blockersOf attacker.number
  if 2 ≤ blockers.length ∨ .trample ∈ attacker.keywords then
    attacker.combatPower state.phase - state.assigned.countP (· ∈ blockers.map (·.number))
  else 0

/-- The blockers a point of damage may be given to. -/
def State.divisions (state : State) : List Nat :=
  state.attacking.flatMap fun attacker =>
    if state.owed attacker = 0 then [] else (state.blockersOf attacker.number).map (·.number)

/-- Already marked damage counts, even if the blocker cannot be destroyed. -/
def State.lethal (state : State) (attacker blocker : Permanent) : Bool :=
  let given := state.assigned.count blocker.number
  decide (blocker.toughness ≤ blocker.damage + given ∨
    (.deathtouch ∈ attacker.keywords ∧ 0 < given))

def State.required (state : State) (number : Nat) : Bool :=
  state.attacking.any fun p =>
    (state.blockersOf p.number).any fun q =>
      q.number == number && !(decide (.trample ∈ p.keywords) && state.lethal p q)

/-- Each source and its share of the simultaneous combat damage to one permanent. -/
abbrev Strikes := List (Permanent × Nat)

def State.toBlocker (state : State) (blocker : Permanent) : Strikes :=
  state.attacking.filterMap fun attacker =>
    let blockers := state.blockersOf attacker.number
    if attacker.strikes (decide (state.phase = .damage true)) && blockers.any (·.number = blocker.number) then
      some (attacker, if blockers.length = 1 ∧ .trample ∉ attacker.keywords then attacker.power else state.assigned.count blocker.number)
    else none

def State.toAttacker (state : State) (attacker : Permanent) : Strikes :=
  if attacker.card.isCreature && decide (attacker.number ∈ state.attackers) then
    (state.blockersOf attacker.number).map fun p => (p, p.combatPower state.phase)
  else []

/-- The step that deals first-strike damage notes who has first strike or double strike, and
the note lasts until cleanup. -/
def Permanent.note (p : Permanent) (phase : Phase) : Bool :=
  if phase = .damage true then p.strikes true else p.struckEarly

/-- Zero damage never triggers deathtouch. -/
def Permanent.mark (p : Permanent) (phase : Phase) (hits : Strikes) : Permanent :=
  { p with damage := p.damage + (hits.map Prod.snd).sum
           struckEarly := p.note phase
           touched := hits.any fun hit => decide (0 < hit.2 ∧ .deathtouch ∈ hit.1.keywords) }

/-- A trampler may send the balance to the player once every blocker has lethal damage. -/
def State.toPlayer (state : State) (p : Permanent) : Nat :=
  if state.blocks.any (·.2 = p.number) then
    if .trample ∈ p.keywords ∧ (state.blockersOf p.number).all (state.lethal p) then
      state.owed p
    else 0
  else p.combatPower state.phase

def State.playerHits (state : State) : Strikes :=
  state.attacking.map fun p => (p, state.toPlayer p)

def lifelinkGain (hits : Strikes) : Nat :=
  ((hits.filter fun hit => .lifelink ∈ hit.1.keywords).map Prod.snd).sum

def State.attackerHits (state : State) : Strikes :=
  state.playerHits ++ (state.player state.active.other).battlefield.flatMap state.toBlocker

def State.blockerHits (state : State) : Strikes :=
  (state.player state.active).battlefield.flatMap state.toAttacker

def Player.struck (player : Player) (phase : Phase) (damage : Permanent → Strikes)
    (gain loss : Nat) : Player :=
  { player with
    life := player.life + gain - loss
    battlefield := player.battlefield.map (fun p => p.mark phase (damage p)) }

/-- Grant life before saturating the net loss at zero. -/
def State.deal (state : State) : State :=
  let struck :=
    (state.update state.active
      (·.struck state.phase state.toAttacker (lifelinkGain state.attackerHits) 0)).update
      state.active.other (·.struck state.phase state.toBlocker (lifelinkGain state.blockerHits)
        (state.playerHits.map Prod.snd).sum)
  -- The damage is dealt, and no division of it is left.
  { struck with assigned := [] }

/-! ## Steps -/

/-- Who must choose a legend to keep: the player whose turn it is first. -/
def State.chooser (state : State) : Option Side :=
  [state.active, state.active.other].find? fun side => (state.player side).conflicted

/-- Give priority: state-based actions first. A player with no life left has lost, and one with
two legends of a name chooses before anyone receives priority. -/
def State.grant (state : State) (side : Side) (passed : Bool) : Outcome State :=
  if state.a.life = 0 then .won .b
  else if state.b.life = 0 then .won .a
  else
    let swept := state.both Player.sweep
    match swept.chooser with
    | some owner => .next { swept with acting := owner, stage := .keeping side }
    | none => .next { swept with acting := side, stage := .priority passed }

/-- A change of step or phase: both mana pools empty. -/
def State.enter (state : State) (phase : Phase) : State :=
  { state.both ({ · with pool := [] }) with phase, assigned := [] }

/-- A move awaited from `side` without priority. -/
def State.await (state : State) (side : Side) (stage : Stage) : Outcome State :=
  .next { state with acting := side, stage }

/-- The end of cleanup: damage and bonuses end, and the opponent's turn begins, untapped, at its
upkeep. -/
def State.finishTurn (state : State) : Outcome State :=
  let next := (state.both Player.heal).update state.active.other Player.untap
  let next := { next with turn := state.turn + 1, active := state.active.other, grants := [] }
  (next.enter .upkeep).grant next.active false

/-- The step or phase after this one. Declare blockers and combat damage are skipped when
no creature was declared as an attacker (508.8), whether or not those declared are still on the
battlefield. -/
def State.following (state : State) : Phase :=
  match state.phase with
  | .untap => .upkeep
  | .upkeep => .draw
  | .draw => .firstMain
  | .firstMain => .beginCombat
  | .beginCombat => .attackers
  | .attackers => if state.attackers.isEmpty then .endCombat else .blockers
  | .blockers => if state.attackers.isEmpty then .endCombat else .damage state.hasEarly
  | .damage early => if early then .damage false else .endCombat
  | .endCombat => .secondMain
  | .secondMain => .ending
  | .ending => .cleanup
  | .cleanup => .upkeep

/-- What a step or phase begins with. -/
def State.begin (state : State) (phase : Phase) : Outcome State :=
  let state := state.enter phase
  match phase with
  | .draw =>
    if state.turn ≤ 1 then state.grant state.active false
    else
      match (state.player state.active).draw with
      | none => .won state.active.other
      | some drawn => (state.update state.active fun _ => drawn).grant state.active false
  | .attackers => state.await state.active .attacking
  | .blockers => state.await state.active.other .blocking
  | .damage _ =>
    if state.divisions.isEmpty then state.deal.grant state.active false
    else state.await state.active .dividing
  | .secondMain =>
    -- The end of combat is over: nothing attacks or blocks.
    ({ state with attackers := [], blocks := [], assigned := [] } : State).grant state.active false
  | .cleanup =>
    if handSize < (state.player state.active).hand.length then
      state.await state.active .discarding
    else state.finishTurn
  | _ => state.grant state.active false

/-- The end of a step or phase. -/
def State.advance (state : State) : Outcome State :=
  if state.phase = .cleanup then state.finishTurn else state.begin state.following

/-! ## Resolving -/

def State.affect (state : State) (traits : List Keyword) : Effect → Target → State
  | .damage amount, .player side =>
    state.update side fun player => { player with life := player.life - amount }
  | .damage amount, .permanent number =>
    state.both (·.change number fun permanent =>
      { permanent with
        damage := permanent.damage + amount
        touched := permanent.touched || decide (0 < amount ∧ .deathtouch ∈ traits) })
  | .pump power toughness, .permanent number =>
    state.both (·.change number fun permanent =>
      { permanent with
        bonusPower := permanent.bonusPower + power
        bonusToughness := permanent.bonusToughness + toughness })
  | .grant trait, .permanent number =>
    let after := state.both (·.change number fun p => { p with granted := trait :: p.granted })
    { after with grants := (number, trait) :: state.grants }
  | .destroy .., .permanent number =>
    if (state.find number).any (fun p => decide (.indestructible ∈ p.keywords)) then state
    else state.both (·.bury number)
  | _, _ => state

/-- Lifelink applies before life loss is clamped, including self-damage. -/
def State.linked (state : State) (controller : Side) (traits : List Keyword) (effect : Effect) : State :=
  let gain := match effect with
    | .damage amount => if .lifelink ∈ traits then amount else 0
    | _ => 0
  state.update controller fun player => { player with life := player.life + gain }

/-- Whether a target is still there to be affected: a creature destroyed earlier in the same
resolution is not. -/
def State.present (state : State) : Target → Bool
  | .player _ => true
  | .permanent number => (state.find number).isSome

/-- One effect of a list. `target` is the one its aimed effects share, and `traits` are the
source's. -/
def State.act (controller : Side) (traits : List Keyword) (target : Option Target)
    (state : State) : Effect → State
  | .addMana colors =>
    state.update controller fun player => { player with pool := Color.sorted (colors ++ player.pool) }
  | effect =>
    match target with
    | some target =>
      if state.present target then
        (state.linked controller traits effect).affect traits effect target
      else state
    | none => state

/-- Whether every aimed effect may still aim at the target. -/
def State.legalAim (state : State) (controller : Side) (effects : List Effect) (target : Target) : Bool :=
  (effects.filter Effect.targeted).all (state.legal controller · target)

/-- The effects in written order. The target is checked once, before the first: if it is no
longer legal, nothing happens. -/
def State.attempt (state : State) (controller : Side) (traits : List Keyword)
    (effects : List Effect) (target : Option Target) : State :=
  if target.all (state.legalAim controller effects) then
    effects.foldl (State.act controller traits target) state
  else state

/-- Resolve an object, already taken off the stack. -/
def State.resolve (state : State) : Object → State
  | .spell controller card target =>
    if card.isCreature then
      { state.update controller (fun player =>
          player.enter state.number card) with
        number := state.number + 1 }
    else
      let after := state.attempt controller card.keywords card.effects target
      after.update controller fun player => { player with graveyard := player.graveyard ++ [card] }
  | .ability controller source effects target =>
    state.attempt controller (state.sourceTraits source) effects target

/-! ## Moves -/

inductive Move where
  | land (card : Card)
  /-- Cast a card, taking this mana from the pool. -/
  | cast (card : Card) (spent : List Color) (target : Option Target)
  /-- Use an ability of the permanent with this number, taking this mana from the pool. -/
  | activate (number : Nat) (ability : Ability) (spent : List Color) (target : Option Target)
  | pass
  | attack (number : Nat)
  | block (blocker attacker : Nat)
  /-- The declaration is complete. -/
  | done
  /-- One point of combat damage to this blocker. -/
  | assign (blocker : Nat)
  | discard (card : Card)
  /-- The legend kept. -/
  | keep (number : Nat)
deriving DecidableEq

/-- Tapped targets save generic mana only. Both players' battlefields are visible. -/
def Card.price (card : Card) (target : Option Target) (own theirs : List Permanent) : ManaCost :=
  let tapped : Target → Bool
    | .permanent number => ((lookup own number).or (lookup theirs number)).any (·.tapped)
    | .player _ => false
  let reduction := if target.any tapped then card.discount else 0
  { card.cost with generic := card.cost.generic - reduction }

def State.castCost (state : State) (card : Card) (target : Option Target) : ManaCost :=
  card.price target state.a.battlefield state.b.battlefield

/-- The ways to aim a list: one target that every aimed effect may take, or no target if none is
aimed. -/
def State.aims (state : State) (effects : List Effect) : List (Option Target) :=
  match effects.filter Effect.targeted with
  | [] => [none]
  | first :: rest =>
    ((state.targets first).filter fun target =>
      rest.all fun effect => decide (target ∈ state.targets effect)).map some

/-- A creature needs sorcery timing. For an instant, choose the target before paying. -/
def State.casts (state : State) (sorcery : Bool) (card : Card) : List Move :=
  let castsAt := fun target =>
    (spends (state.castCost card target) (state.player state.acting).pool).map fun spent =>
      Move.cast card spent target
  if card.isCreature then
    if sorcery then castsAt none else []
  else (state.aims card.effects).flatMap castsAt

/-- The uses of the abilities of the permanent with this number. -/
def State.uses (state : State) (number : Nat) : List Move :=
  let player := state.player state.acting
  match lookup player.battlefield number with
  | none => []
  | some permanent => permanent.card.abilities.flatMap fun ability =>
      (pay ability.cost (some permanent) player.pool).flatMap fun paid =>
        (state.aims ability.effects).map (.activate number ability paid.spent)

/-- The moves of a player with priority. -/
def State.priorityMoves (state : State) : List Move :=
  let player := state.player state.acting
  let held := player.hand.eraseDups
  let sorcery := decide (state.acting = state.active) && state.phase.isMain && state.stack.isEmpty
  (if sorcery && decide (player.landsPlayed < player.allowance) then
      (held.filter (·.isLand)).map .land
    else [])
    ++ (held.filter (!·.isLand)).flatMap (state.casts sorcery)
    ++ (player.battlefield.map (·.number)).flatMap state.uses
    ++ [.pass]

/-- A list of moves, or `done` when it is empty. -/
def orDone : List Move → List Move
  | [] => [.done]
  | moves => moves

/-- Prefer lethal assignments. Only excess damage may be left unassigned. -/
def State.divisionMoves (state : State) : List Move :=
  orDone ((state.divisions.filter state.required).map .assign) ++
    ((state.divisions.filter fun n => !state.required n).map .assign)

def State.needsCompanion (state : State) (n : Nat) : Bool :=
  (state.player state.acting).battlefield.any fun p =>
    p.number == n && decide (.needsCompanion ∈ p.card.keywords)

def Move.participant : Move → Option Nat
  | .attack n | .block n _ => some n
  | _ => none

/-- One blocker may have multiple targets. Count distinct creatures, not targets. -/
def State.canStart (state : State) (choices : List Move) (n : Nat) : Bool :=
  !state.needsCompanion n || choices.any fun m => m.participant.any (· != n)

/-- The first creature must have a partner available when it requires one.
After declaring it, the player must declare another before finishing. -/
def State.declare (state : State) (declared : List Nat) (choices : List Move) : List Move :=
  match declared with
  | [] => choices.filter (fun m => m.participant.any (state.canStart choices)) ++ [.done]
  | [n] => if state.needsCompanion n then orDone choices else choices ++ [.done]
  | _ => choices ++ [.done]

def State.attackOptions (state : State) : List Move :=
  ((state.player state.acting).battlefield.filter (Permanent.mayDeclare state.attackers)).map
    (.attack ·.number)

def State.blockOptions (state : State) : List Move :=
  ((state.player state.acting).battlefield.filter fun permanent =>
      permanent.card.isCreature && !permanent.tapped &&
        !state.blocks.any (·.1 = permanent.number)).flatMap (fun blocker =>
    (state.attacking.filter blocker.canReach).map fun attacker => .block blocker.number attacker.number)

def State.moves (state : State) : List Move :=
  let player := state.player state.acting
  match state.stage with
  | .priority _ => state.priorityMoves
  | .attacking => state.declare state.attackers state.attackOptions
  | .blocking => state.declare (state.blocks.map Prod.fst) state.blockOptions
  | .dividing => state.divisionMoves
  | .discarding =>
    orDone (if handSize < player.hand.length then player.hand.eraseDups.map .discard else [])
  | .keeping _ => orDone (player.keepable.map .keep)

/-- Passing: priority goes to the other player; when both have passed, the top of the stack
resolves, or with nothing there the step ends. -/
def State.pass (state : State) : Outcome State :=
  match state.stage with
  | .priority false => state.grant state.acting.other true
  | .priority true =>
    match state.stack with
    | top :: rest => (({ state with stack := rest } : State).resolve top).grant state.active false
    | [] => state.advance
  | _ => .next state

/-- What a move does. -/
def State.apply (state : State) : Move → Outcome State
  | .land card =>
    ({ state.update state.acting (fun player =>
        { player.enter state.number card with
          hand := player.hand.erase card
          landsPlayed := player.landsPlayed + 1 }) with
      number := state.number + 1 } : State).grant state.acting false
  | .cast card spent target =>
    ({ state.update state.acting (fun player =>
        { player with
          hand := player.hand.erase card
          pool := spent.foldl List.erase player.pool }) with
      stack := .spell state.acting card target :: state.stack } : State).grant state.acting false
  | .activate number ability spent target =>
    let player := state.player state.acting
    match lookup player.battlefield number,
        useAbility player.battlefield player.pool number ability spent with
    | some permanent, some used =>
      let paid := state.update state.acting fun player =>
        { player with
          battlefield := used.battlefield
          graveyard := player.graveyard ++ used.buried
          pool := used.pool }
      let pushed := if ability.isMana then paid else
        { paid with
          stack := .ability state.acting (permanent.number, permanent.card.keywords)
            ability.effects target :: paid.stack }
      pushed.grant state.acting false
    | _, _ => .next state
  | .pass => state.pass
  | .attack number =>
    .next { state.update state.acting (·.change number Permanent.onAttack) with
      attackers := number :: state.attackers }
  | .block blocker attacker =>
    .next { state with blocks := (blocker, attacker) :: state.blocks }
  | .done =>
    match state.stage with
    | .attacking | .blocking => state.grant state.active false
    | .dividing => state.deal.grant state.active false
    | .discarding | .keeping _ => state.advance
    | .priority _ => .next state
  | .assign blocker =>
    let next := { state with assigned := blocker :: state.assigned }
    if next.divisions.isEmpty then next.deal.grant state.active false else .next next
  | .discard card =>
    let next := state.update state.acting fun player =>
      { player with hand := player.hand.erase card, graveyard := player.graveyard ++ [card] }
    if handSize < (next.player state.acting).hand.length then .next next else next.advance
  | .keep number =>
    match state.stage with
    | .keeping side => (state.update state.acting (·.keep number)).grant side false
    | _ => .next state

/-! ## What the player to move sees -/

/-- A card of a hand, as a player knows it. -/
inductive HandCard where
  | known (card : Card)
  | unknown

/-- What the player to move sees: not the order of a library, nor the opponent's cards. Their own
hand is all known, so it is a list of cards. -/
structure View where
  /-- Which player is looking. -/
  side : Side
  turn : Nat
  phase : Phase
  active : Side
  stage : Stage
  stack : List Object
  attackers : List Nat
  blocks : List (Nat × Nat)
  assigned : List Nat
  life : Nat
  hand : List Card
  battlefield : List Permanent
  pool : List Color
  allowance : Nat
  landsPlayed : Nat
  graveyard : List Card
  librarySize : Nat
  theirLife : Nat
  theirBattlefield : List Permanent
  theirPool : List Color
  theirGraveyard : List Card
  theirHand : List HandCard
  theirLibrarySize : Nat

def State.view (state : State) : View :=
  let me := state.player state.acting
  let them := state.player state.acting.other
  { side := state.acting
    turn := state.turn
    phase := state.phase
    active := state.active
    stage := state.stage
    stack := state.stack
    attackers := state.attackers
    blocks := state.blocks
    assigned := state.assigned
    life := me.life
    hand := me.hand
    battlefield := me.battlefield
    pool := me.pool
    allowance := me.allowance
    landsPlayed := me.landsPlayed
    graveyard := me.graveyard
    librarySize := me.library.size
    theirLife := them.life
    theirBattlefield := them.battlefield
    theirPool := them.pool
    theirGraveyard := them.graveyard
    theirHand := them.hand.map fun _ => .unknown
    theirLibrarySize := them.library.size }

/-! ## What shows that games end

It is only used in statements and proofs. Every legal move that does not end the game lowers
`State.measure`, comparing the first number, then the second, and so on. -/

noncomputable def Permanent.value (blocks : List (Nat × Nat)) (permanent : Permanent) : Nat :=
  2 + (if permanent.tapped then 0 else 2)
    + (if blocks.any (·.1 = permanent.number) then 0 else 1)

noncomputable def Player.value (blocks : List (Nat × Nat)) (player : Player) : Nat :=
  7 * player.hand.length + (player.battlefield.map (Permanent.value blocks)).sum

noncomputable def Object.value : Object → Nat
  | .spell _ card _ => if card.isCreature then 6 else 1
  | .ability .. => 1

/-- What is left to do without leaving the step. -/
noncomputable def State.inStep (state : State) : Nat :=
  4 * (state.a.value state.blocks + state.b.value state.blocks
      + (state.stack.map Object.value).sum
      + match state.stage with
        | .attacking => ((state.player state.acting).battlefield.map fun p =>
            if p.number ∈ state.attackers then 0 else 1).sum
        | .dividing => (state.attacking.map state.owed).sum
        | _ => 0)
    + match state.stage with
      | .priority true | .keeping _ => 0
      | .priority false => 1
      | _ => 2

/-- How far the next draw is, in steps; the first turn, which does not draw, is further. -/
noncomputable def State.wait (state : State) : Nat :=
  match state.phase with
  | .untap => 14
  | .upkeep => if state.turn ≤ 1 then 13 else 1
  | .draw => 12
  | .firstMain => 11
  | .beginCombat => 10
  | .attackers => 9
  | .blockers => 8
  | .damage early => if early then 7 else 6
  | .endCombat => 5
  | .secondMain => 4
  | .ending => 3
  | .cleanup => 2

noncomputable def State.measure (state : State) : Nat × Nat × Nat × Nat :=
  (if state.turn = 0 then 1 else 0,
    state.a.library.cards.length + state.b.library.cards.length,
    state.wait, state.inStep)

end Mtg
