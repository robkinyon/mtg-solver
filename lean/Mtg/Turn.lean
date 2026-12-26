import Mtg.Cards
import TurnGame

/-! The rules: what the game holds between two moves, which moves are legal and what they do.
Which legal move is made is the strategy's business (`Strategy.lean`). Reviewed by a person.

A turn is seven phases. The untap leaves no choice; in each of the others moves are made until
the mover passes. The libraries are part of the state, so their order is settled from the start.

SAFE-1: the one look up by place, in `Player.activate`, is checked, and life, a `Nat`, stops at
0. -/

namespace Mtg

open TurnGame

/-! ## Can lands pay?

A source of mana is given by the colours it can give: an untapped land by those it makes, a mana
in a pool by its own. Some sources can pay a cost when each colour letter can be given its own
source of that colour, with further ones for the generic part. -/

/-- Whether each colour letter can be given its own source. Like sources are interchangeable, so
each kind is tried once. -/
def covers : List Color → List (List Color) → Bool
  | [], _ => true
  | color :: colored, sources =>
    sources.eraseDups.any fun source =>
      decide (color ∈ source) && covers colored (sources.erase source)

def payable (cost : ManaCost) (sources : List (List Color)) : Bool :=
  decide (cost.total ≤ sources.length) && covers cost.colored sources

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

/-- One thing on a battlefield. -/
structure Permanent where
  card : Card
  tapped : Bool
  /-- Whether its controller has had it since their turn began. -/
  since : Bool

/-- A card as it enters the battlefield. -/
def Permanent.entering (card : Card) : Permanent := ⟨card, false, false⟩

/-- A cost as far as it is paid: the permanent that has it, if one does, the mana left in the
pool and the mana taken. -/
structure Paid where
  source : Option Permanent
  pool : List Color
  spent : List Color

/-- The ways to pay one more thing. -/
def Component.pay (paid : Paid) : Component → List Paid
  | .mana cost => (spends cost paid.pool).map fun spent =>
      { paid with pool := spent.foldl List.erase paid.pool, spent := paid.spent ++ spent }
  | .tap => (paid.source.filter (!·.tapped)).toList.map fun permanent =>
      { paid with source := some { permanent with tapped := true } }

/-- The ways to pay every thing of a cost, from as far as it is paid. -/
def payFrom : Cost → Paid → List Paid
  | [], paid => [paid]
  | component :: rest, paid => (component.pay paid).flatMap (payFrom rest)

/-- Every way to pay the whole cost; none if it cannot be paid. -/
def pay (cost : Cost) (source : Option Permanent) (pool : List Color) : List Paid :=
  payFrom cost ⟨source, pool, []⟩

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
  /-- A move names a permanent by its place here. -/
  battlefield : List Permanent
  /-- Their unspent mana, a colour for each, in the order `W`, `U`, `B`, `R`, `G`. -/
  pool : List Color
  /-- How many lands they may play in a turn. -/
  allowance : Nat
  /-- How many they have played this turn. -/
  landsPlayed : Nat
  library : Library

/-- The player with `card` added to their hand. -/
def Player.take (player : Player) (card : Card) : Player :=
  { player with hand := card :: player.hand }

def startingLife : Nat := 20

def handSize : Nat := 7

def landAllowance : Nat := 1

/-- A player at the start, holding the first cards of their library. -/
def Player.deal (library : List Card) : Player :=
  ⟨startingLife, library.take handSize, [], [], landAllowance, 0, .ofList (library.drop handSize)⟩

/-- The front card of the library goes to the hand; `none` if the library is empty. -/
def Player.draw (player : Player) : Option Player :=
  match player.library with
  | ⟨[], _, _⟩ => none
  | ⟨card :: rest, size, sized⟩ =>
    some ({ player with library := ⟨rest, size - 1, by simp [sized]⟩ }.take card)

/-- Their permanents untap and are now theirs since the turn began; no land has been played. -/
def Player.untap (player : Player) : Player :=
  { player with
    battlefield := player.battlefield.map fun permanent =>
      { permanent with tapped := false, since := true }
    landsPlayed := 0 }

/-- Whether a permanent attacks: an untapped creature its controller has had since the turn
began. -/
def Permanent.attacks (permanent : Permanent) : Bool :=
  !permanent.card.isLand && permanent.since && !permanent.tapped

def Player.attack (player : Player) : Nat :=
  ((player.battlefield.filter Permanent.attacks).map (·.card.power)).sum

/-- The attackers become tapped. -/
def Player.attacked (player : Player) : Player :=
  { player with battlefield := player.battlefield.map fun permanent =>
      if permanent.attacks then { permanent with tapped := true } else permanent }

/-- A land held enters the battlefield. -/
def Player.playLand (player : Player) (land : Card) : Player :=
  { player with
    hand := player.hand.erase land
    battlefield := player.battlefield ++ [.entering land]
    landsPlayed := player.landsPlayed + 1 }

/-- Pay an ability's cost with the permanent at `place`, taking the mana `spent`, and add its
mana to the pool. -/
def Player.activate (player : Player) (place : Nat) (ability : Ability) (spent : List Color) :
    Player :=
  match player.battlefield[place]? with
  | none => player
  | some permanent =>
    match (pay ability.cost (some permanent) player.pool).find? (·.spent = spent) with
    | some ⟨some after, pool, _⟩ =>
      { player with
        battlefield := player.battlefield.set place after
        pool := Color.sorted (ability.adds :: pool) }
    | _ => player

/-- A card other than a land that has been cast and has not resolved. -/
structure Spell where
  card : Card

/-- Casting takes the card from the hand and the mana `spent` from the pool, and yields a
spell. -/
def Player.cast (player : Player) (card : Card) (spent : List Color) : Player × Spell :=
  ({ player with hand := player.hand.erase card, pool := spent.foldl List.erase player.pool },
    ⟨card⟩)

/-- Resolving a creature spell yields a creature.

Not inlined, so that the coverage check sees it run. -/
@[noinline] def Spell.resolve (spell : Spell) : Permanent := .entering spell.card

/-- Nothing can respond to a spell yet, so it resolves as part of the move that casts it. -/
def Player.castAndResolve (player : Player) (card : Card) (spent : List Color) : Player :=
  let (caster, spell) := player.cast card spent
  { caster with battlefield := caster.battlefield ++ [spell.resolve] }

/-- The phases of a turn, in order. -/
inductive Phase where
  | untap
  | upkeep
  | draw
  | firstMain
  | combat
  | secondMain
  | ending

def Phase.isMain : Phase → Bool
  | .firstMain | .secondMain => true
  | _ => false

/-- The game between two moves. -/
structure State where
  /-- The turn number, 1 on the first turn. -/
  turn : Nat
  phase : Phase
  /-- Whose turn it is. -/
  mover : Side
  /-- The player about to move. -/
  me : Player
  /-- Their opponent. -/
  them : Player

/-- A change of phase, the only one there is: both mana pools empty. -/
def State.enter (state : State) (phase : Phase) : State :=
  { state with
    phase
    me := { state.me with pool := [] }
    them := { state.them with pool := [] } }

inductive Move where
  | land (card : Card)
  /-- Use an ability of the permanent at this place, taking this mana from the pool for it. -/
  | activate (place : Nat) (ability : Ability) (spent : List Color)
  /-- Cast a creature card, taking this mana from the pool. -/
  | cast (card : Card) (spent : List Color)
  | pass
deriving DecidableEq

/-- The card a move plays. It is only used in statements and proofs. -/
noncomputable def Move.card? : Move → Option Card
  | .land card => some card
  | .cast card _ => some card
  | .activate .. => none
  | .pass => none

/-- In a main phase, play a land held, if the allowance is not used up, or cast a creature held,
paying its cost from the pool; in any phase but untap, use an ability whose cost can be paid; and
pass, always. -/
def State.moves (state : State) : List Move :=
  let held := state.me.hand.eraseDups
  let main := state.phase.isMain
  (if main ∧ state.me.landsPlayed < state.me.allowance then (held.filter (·.isLand)).map .land
    else [])
    ++ (if state.phase matches .untap then [] else
      state.me.battlefield.zipIdx.flatMap fun (permanent, place) =>
        permanent.card.abilities.flatMap fun ability =>
          (pay ability.cost (some permanent) state.me.pool).map fun paid =>
            .activate place ability paid.spent)
    ++ (if main then (held.filter (!·.isLand)).flatMap fun card =>
        (pay card.castCost none state.me.pool).map fun paid => .cast card paid.spent
      else [])
    ++ [.pass]

/-- Passing in the upkeep: the draw, which the game's first turn does without. -/
def State.drawStep (state : State) : Outcome State :=
  let state := state.enter .draw
  if state.turn ≤ 1 then .next state
  else
    match state.me.draw with
    | none => .won state.mover.other
    | some me => .next { state with me }

/-- Passing in the first main phase: the attack. -/
def State.combatStep (state : State) : Outcome State :=
  let state := state.enter .combat
  let life := state.them.life - state.me.attack
  if life = 0 then .won state.mover
  else .next { state with me := state.me.attacked, them := { state.them with life } }

/-- Passing in the end phase: the opponent's turn, untapped, at its upkeep. -/
def State.nextTurn (state : State) : State :=
  let theirs : State :=
    ⟨state.turn + 1, state.phase, state.mover.other, state.them, state.me⟩
  let untapped := theirs.enter .untap
  ({ untapped with me := untapped.me.untap } : State).enter .upkeep

/-- Passing goes on to the next phase. -/
def State.pass (state : State) : Outcome State :=
  match state.phase with
  | .untap => .next (state.enter .upkeep)
  | .upkeep => state.drawStep
  | .draw => .next (state.enter .firstMain)
  | .firstMain => state.combatStep
  | .combat => .next (state.enter .secondMain)
  | .secondMain => .next (state.enter .ending)
  | .ending => .next state.nextTurn

/-- What a move does. -/
def State.apply (state : State) : Move → Outcome State
  | .land card => .next { state with me := state.me.playLand card }
  | .activate place ability spent =>
    .next { state with me := state.me.activate place ability spent }
  | .cast card spent => .next { state with me := state.me.castAndResolve card spent }
  | .pass => state.pass

/-- A card of a hand, as a player knows it. -/
inductive HandCard where
  | known (card : Card)
  | unknown

/-- What the player to move sees: not the order of a library, nor the opponent's cards. Their own
hand is all known, so it is a list of cards. -/
structure View where
  turn : Nat
  phase : Phase
  life : Nat
  hand : List Card
  battlefield : List Permanent
  pool : List Color
  allowance : Nat
  landsPlayed : Nat
  librarySize : Nat
  theirLife : Nat
  theirBattlefield : List Permanent
  theirPool : List Color
  theirHand : List HandCard
  theirLibrarySize : Nat

def State.view (state : State) : View :=
  { turn := state.turn
    phase := state.phase
    life := state.me.life
    hand := state.me.hand
    battlefield := state.me.battlefield
    pool := state.me.pool
    allowance := state.me.allowance
    landsPlayed := state.me.landsPlayed
    librarySize := state.me.library.size
    theirLife := state.them.life
    theirBattlefield := state.them.battlefield
    theirPool := state.them.pool
    theirHand := state.them.hand.map fun _ => .unknown
    theirLibrarySize := state.them.library.size }

/-! ## What shows that games end

It is only used in proofs. -/

noncomputable def Player.cards (player : Player) : Nat :=
  player.library.cards.length + player.hand.length + player.battlefield.length

noncomputable def Player.ready (player : Player) : Nat :=
  player.battlefield.countP (!·.tapped)

/-- How far the next draw is, in passes; the first turn, which does not draw, is further. -/
noncomputable def State.wait (state : State) : Nat :=
  (if state.turn = 0 then 8 else 0) +
    match state.phase with
    | .untap => 8
    | .upkeep => if state.turn ≤ 1 then 7 else 1
    | .draw => 6
    | .firstMain => 5
    | .combat => 4
    | .secondMain => 3
    | .ending => 2

/-- What every move that does not end the game lowers. A play takes a card from a hand, an
ability of a card file taps a permanent, and a pass comes nearer the next draw, which takes a
card from a library. Each counts for more than all that can grow back after it. -/
noncomputable def State.count (state : State) : Nat :=
  let step := state.me.cards + state.them.cards + 1
  (state.me.library.cards.length + state.them.library.cards.length) * (8 * step)
    + state.wait * step
    + 2 * (state.me.hand.length + state.them.hand.length)
    + (state.me.ready + state.them.ready)

end Mtg
