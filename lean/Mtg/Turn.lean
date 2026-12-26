import Mtg.Cards
import TurnGame

/-! The rules: what the game holds between two moves, which moves are legal and what they do.
Which legal move is made is the strategy's business (`Strategy.lean`). Reviewed by a person.

A turn begins with the untap, the draw and the attack, which leave no choice, and goes on with
the moves. The libraries are part of the state, so their order is settled from the start.

SAFE-1: nothing is indexed, and life, a `Nat`, stops at 0. -/

namespace Mtg

open TurnGame

/-! ## Paying a cost

A set of lands pays a cost when it holds as many lands as the cost's total and each colour letter
can be given its own land in the set that makes that colour. The others pay the generic part,
whatever they make. -/

/-- Whether each colour letter can be given its own land of `lands` that makes that colour. Lands
of one card are interchangeable, so each card is tried once. -/
def covers : List Color → List Card → Bool
  | [], _ => true
  | color :: colored, lands =>
    lands.eraseDups.any fun land => decide (color ∈ land.makes) && covers colored (lands.erase land)

/-- Whether some set of these lands pays the cost. -/
def payable (cost : Cost) (lands : List Card) : Bool :=
  decide (cost.total ≤ lands.length) && covers cost.colored lands

/-- The sets of `n` of these lands, each once: with the first card, or with no copy of it. -/
def choose : Nat → List Card → List (List Card)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, land :: rest =>
    if rest.length < n then []
    else (choose n rest).map (land :: ·) ++ choose (n + 1) (rest.removeAll [land])
termination_by _ lands => lands.length
decreasing_by
  · simp
  · exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- The sets of `untapped` lands that pay the cost. -/
def payments (cost : Cost) (untapped : List Card) : List (List Card) :=
  (choose cost.total untapped).filter (covers cost.colored)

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
  /-- Their lands on the battlefield, in card order. -/
  lands : List Card
  /-- Those of them that are untapped, in card order. -/
  untapped : List Card
  /-- Their creatures on the battlefield. -/
  creatures : List Card
  library : Library

/-- The player with `card` added to their hand. -/
def Player.take (player : Player) (card : Card) : Player :=
  { player with hand := card :: player.hand }

def startingLife : Nat := 20

def handSize : Nat := 7

/-- A player at the start, holding the first cards of their library. -/
def Player.deal (library : List Card) : Player :=
  ⟨startingLife, library.take handSize, [], [], [], .ofList (library.drop handSize)⟩

/-- The front card of the library goes to the hand; `none` if the library is empty. -/
def Player.draw (player : Player) : Option Player :=
  match player.library with
  | ⟨[], _, _⟩ => none
  | ⟨card :: rest, size, sized⟩ =>
    some ({ player with library := ⟨rest, size - 1, by simp [sized]⟩ }.take card)

def Player.untap (player : Player) : Player :=
  { player with untapped := player.lands }

/-- A land held enters the battlefield, untapped. -/
def Player.playLand (player : Player) (land : Card) : Player :=
  { player with
    hand := player.hand.erase land
    lands := List.merge [land] player.lands Card.le
    untapped := List.merge [land] player.untapped Card.le }

/-- A creature held enters the battlefield, the lands `tapped` for it. -/
def Player.deploy (player : Player) (creature : Card) (tapped : List Card) : Player :=
  { player with
    hand := player.hand.erase creature
    untapped := tapped.foldl List.erase player.untapped
    creatures := creature :: player.creatures }

def Player.attack (player : Player) : Nat := (player.creatures.map (·.power)).sum

/-- The game between two moves. -/
structure State where
  /-- The turn number, 1 on the first turn. -/
  turn : Nat
  /-- Whether the mover has played a land this turn. -/
  landPlayed : Bool
  /-- Whose turn it is. -/
  mover : Side
  /-- The player about to move. -/
  me : Player
  /-- Their opponent. -/
  them : Player

inductive Move where
  | land (card : Card)
  /-- Cast a creature, tapping these lands. -/
  | cast (card : Card) (tapped : List Card)
  | endTurn
deriving DecidableEq

/-- The card a move plays. It is only used in statements and proofs. -/
noncomputable def Move.card? : Move → Option Card
  | .land card => some card
  | .cast card _ => some card
  | .endTurn => none

/-- Play a land held, if none has been played this turn; cast a creature held, tapping a set of
untapped lands that pays its cost; or end the turn. -/
def State.moves (state : State) : List Move :=
  let held := state.me.hand.eraseDups
  (if state.landPlayed then [] else (held.filter (·.isLand)).map .land)
    ++ (held.filter (!·.isLand)).flatMap (fun card =>
      (payments card.cost state.me.untapped).map (.cast card))
    ++ [.endTurn]

/-- The next turn, the opponent's, before it has begun. -/
def State.pass (state : State) : State :=
  ⟨state.turn + 1, false, state.mover.other, state.them, state.me⟩

/-- The start of a turn after the first: the untap, the draw, then the attack. -/
def State.begin (state : State) : Outcome State :=
  match state.me.untap.draw with
  | none => .won state.mover.other
  | some me =>
    let life := state.them.life - me.attack
    if life = 0 then .won state.mover
    else .next { state with me, them := { state.them with life } }

/-- What a move does. -/
def State.apply (state : State) : Move → Outcome State
  | .land card => .next { state with landPlayed := true, me := state.me.playLand card }
  | .cast card tapped => .next { state with me := state.me.deploy card tapped }
  | .endTurn => state.pass.begin

/-- What the player to move sees: not the order of a library, nor the opponent's hand. -/
structure View where
  turn : Nat
  landPlayed : Bool
  life : Nat
  hand : List Card
  lands : List Card
  untapped : List Card
  creatures : List Card
  librarySize : Nat
  theirLife : Nat
  theirLands : List Card
  theirUntapped : List Card
  theirCreatures : List Card
  theirHandSize : Nat
  theirLibrarySize : Nat

def State.view (state : State) : View :=
  { turn := state.turn
    landPlayed := state.landPlayed
    life := state.me.life
    hand := state.me.hand
    lands := state.me.lands
    untapped := state.me.untapped
    creatures := state.me.creatures
    librarySize := state.me.library.size
    theirLife := state.them.life
    theirLands := state.them.lands
    theirUntapped := state.them.untapped
    theirCreatures := state.them.creatures
    theirHandSize := state.them.hand.length
    theirLibrarySize := state.them.library.size }

/-- What every move that does not end the game lowers: a play takes a card from a hand, and
ending a turn takes a card from a library, adding one card to a hand. It is only used in
proofs. -/
noncomputable def State.count (state : State) : Nat :=
  2 * (state.me.library.cards.length + state.them.library.cards.length)
    + state.me.hand.length + state.them.hand.length

end Mtg
