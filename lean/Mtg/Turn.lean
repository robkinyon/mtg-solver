import Mtg.Deck
import TurnGame

/-! The moves of the game between two decks of creatures and blanks. Reviewed by a person.

A turn begins with the draw and the attack, which leave no choice, and goes on with the moves:
play a creature held, or end the turn. The libraries are part of the state, so their order is
settled from the start.

SAFE-1: nothing is indexed, and life, a `Nat`, stops at 0. -/

namespace Mtg

open TurnGame

/-- The cards not yet drawn, front first. Their number is kept too, so that a view costs the same
however many there are. -/
structure Library where
  cards : List Card
  size : Nat
  sized : size = cards.length

def Library.ofList (cards : List Card) : Library := ⟨cards, cards.length, rfl⟩

/-- A player. Only how many blanks they hold and the total power on their battlefield can
matter, so that is what is kept of those. -/
structure Player where
  life : Nat
  creatures : List Card
  blanks : Nat
  power : Nat
  library : Library

/-- The player with `card` added to their hand. -/
def Player.take (player : Player) (card : Card) : Player :=
  if card = 0 then { player with blanks := player.blanks + 1 }
  else { player with creatures := card :: player.creatures }

def startingLife : Nat := 20

def handSize : Nat := 7

/-- A player at the start, holding the first cards of their library. -/
def Player.deal (library : List Card) : Player :=
  (library.take handSize).foldl Player.take ⟨startingLife, [], 0, 0, .ofList (library.drop handSize)⟩

/-- The front card of the library goes to the hand; `none` if the library is empty. -/
def Player.draw (player : Player) : Option Player :=
  match player.library with
  | ⟨[], _, _⟩ => none
  | ⟨card :: rest, size, sized⟩ =>
    some ({ player with library := ⟨rest, size - 1, by simp [sized]⟩ }.take card)

/-- A creature held enters the battlefield. -/
def Player.deploy (player : Player) (creature : Card) : Player :=
  { player with
    creatures := player.creatures.erase creature
    power := player.power + creature }

/-- The game between two moves. -/
structure State where
  /-- Whose turn it is. -/
  mover : Side
  /-- The player about to move. -/
  me : Player
  /-- Their opponent. -/
  them : Player

inductive Move where
  | play (creature : Card)
  | endTurn

/-- Play any creature held, the highest power listed first, or end the turn. -/
def State.moves (state : State) : List Move :=
  (state.me.creatures.mergeSort fun first second => second ≤ first).map .play ++ [.endTurn]

/-- The same game with the opponent to move. -/
def State.pass (state : State) : State :=
  ⟨state.mover.other, state.them, state.me⟩

/-- The start of a turn after the first: the draw, then the attack. -/
def State.begin (state : State) : Outcome State :=
  match state.me.draw with
  | none => .won state.mover.other
  | some me =>
    let life := state.them.life - me.power
    if life = 0 then .won state.mover
    else .next { state with me, them := { state.them with life } }

/-- What a move does. -/
def State.apply (state : State) : Move → Outcome State
  | .play creature => .next { state with me := state.me.deploy creature }
  | .endTurn => state.pass.begin

/-- What the player to move sees: not the order of a library, nor the opponent's hand. -/
structure View where
  life : Nat
  creatures : List Card
  blanks : Nat
  power : Nat
  librarySize : Nat
  theirLife : Nat
  theirPower : Nat
  theirLibrarySize : Nat

def State.view (state : State) : View :=
  { life := state.me.life
    creatures := state.me.creatures
    blanks := state.me.blanks
    power := state.me.power
    librarySize := state.me.library.size
    theirLife := state.them.life
    theirPower := state.them.power
    theirLibrarySize := state.them.library.size }

/-- What every move that does not end the game lowers: a play takes a creature from a hand, and
ending a turn takes a card from a library, adding at most one creature to a hand. It is only used
in proofs. -/
noncomputable def State.count (state : State) : Nat :=
  2 * (state.me.library.cards.length + state.them.library.cards.length)
    + state.me.creatures.length + state.them.creatures.length

end Mtg
