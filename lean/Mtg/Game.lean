import Mtg.TurnLemmas
import SeededShuffle

/-! A game, from the deal until a winner. Reviewed by a person. -/

namespace Mtg

open TurnGame

/-- The game of creatures and blanks, on the turn-game layer. -/
def creatureGame : Game State Move View where
  mover := State.mover
  moves := State.moves
  some_move := State.some_move
  apply := State.apply
  view := State.view
  counted := ⟨State.count, State.apply_lowers⟩

/-- Plays a creature while it can, the highest power first, then ends the turn: the first of the
legal moves as `State.moves` lists them.

Not inlined, so that the coverage check sees it run. -/
@[noinline] def greedy : Strategy View Move :=
  fun _ moves nonEmpty => ⟨moves.head nonEmpty, List.head_mem nonEmpty⟩

/-- A opens even games and B odd ones. -/
def opener (number : Nat) : Side :=
  if number % 2 = 0 then .a else .b

/-- The library each side starts game `number` with. -/
def library (deckA deckB : Deck) (seed : UInt64) (number : Nat) : Side → List Card
  | .a => SeededShuffle.shuffle deckA.cards seed (UInt64.ofNat (2 * number)) deckA.short
  | .b => SeededShuffle.shuffle deckB.cards seed (UInt64.ofNat (2 * number + 1)) deckB.short

/-- The state before the first move, with `mine` the library of the player who opens. The first
turn has no draw, and nothing to attack with. -/
def State.start (first : Side) (mine theirs : List Card) : State :=
  ⟨first, .deal mine, .deal theirs⟩

/-- The winner of game `number`.

SAMPLE-1: a function of the decks, the seed and the game's number; the one strategy is part of
the rules. -/
def game (deckA deckB : Deck) (seed : UInt64) (number : Nat) : Side :=
  let first := opener number
  creatureGame.play (fun _ => greedy) (.start first (library deckA deckB seed number first)
    (library deckA deckB seed number first.other))

/-- The winners of games 0 to `games - 1`. -/
def winners (deckA deckB : Deck) (seed : UInt64) (games : Nat) : List Side :=
  (List.range games).map (game deckA deckB seed)

end Mtg
