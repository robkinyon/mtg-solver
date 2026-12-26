import Mtg.Deck
import Mtg.Strategy
import Mtg.TurnLemmas
import SeededShuffle

/-! A game, from the deal until a winner. Reviewed by a person. -/

namespace Mtg

open TurnGame

/-- The game of creatures and lands, on the turn-game layer. -/
def creatureGame : Game State Move View where
  mover := State.mover
  moves := State.moves
  some_move := State.some_move
  apply := State.apply
  view := State.view
  counted := ⟨State.count, State.apply_lowers⟩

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
  ⟨1, .upkeep, first, .deal mine, .deal theirs⟩

/-- The state game `number` starts in. -/
def opening (deckA deckB : Deck) (seed : UInt64) (number : Nat) : State :=
  let first := opener number
  .start first (library deckA deckB seed number first)
    (library deckA deckB seed number first.other)

/-- The creature cards of a deck, each once. -/
def creaturesOf (deck : Deck) : List Card :=
  (deck.cards.filter (!·.isLand)).eraseDups

/-- Each side plays the one strategy, knowing its own deck. -/
def strategies (deckA deckB : Deck) : Side → Strategy View Move
  | .a => strategy (creaturesOf deckA)
  | .b => strategy (creaturesOf deckB)

/-- The winner of game `number`.

SAMPLE-1: a function of the decks, the seed and the game's number; the one strategy is part of
the rules. -/
def game (deckA deckB : Deck) (seed : UInt64) (number : Nat) : Side :=
  creatureGame.play (strategies deckA deckB) (opening deckA deckB seed number)

/-- The winners of games 0 to `games - 1`. -/
def winners (deckA deckB : Deck) (seed : UInt64) (games : Nat) : List Side :=
  (List.range games).map (game deckA deckB seed)

end Mtg
