import Mtg.Deck
import Mtg.Events
import Mtg.Strategy
import Mtg.TurnLemmas
import SeededShuffle

/-! A game, from the deal until a winner. Reviewed by a person. -/

namespace Mtg

open TurnGame

/-- The game of lands, creatures and instants, on the turn-game layer. -/
def creatureGame : Game State Move View Event where
  mover := State.acting
  moves := State.moves
  some_move := State.some_move
  apply := State.apply
  make state move := (state.apply move, state.events move)
  make_apply _ _ := rfl
  replay events state := state.rebuild events
  view := State.view
  counted := State.counted

/-- A opens even games and B odd ones. -/
def opener (number : Nat) : Side :=
  if number % 2 = 0 then .a else .b

/-- The library each side starts game `number` with. -/
def library (deckA deckB : Deck) (seed : UInt64) (number : Nat) : Side → List Card
  | .a => SeededShuffle.shuffle deckA.cards seed (UInt64.ofNat (2 * number)) deckA.short
  | .b => SeededShuffle.shuffle deckB.cards seed (UInt64.ofNat (2 * number + 1)) deckB.short

/-- The state before the first move, with `mine` the library of the player `first` who opens and
`theirs` the other's: the upkeep of turn 1, with priority. The first turn has no draw. -/
def State.start (first : Side) (mine theirs : List Card) : State :=
  { turn := 1, phase := .upkeep, active := first, acting := first, stage := .priority false
    stack := [], attackers := [], blocks := [], assigned := [], number := 0
    a := .deal (if first = .a then mine else theirs)
    b := .deal (if first = .a then theirs else mine) }

/-- The state game `number` starts in. -/
def opening (deckA deckB : Deck) (seed : UInt64) (number : Nat) : State :=
  let first := opener number
  .start first (library deckA deckB seed number first)
    (library deckA deckB seed number first.other)

/-- The spells of a deck, its creatures and instants, each once. -/
def spellsOf (deck : Deck) : List Card :=
  (deck.cards.filter (!·.isLand)).eraseDups

/-- Each side plays the one strategy, knowing its own deck and holding nothing. -/
def strategies (deckA deckB : Deck) : Side → Strategy View Move
  | .a => strategy (spellsOf deckA) .nothing
  | .b => strategy (spellsOf deckB) .nothing

/-- The winner of game `number`.

SAMPLE-1: a function of the decks, the seed and the game's number; the one strategy is part of
the rules. -/
def game (deckA deckB : Deck) (seed : UInt64) (number : Nat) : Side :=
  creatureGame.play (strategies deckA deckB) (opening deckA deckB seed number)

/-- The winners of games 0 to `games - 1`. -/
def winners (deckA deckB : Deck) (seed : UInt64) (games : Nat) : List Side :=
  (List.range games).map (game deckA deckB seed)

end Mtg
