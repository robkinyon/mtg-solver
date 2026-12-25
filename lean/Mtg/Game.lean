import Mtg.TurnLemmas
import SeededShuffle

/-! A game: turns from the deal until a winner. Reviewed by a person.

SAFE-2: `play` recurses on the cards left to draw. -/

namespace Mtg

/-- The library to draw from and what is left of it, if this turn draws. -/
def State.fromLibrary (state : State) (library : List Card) : Option Card × List Card :=
  if state.opening then (none, library) else (library.head?, library.tail)

/-- The winner, from `state` with `mine` the library of the player to move.

GAME-3: this is a total function into the two sides, so every game ends and has one winner. -/
def play (state : State) (mine theirs : List Card) : Side :=
  match _turn : state.turn (state.fromLibrary mine).1 with
  | .error winner => winner
  | .ok next => play next theirs (state.fromLibrary mine).2
termination_by mine.length + theirs.length + state.opening.toNat
decreasing_by
  have later := (state.turn_alternates next _ _turn).2
  cases opening : state.opening with
  | true => simp [State.fromLibrary, opening, later]; omega
  | false =>
    cases mine with
    | nil =>
      simp [State.fromLibrary, opening, state.turn_empty opening] at _turn
    | cons card rest => simp [State.fromLibrary, opening, later]; omega

/-- A opens even games and B odd ones. -/
def opener (number : Nat) : Side :=
  if number % 2 = 0 then .a else .b

/-- The library each side starts game `number` with. -/
def library (deckA deckB : Deck) (seed : UInt64) (number : Nat) : Side → List Card
  | .a => SeededShuffle.shuffle deckA.cards seed (UInt64.ofNat (2 * number)) deckA.short
  | .b => SeededShuffle.shuffle deckB.cards seed (UInt64.ofNat (2 * number + 1)) deckB.short

/-- The state before the first turn, with `mine` the library of the player who opens. -/
def State.start (first : Side) (mine theirs : List Card) : State :=
  ⟨first, true, .deal mine, .deal theirs⟩

/-- The winner of game `number`.

SAMPLE-1: a function of the decks, the seed and the game's number; the one strategy, to play
every creature, is part of the rules. -/
def game (deckA deckB : Deck) (seed : UInt64) (number : Nat) : Side :=
  let first := opener number
  let mine := library deckA deckB seed number first
  let theirs := library deckA deckB seed number first.other
  play (.start first mine theirs) (mine.drop handSize) (theirs.drop handSize)

/-- The winners of games 0 to `games - 1`. -/
def winners (deckA deckB : Deck) (seed : UInt64) (games : Nat) : List Side :=
  (List.range games).map (game deckA deckB seed)

end Mtg
