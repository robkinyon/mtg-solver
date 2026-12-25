import Mtg.Game
import Mtg.Shuffle

/-! `mtg play`: its option types and what it prints. -/

namespace Mtg

open Cli

instance : ParseableType Deck := ⟨"Deck", Deck.parse?⟩

/-- The most games one run may play. -/
def maxGames : Nat := 100000

/-- How many games to play. -/
structure Games where
  count : Nat

/-- From 1 to `maxGames`. -/
def Games.parse? (text : String) : Option Games := do
  let count ← decimal? text
  guard (0 < count ∧ count ≤ maxGames)
  return ⟨count⟩

instance : ParseableType Games := ⟨"Games", Games.parse?⟩

/-- The letter `mtg play` prints for a winner. -/
def Side.letter : Side → Char
  | .a => 'A'
  | .b => 'B'

/-- The line `mtg play` prints, or what is wrong with its options. -/
def playedLine (parsed : Parsed) : Except String String := do
  let deckA ← required parsed "deck-a" Deck
  let deckB ← required parsed "deck-b" Deck
  let seed ← required parsed "seed" UInt64
  let games ← required parsed "games" Games
  return String.ofList ((winners deckA deckB seed games.count).map Side.letter)

end Mtg
