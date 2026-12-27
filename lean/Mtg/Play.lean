import Mtg.Game
import Mtg.Shuffle

/-! `mtg play`: its option types and what it prints. -/

namespace Mtg

open Cli TurnGame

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
def letter : Side → Char
  | .a => 'A'
  | .b => 'B'

/-- The deck given by this option, of cards of `catalog`. -/
def deckOption (catalog : List Card) (parsed : Parsed) (name : String) : Except String Deck := do
  let text ← required parsed name String
  match Deck.parse? catalog text with
  | some deck => .ok deck
  | none => .error s!"Invalid type of argument `{text}` for flag `--{name} : Deck`."

/-- The line `mtg play` prints for the card file read as `file`, or what is wrong with its options. -/
def playedLine (path : String) (file : Option Data) (parsed : Parsed) : Except String String := do
  let some catalog := file.bind Catalog.ofData? | .error s!"The card file `{path}` is refused."
  let deckA ← deckOption catalog parsed "deck-a"
  let deckB ← deckOption catalog parsed "deck-b"
  let seed ← required parsed "seed" UInt64
  let games ← required parsed "games" Games
  return String.ofList ((winners deckA deckB seed games.count).map letter)

end Mtg
