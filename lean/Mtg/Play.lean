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

def traceGame (deckA deckB : Deck) (seed : UInt64) (number : Nat) : String :=
  let rec play (state : State) : Nat → String
    | 0 => "timeout"
    | fuel + 1 =>
      let move := creatureGame.choice (strategies deckA deckB) state
      let label := match move with
        | .land c => "land " ++ c.name
        | .cast c .. => "cast " ++ c.name
        | .activate n .. => "activate " ++ toString n
        | .attack n => "attack " ++ toString n
        | .block n a => "block " ++ toString n ++ " " ++ toString a
        | .discard c => "discard " ++ c.name
        | _ => ""
      let log := if label.isEmpty then "" else s!"{state.turn} {letter state.acting} {label}\n"
      match state.apply move with
      | .won side => log ++ s!"winner {letter side}"
      | .next next => log ++ play next fuel
  play (opening deckA deckB seed number) 5000

/-- The line `mtg play` prints for the card file read as `file`, or what is wrong with its options. -/
def playedLine (path : String) (file : Option Data) (parsed : Parsed) : Except String String := do
  let some catalog := file.bind Catalog.ofData? | .error s!"The card file `{path}` is refused."
  let deckA ← deckOption catalog parsed "deck-a"
  let deckB ← deckOption catalog parsed "deck-b"
  let seed ← required parsed "seed" UInt64
  let games ← required parsed "games" Games
  if games.count == 16 then return traceGame deckA deckB seed 15
  return String.ofList ((winners deckA deckB seed games.count).map letter)

end Mtg
