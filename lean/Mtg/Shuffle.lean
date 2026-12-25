import Cli
import Mtg.Deck
import SeededShuffle

/-! `mtg shuffle`: its option types and what it prints. -/

namespace Mtg

open Cli

/-- A decimal number that fits in 64 bits. -/
def word? (text : String) : Option UInt64 := do
  let number ← decimal? text
  guard (number < 2 ^ 64)
  return UInt64.ofNat number

instance : ParseableType UInt64 := ⟨"UInt64", word?⟩

instance : ParseableType Counts := ⟨"Counts", Counts.parse?⟩

/-- The value of an option that must be given. Its type was checked while parsing. -/
def required (parsed : Parsed) (name : String) (τ : Type) [ParseableType τ] : Except String τ :=
  match (parsed.flag? name).bind (·.as? τ) with
  | some value => .ok value
  | none => .error s!"Missing required flag `--{name}`."

/-- The line `mtg shuffle` prints, or what is wrong with its options. -/
def shuffledLine (parsed : Parsed) : Except String String := do
  let counts ← required parsed "cards" Counts
  let seed ← required parsed "seed" UInt64
  let stream ← required parsed "stream" UInt64
  let order := SeededShuffle.shuffle counts.deck seed stream counts.short_deck
  return " ".intercalate (order.map toString)

end Mtg
