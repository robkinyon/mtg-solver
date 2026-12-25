import Cli
import SeededShuffle

/-! `mtg shuffle`: its option types and what it prints. -/

namespace Mtg

open Cli

/-- A decimal number: digits alone, so no sign, spaces or separators. -/
def decimal? (text : String) : Option Nat :=
  if text.all Char.isDigit then text.toNat? else none

/-- A decimal number that fits in 64 bits. -/
def word? (text : String) : Option UInt64 := do
  let number ← decimal? text
  guard (number < 2 ^ 64)
  return UInt64.ofNat number

instance : ParseableType UInt64 := ⟨"UInt64", word?⟩

/-- The most cards a deck may hold. -/
def maxCards : Nat := 10000

/-- How many copies the deck holds of card 0, card 1 and so on. -/
structure Counts where
  copies : List Nat
  small : copies.sum ≤ maxCards

/-- Comma-separated numbers of copies, at most `maxCards` cards in all. -/
def Counts.parse? (text : String) : Option Counts := do
  let copies ← (text.splitOn ",").mapM decimal?
  if small : copies.sum ≤ maxCards then some ⟨copies, small⟩ else none

instance : ParseableType Counts := ⟨"Counts", Counts.parse?⟩

/-- The cards in card order, all copies of card 0 first. -/
def Counts.deck (counts : Counts) : List Nat :=
  counts.copies.zipIdx.flatMap fun (copies, card) => List.replicate copies card

theorem Counts.short_deck (counts : Counts) : counts.deck.length < 2 ^ 64 := by
  have length : counts.deck.length = counts.copies.sum := by
    simp [Counts.deck, List.length_flatMap]
  have := counts.small
  unfold maxCards at this
  omega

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
