/-! Decks as the command line writes them: the number of copies of each card, and for a game
the powers of the cards. -/

namespace Mtg

/-- A decimal number: digits alone, so no sign, spaces or separators. -/
def decimal? (text : String) : Option Nat :=
  if text.all Char.isDigit then text.toNat? else none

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

/-- The cards in card order, all copies of card 0 first. -/
def Counts.deck (counts : Counts) : List Nat :=
  counts.copies.zipIdx.flatMap fun (copies, card) => List.replicate copies card

/-- Spec: chapter 2, "the counts total at most 10000"; SAFE-1.
Why: the shuffle only accepts decks shorter than 2^64, and this turns the limit into that fact.
-/
theorem Counts.short_deck (counts : Counts) : counts.deck.length < 2 ^ 64 := by
  have length : counts.deck.length = counts.copies.sum := by
    simp [Counts.deck, List.length_flatMap]
  have := counts.small
  unfold maxCards at this
  omega

/-- A card is its power: a creature from 1 to `maxPower`, or a blank, 0. -/
abbrev Card := Nat

def maxPower : Nat := 20

/-- A deck of a game. Its card 0 is the strongest creature, so its card order runs from the
highest power down to the blanks. -/
structure Deck where
  counts : Counts

/-- The deck with `count` copies of each `(power, count)` entry, no power written twice. -/
def Deck.ofEntries? (entries : List (Card × Nat)) : Option Deck := do
  guard (entries.all (·.1 ≤ maxPower))
  guard (entries.map (·.1)).Nodup
  let copies := (List.range (maxPower + 1)).map fun place =>
    ((entries.filter (·.1 = maxPower - place)).map (·.2)).sum
  if small : copies.sum ≤ maxCards then some ⟨⟨copies, small⟩⟩ else none

/-- An entry, written `power=count`. -/
def entry? (text : String) : Option (Card × Nat) :=
  match text.splitOn "=" with
  | [power, count] => do return (← decimal? power, ← decimal? count)
  | _ => none

/-- The deck written as these entries. -/
def Deck.ofTexts? (texts : List String) : Option Deck :=
  texts.mapM entry? >>= Deck.ofEntries?

/-- Comma-separated `power=count` entries. -/
def Deck.parse? (text : String) : Option Deck :=
  Deck.ofTexts? (text.splitOn ",")

/-- The cards in card order. -/
def Deck.cards (deck : Deck) : List Card :=
  deck.counts.deck.map (maxPower - ·)

/-- Spec: chapter 3, "counts total at most 10000"; SAFE-1.
Why: the same fact for a deck of creatures, which `library` must hand to the shuffle. -/
theorem Deck.short (deck : Deck) : deck.cards.length < 2 ^ 64 := by
  simpa [Deck.cards] using deck.counts.short_deck

end Mtg
