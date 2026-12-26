import Mtg.Cards

/-! Decks as the command line writes them: the numbers of copies `mtg shuffle` takes, and for a
game the copies of the cards of the card file. Reviewed by a person. -/

namespace Mtg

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

/-- A deck of a game. -/
structure Deck where
  /-- Its cards, listed in card order. -/
  cards : List Card
  /-- SAFE-1: short enough to shuffle. -/
  short : cards.length < 2 ^ 64

/-- The deck with `count` copies of each `(name, count)` entry: no name written twice, each the
name of a card of `catalog`, which is in card order. -/
def Deck.ofEntries? (catalog : List Card) (entries : List (String × Nat)) : Option Deck := do
  guard (entries.all fun entry => entry.1 ∈ catalog.map (·.name))
  guard (entries.map (·.1)).Nodup
  let copies (card : Card) := ((entries.filter (·.1 = card.name)).map (·.2)).sum
  if small : (catalog.map copies).sum ≤ maxCards then
    some ⟨catalog.flatMap fun card => List.replicate (copies card) card, by
      simp only [List.length_flatMap, List.length_replicate]
      exact Nat.lt_of_le_of_lt small (by decide)⟩
  else none

/-- An entry, written `name=count`. -/
def entry? (text : String) : Option (String × Nat) :=
  match text.splitOn "=" with
  | [name, count] => do return (name, ← decimal? count)
  | _ => none

/-- The deck written as these entries. -/
def Deck.ofTexts? (catalog : List Card) (texts : List String) : Option Deck :=
  texts.mapM entry? >>= Deck.ofEntries? catalog

/-- Comma-separated `name=count` entries. -/
def Deck.parse? (catalog : List Card) (text : String) : Option Deck :=
  Deck.ofTexts? catalog (text.splitOn ",")

end Mtg
