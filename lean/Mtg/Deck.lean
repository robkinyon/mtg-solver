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

theorem Deck.short (deck : Deck) : deck.cards.length < 2 ^ 64 := by
  simpa [Deck.cards] using deck.counts.short_deck

/-! ## The order of the entries changes nothing -/

/-- SAMPLE-1, the decks: entries in another order make the same deck, or are refused alike. -/
theorem Deck.ofEntries?_perm {first second : List (Card × Nat)} (perm : first.Perm second) :
    Deck.ofEntries? first = Deck.ofEntries? second := by
  have powers : first.all (·.1 ≤ maxPower) = second.all (·.1 ≤ maxPower) := perm.all_eq
  have distinct : (first.map (·.1)).Nodup ↔ (second.map (·.1)).Nodup := (perm.map _).nodup_iff
  have copies : ∀ power, ((first.filter (·.1 = power)).map (·.2)).sum
      = ((second.filter (·.1 = power)).map (·.2)).sum :=
    fun power => ((perm.filter _).map _).sum_nat
  simp only [Deck.ofEntries?, powers, distinct, copies]

private theorem mapM_perm {α β : Type} (f : α → Option β) {first second : List α}
    (perm : first.Perm second) : Option.Rel List.Perm (first.mapM f) (second.mapM f) := by
  induction perm with
  | nil => exact .some .nil
  | cons x _ ih =>
    simp only [List.mapM_cons]
    cases f x with
    | none => exact .none
    | some y =>
      revert ih
      generalize List.mapM f _ = left
      generalize List.mapM f _ = right
      intro ih
      cases ih with
      | none => exact .none
      | some same => exact .some (same.cons y)
  | swap x y l =>
    simp only [List.mapM_cons]
    cases f x <;> cases f y <;> cases List.mapM f l <;>
      first | exact .none | exact .some (.swap ..)
  | trans _ _ first_ih second_ih =>
    revert first_ih second_ih
    generalize List.mapM f _ = left
    generalize List.mapM f _ = middle
    generalize List.mapM f _ = right
    intro first_ih second_ih
    cases first_ih with
    | none => exact second_ih
    | some same =>
      cases second_ih with
      | some same' => exact .some (same.trans same')

/-- SAMPLE-1, the decks as written: so do the texts of the entries, whichever way round. -/
theorem Deck.ofTexts?_perm {first second : List String} (perm : first.Perm second) :
    Deck.ofTexts? first = Deck.ofTexts? second := by
  have entries := mapM_perm entry? perm
  unfold Deck.ofTexts?
  revert entries
  generalize first.mapM entry? = left
  generalize second.mapM entry? = right
  intro entries
  cases entries with
  | none => rfl
  | some same => exact Deck.ofEntries?_perm same

end Mtg
