import LSpec
import SeededShuffle

/-! The specification says which words and orderings a seed gives; the proofs say nothing of
that. These tests compare the package with the text of the specification, written out in the
slowest and plainest way. -/

open LSpec LSpec.Prop SeededShuffle

/-- The first `count` words of a stream. -/
def words : Nat → Generator → List UInt64
  | 0, _ => []
  | count + 1, g => g.next.1 :: words count g.next.2

/-- `below` as written: take words until one is at least `2 ^ 64 % bound`. -/
def belowByText (bound : Nat) : Nat → Generator → Option (Nat × Generator)
  | 0, _ => none
  | tries + 1, g =>
    let (word, rest) := g.next
    if 2 ^ 64 % bound ≤ word.toNat then some (word.toNat % bound, rest)
    else belowByText bound tries rest

/-- The shuffle as written: swap `i` and `i + below (n - i)` for each `i` in turn. -/
def shuffleByText (cards : List Nat) (seed stream : UInt64) : Option (List Nat) := do
  let n := cards.length
  let mut deck := cards.toArray
  let mut g := Generator.start seed stream
  for i in [:n] do
    let (offset, rest) ← belowByText (n - i) 100 g
    deck := deck.swapIfInBounds i (i + offset)
    g := rest
  return deck.toList

/-- Any word, the large ones included. -/
def word : Gen UInt64 := Gen.nextUInt64

/-- Bounds near `2 ^ 63`, under which about half of all words are turned down. -/
def highlyRejecting : Gen Nat := Gen.chooseNat (2 ^ 63 + 1) (2 ^ 63 + 1000)

def agrees (bound : Nat) (seed : UInt64) : Bool :=
  let g := Generator.start seed 0
  if h : 0 < bound ∧ bound < 2 ^ 64 then
    let (number, rest) := g.below bound h.1 h.2
    (belowByText bound 100 g).map (fun (n, r) => (n, r.state)) == some (number.val, rest.state)
  else false

def main (args : List String) : IO UInt32 :=
  lspecMain (do
    describe "next" do
      itBool "is SplitMix64" (words 3 ⟨0⟩ == [0xe220a8397b1dcdaf, 0x6e789e6aa1b965f4,
        0x06c45d188009454f])
    describe "below" do
      prop "takes the first accepted word" (forAll word fun seed =>
        forAll highlyRejecting fun bound => agrees bound seed)
      prop "does so under small bounds too" (forAll word fun seed =>
        forAll (Gen.chooseNat 1 100) fun bound => agrees bound seed)
    describe "shuffle" do
      prop "swaps as the specification says" (forAll word fun seed => forAll word fun stream =>
        forAll (Gen.listOf (Gen.chooseNat 0 9)) fun cards =>
          if h : cards.length < 2 ^ 64 then
            shuffleByText cards seed stream == some (shuffle cards seed stream h)
          else false)) args
