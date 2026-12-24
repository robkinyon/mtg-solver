module Decks {
  import Utilities = TargetUtilities

  // Cards are stable numeric indexes into the shared card catalog. Deck and
  // hand vectors use that same order, and can therefore grow with the catalog.
  type CardIndex = nat

  datatype Deck = Deck(counts: seq<nat>)
  datatype Hand = Hand(counts: seq<nat>)

  // Read the in-range count for a card in a catalog-ordered vector.
  function Count(counts: seq<nat>, card: CardIndex): nat
    requires card < |counts|
  {
    counts[card]
  }

  // Sum the suffix beginning at index.
  opaque function SumCounts(counts: seq<nat>, index: nat): (sum: nat)
    requires index <= |counts|
    ensures index == |counts| ==> sum == 0
    ensures index < |counts| ==> sum == counts[index] + SumCounts(counts, index + 1)
    decreases |counts| - index
  {
    reveal SumCounts();
    Utilities.SumCounts(counts, index)
  }

  // Sum the first length coordinates for enumeration prefix accounting.
  opaque function SumPrefix(counts: seq<nat>, length: nat): (sum: nat)
    requires length <= |counts|
    ensures length == 0 ==> sum == 0
    ensures length > 0 ==> sum == SumPrefix(counts, length - 1) + counts[length - 1]
    decreases length
  {
    reveal SumPrefix();
    Utilities.SumPrefix(counts, length)
  }

  // Split the total into a chosen prefix and the remaining suffix.
  lemma SumCountsDecompose(counts: seq<nat>, length: nat)
    requires length <= |counts|
    ensures SumCounts(counts, 0) == SumPrefix(counts, length) + SumCounts(counts, length)
    decreases length
  {
    if length > 0 {
      SumCountsDecompose(counts, length - 1);
      assert SumCounts(counts, length - 1) == counts[length - 1] + SumCounts(counts, length);
    }
  }

  // Relate the old and new suffix sums after replacing one coordinate within the suffix.
  lemma SumCountsUpdate(counts: seq<nat>, start: nat, target: nat, value: nat)
    requires start <= target < |counts|
    ensures SumCounts(counts[target := value], start) + counts[target] ==
      SumCounts(counts, start) + value
    decreases |counts| - start
  {
    if start < target {
      assert counts[start] == counts[target := value][start];
      assert SumCounts(counts, start) == counts[start] + SumCounts(counts, start + 1);
      assert SumCounts(counts[target := value], start) ==
        counts[target := value][start] + SumCounts(counts[target := value], start + 1);
      SumCountsUpdate(counts, start + 1, target, value);
    } else {
      assert start == target;
      assert SumCounts(counts, start) == counts[start] + SumCounts(counts, start + 1);
      assert SumCounts(counts[target := value], start) ==
        value + SumCounts(counts[target := value], start + 1);
      assert counts[target := value][start + 1..] == counts[start + 1..];
      assert SumCounts(counts[target := value], start + 1) == SumCounts(counts, start + 1) by {
        Utilities.EqualSuffixSum(counts[target := value], counts, start + 1);
        reveal SumCounts();
      }
    }
  }

  // Establish a zero suffix sum from the per-coordinate zero hypothesis.
  lemma AllZeroSum(counts: seq<nat>, index: nat)
    requires index <= |counts|
    requires forall i | index <= i < |counts| :: counts[i] == 0
    ensures SumCounts(counts, index) == 0
    decreases |counts| - index
  {
    if index < |counts| {
      AllZeroSum(counts, index + 1);
    }
  }

  // Each coordinate in a zero-sum suffix is zero because the counts are nonnegative.
  lemma ZeroSumEntries(counts: seq<nat>, index: nat)
    requires index <= |counts|
    requires SumCounts(counts, index) == 0
    ensures forall i | index <= i < |counts| :: counts[i] == 0
    decreases |counts| - index
  {
    if index < |counts| {
      ZeroSumEntries(counts, index + 1);
    }
  }

  // Count physical cards across all entries of the deck vector.
  function DeckSize(deck: Deck): nat { SumCounts(deck.counts, 0) }

  // Build an all-zero vector with one slot per catalog position.
  function ZeroCounts(length: nat): (counts: seq<nat>)
    ensures |counts| == length
    ensures forall i | 0 <= i < length :: counts[i] == 0
    ensures SumCounts(counts,0) == 0
  {
    var counts := seq(length, _ => 0);
    AllZeroSum(counts,0);
    counts
  }

  // Clamp the requested opening draw to the available physical deck size.
  function OpeningDraw(deck: Deck, requested: nat): nat
  {
    Utilities.Min(requested, DeckSize(deck)) as nat
  }

  // Consume a known available card, preserving every other coordinate.
  function RemoveAvailableCard(deck: Deck, card: CardIndex): (remaining: Deck)
    requires card < |deck.counts| && deck.counts[card] > 0
    ensures |remaining.counts| == |deck.counts| && DeckSize(remaining)+1 == DeckSize(deck)
    ensures remaining.counts == deck.counts[card := deck.counts[card]-1]
  {
    SumCountsUpdate(deck.counts,0,card,deck.counts[card]-1);
    Deck(deck.counts[card := deck.counts[card]-1])
  }

  // Remove one copy of the requested card when present; report a miss and leave the deck unchanged
  // otherwise.
  method DrawCard(deck: Deck, card: CardIndex)
      returns (remaining: Deck, drew: bool)
    requires card < |deck.counts|
    ensures |remaining.counts| == |deck.counts|
    ensures !drew ==> remaining == deck
    ensures drew <==> Count(deck.counts, card) > 0
    ensures drew ==> remaining.counts == deck.counts[card := deck.counts[card]-1]
    ensures drew ==> Count(remaining.counts, card) + 1 == Count(deck.counts, card)
    ensures drew ==> DeckSize(remaining) + 1 == DeckSize(deck)
    ensures drew ==> forall i | 0 <= i < |deck.counts| && i != card ::
      remaining.counts[i] == deck.counts[i]
  {
    if deck.counts[card] == 0 {
      remaining := deck;
      drew := false;
    } else {
      remaining := RemoveAvailableCard(deck, card);
      drew := true;
    }
  }

  // Subtract an admissible opening hand coordinate by coordinate and retain catalog order.
  function RemoveOpeningHand(deck: Deck, hand: Hand): (remaining: Deck)
    requires |hand.counts| == |deck.counts|
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    ensures |remaining.counts| == |deck.counts|
    ensures forall i | 0 <= i < |deck.counts| ::
      remaining.counts[i] + hand.counts[i] == deck.counts[i]
  {
    Deck(seq(|deck.counts|, i requires 0 <= i < |deck.counts| =>
      deck.counts[i] - hand.counts[i]))
  }

  // Lift pointwise conservation across the hand and remaining deck to conservation of their sizes.
  lemma SumCountsPointwiseAdd(left: seq<nat>, right: seq<nat>, total: seq<nat>, index: nat)
    requires |left| == |right| == |total|
    requires index <= |left|
    requires forall i | 0 <= i < |left| :: left[i] + right[i] == total[i]
    ensures SumCounts(left, index) + SumCounts(right, index) == SumCounts(total, index)
    decreases |left| - index
  {
    if index < |left| {
      SumCountsPointwiseAdd(left, right, total, index + 1);
    }
  }

}
