include "Utilities.dfy"

module Decks {
  import Utilities

  // Cards are stable numeric indexes into the shared card catalog. Deck and
  // hand vectors use that same order, and can therefore grow with the catalog.
  type CardIndex = nat

  datatype Deck = Deck(counts: seq<nat>)
  datatype Hand = Hand(counts: seq<nat>)

  // Sum the suffix beginning at index.
  opaque function SumCounts(counts: seq<nat>, index: nat): (sum: nat)
    requires index <= |counts|
    ensures index == |counts| ==> sum == 0
    ensures index < |counts| ==> sum == counts[index] + SumCounts(counts, index + 1)
    decreases |counts| - index
  {
    if index == |counts| then 0 else counts[index] + SumCounts(counts, index + 1)
  }

  // Sum the first length coordinates for enumeration prefix accounting.
  opaque function SumPrefix(counts: seq<nat>, length: nat): (sum: nat)
    requires length <= |counts|
    ensures length == 0 ==> sum == 0
    ensures length > 0 ==> sum == SumPrefix(counts, length - 1) + counts[length - 1]
    decreases length
  {
    if length == 0 then 0 else SumPrefix(counts, length - 1) + counts[length - 1]
  }

  // Equal suffixes have equal sums even if the preceding entries differ.
  lemma EqualSuffixSum(left: seq<nat>, right: seq<nat>, index: nat)
    requires index <= |left| && index <= |right|
    requires left[index..] == right[index..]
    ensures SumCounts(left, index) == SumCounts(right, index)
    decreases |left| - index
  {
    if index < |left| {
      assert left[index] == right[index];
      assert left[index + 1..] == right[index + 1..];
      EqualSuffixSum(left, right, index + 1);
    } else {
      assert index == |right|;
    }
  }

  // Equal prefixes have equal sums even if the following entries differ.
  lemma EqualPrefixSum(left: seq<nat>, right: seq<nat>, length: nat)
    requires length <= |left| && length <= |right|
    requires left[..length] == right[..length]
    ensures SumPrefix(left, length) == SumPrefix(right, length)
    decreases length
  {
    if length > 0 {
      assert left[length - 1] == right[length - 1];
      assert left[..length - 1] == right[..length - 1];
      EqualPrefixSum(left, right, length - 1);
    }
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
      EqualSuffixSum(counts[target := value], counts, start + 1);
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
