include "Decks.dfy"
include "Combinatorics.dfy"

module OpeningHandWeights {
  import opened Decks
  import opened Combinatorics

  // Extend the binomial coefficient to impossible draws by giving them zero weight.
  ghost function ChooseOrZero(n: nat, k: nat): nat
  {
    if k <= n then Binomial(n, k) else 0
  }

  // Count a draw from two groups when exactly first cards are chosen from the first group.
  ghost function VandermondeWeight(n: nat, m: nat, draw: nat, first: nat): nat
  {
    if first <= draw then ChooseOrZero(n, first) * ChooseOrZero(m, draw - first) else 0
  }

  // Sum the two-group draw weights for first-group choices in the half-open range.
  ghost function VandermondeWeightRange(n: nat, m: nat, draw: nat, start: nat, end: nat): nat
    requires start <= end
    decreases end - start
  {
    if start == end then 0 else
      VandermondeWeight(n, m, draw, start) +
        VandermondeWeightRange(n, m, draw, start + 1, end)
  }

  // Expose the contribution of one additional first-group count at the end of the range.
  lemma VandermondeRangeAppend(n: nat, m: nat, draw: nat, start: nat, end: nat)
    requires start <= end
    ensures VandermondeWeightRange(n, m, draw, start, end + 1) ==
      VandermondeWeightRange(n, m, draw, start, end) + VandermondeWeight(n, m, draw, end)
    decreases end - start
  {
    if start < end {
      VandermondeRangeAppend(n, m, draw, start + 1, end);
    }
  }

  // Extend Pascal’s recurrence to the zero convention for out-of-range choices.
  lemma ChooseOrZeroPascal(n: nat, k: nat)
    requires n > 0
    ensures ChooseOrZero(n, k) == ChooseOrZero(n - 1, k) +
      (if k == 0 then 0 else ChooseOrZero(n - 1, k - 1))
  {
    if k == 0 {
      assert ChooseOrZero(n, 0) == 1;
      assert ChooseOrZero(n - 1, 0) == 1;
    } else if k > n {
      assert ChooseOrZero(n, k) == 0;
      assert ChooseOrZero(n - 1, k) == 0;
      assert ChooseOrZero(n - 1, k - 1) == 0;
    } else if k == n {
      assert ChooseOrZero(n, k) == 1;
      assert ChooseOrZero(n - 1, k) == 0;
      assert ChooseOrZero(n - 1, k - 1) == 1;
    } else {
      assert 0 < k < n;
      assert ChooseOrZero(n, k) == Binomial(n, k);
      assert ChooseOrZero(n - 1, k) == Binomial(n - 1, k);
      assert ChooseOrZero(n - 1, k - 1) == Binomial(n - 1, k - 1);
      assert Binomial(n, k) == Binomial(n - 1, k - 1) + Binomial(n - 1, k);
    }
  }

  // Partition a two-group draw on whether it includes one distinguished card from the first group.
  lemma VandermondeWeightPascal(n: nat, m: nat, draw: nat, first: nat)
    requires n > 0
    ensures VandermondeWeight(n, m, draw, first) ==
      VandermondeWeight(n - 1, m, draw, first) +
      (if first == 0 || draw == 0 then 0 else
        VandermondeWeight(n - 1, m, draw - 1, first - 1))
  {
    if first <= draw {
      ChooseOrZeroPascal(n, first);
      if first == 0 || draw == 0 {
        assert first == 0;
        assert ChooseOrZero(n, 0) == ChooseOrZero(n - 1, 0);
      } else {
        assert first > 0 && draw > 0;
        assert draw - first == (draw - 1) - (first - 1);
      }
    } else if draw == 0 {
      assert VandermondeWeight(n, m, draw, first) == 0;
      assert VandermondeWeight(n - 1, m, draw, first) == 0;
    } else {
      assert VandermondeWeight(n - 1, m, draw, first) == 0;
      assert VandermondeWeight(n - 1, m, draw - 1, first - 1) == 0;
    }
  }

  // Sum that partition over the remaining first-group counts, shifting the inclusion range by one.
  lemma VandermondeWeightRangePascal(n: nat, m: nat, draw: nat, start: nat)
    requires n > 0
    requires start <= n + 1
    ensures VandermondeWeightRange(n, m, draw, start, n + 1) ==
      VandermondeWeightRange(n - 1, m, draw, start, n + 1) +
      (if draw == 0 then 0 else
        VandermondeWeightRange(n - 1, m, draw - 1,
          if start == 0 then 0 else start - 1, n + 1))
    decreases n + 1 - start
  {
    if start <= n {
      VandermondeWeightPascal(n, m, draw, start);
      VandermondeWeightRangePascal(n, m, draw, start + 1);
    }
  }

  // Prove that summing all two-group allocations counts every draw from the combined population.
  lemma VandermondeWeightTotal(n: nat, m: nat, draw: nat)
    ensures VandermondeWeightRange(n, m, draw, 0, n + 1) ==
      ChooseOrZero(n + m, draw)
    decreases n
  {
    if n == 0 {
      assert VandermondeWeightRange(0, m, draw, 0, 1) ==
        VandermondeWeight(0, m, draw, 0);
      assert VandermondeWeight(0, m, draw, 0) == ChooseOrZero(m, draw);
    } else {
      VandermondeWeightRangePascal(n, m, draw, 0);
      VandermondeWeightTotal(n - 1, m, draw);
      assert VandermondeWeight(n - 1, m, draw, n) == 0;
      VandermondeRangeAppend(n - 1, m, draw, 0, n);
      assert VandermondeWeightRange(n - 1, m, draw, 0, n + 1) ==
        VandermondeWeightRange(n - 1, m, draw, 0, n);
      if draw > 0 {
        VandermondeWeightTotal(n - 1, m, draw - 1);
        assert VandermondeWeight(n - 1, m, draw - 1, n) == 0;
        VandermondeRangeAppend(n - 1, m, draw - 1, 0, n);
        assert VandermondeWeightRange(n - 1, m, draw - 1, 0, n + 1) ==
          VandermondeWeightRange(n - 1, m, draw - 1, 0, n);
      }
      ChooseOrZeroPascal(n + m, draw);
    }
  }

  // Weight the openings where the current type count is in the half-open range and later types fill the rest.
  ghost function VectorWeightRange(counts: seq<nat>, index: nat, draw: nat,
      start: nat, end: nat): nat
    requires index < |counts|
    requires start <= end <= counts[index] + 1
    decreases |counts| - index, 1, end - start
  {
    if start == end then 0 else
      Binomial(counts[index], start) *
        (if start <= draw then VectorWeight(counts, index + 1, draw - start) else 0) +
        VectorWeightRange(counts, index, draw, start + 1, end)
  }

  // Count the ways to fill the remaining opening slots using the suffix of card types.
  ghost function VectorWeight(counts: seq<nat>, index: nat, draw: nat): nat
    requires index <= |counts|
    decreases |counts| - index, 2, 0
  {
    if index == |counts| then (if draw == 0 then 1 else 0)
    else VectorWeightRange(counts, index, draw, 0, counts[index] + 1)
  }

  // Prove the current-type range weight is additive over a split into adjacent ranges.
  lemma VectorWeightRangeSplit(counts: seq<nat>, index: nat, draw: nat,
      start: nat, middle: nat, end: nat)
    requires index < |counts|
    requires start <= middle <= end <= counts[index] + 1
    ensures VectorWeightRange(counts, index, draw, start, end) ==
      VectorWeightRange(counts, index, draw, start, middle) +
      VectorWeightRange(counts, index, draw, middle, end)
    decreases end - start
  {
    if start < middle {
      VectorWeightRangeSplit(counts, index, draw, start + 1, middle, end);
    }
  }

  // Expose the first choice in a nonempty range and the remaining range weight.
  lemma VectorWeightRangeFirstSplit(counts: seq<nat>, index: nat,
      draw: nat, start: nat, end: nat)
    requires index < |counts|
    requires start < end <= counts[index] + 1
    ensures VectorWeightRange(counts, index, draw, start, end) ==
      Binomial(counts[index], start) *
        (if start <= draw then VectorWeight(counts, index + 1, draw - start) else 0) +
      VectorWeightRange(counts, index, draw, start + 1, end)
  {}

  // Show that choices above the number of open slots have zero weight.
  lemma VectorWeightRangeSuffixZero(counts: seq<nat>, index: nat, draw: nat,
      start: nat, end: nat)
    requires index < |counts|
    requires draw < start <= end <= counts[index] + 1
    ensures VectorWeightRange(counts, index, draw, start, end) == 0
    decreases end - start
  {
    if start < end {
      VectorWeightRangeSuffixZero(counts, index, draw, start + 1, end);
    }
  }

  // Show that pruning counts above the number of open slots preserves the total weight.
  lemma VectorWeightRangeCompletePrefix(counts: seq<nat>, index: nat,
      draw: nat, end: nat)
    requires index < |counts|
    requires draw < end <= counts[index] + 1
    ensures VectorWeightRange(counts, index, draw, end, counts[index] + 1) == 0
    ensures VectorWeight(counts, index, draw) ==
      VectorWeightRange(counts, index, draw, 0, end)
  {
    VectorWeightRangeSuffixZero(counts, index, draw, end, counts[index] + 1);
    VectorWeightRangeSplit(counts, index, draw, 0, end, counts[index] + 1);
  }

  // Collapse later card types into one group so the range weight can use the two-group identity.
  lemma VectorWeightRangeMatchesVandermonde(counts: seq<nat>, index: nat,
      draw: nat, start: nat, end: nat)
    requires index < |counts|
    requires start <= end <= counts[index] + 1
    ensures VectorWeightRange(counts, index, draw, start, end) ==
      VandermondeWeightRange(counts[index], Decks.SumCounts(counts, index + 1), draw, start, end)
    decreases |counts| - index, 1, end - start
  {
    if start < end {
      if start <= draw {
        VectorWeightIsChoose(counts, index + 1, draw - start);
      }
      VectorWeightRangeMatchesVandermonde(counts, index, draw, start + 1, end);
    }
  }

  // Show that grouping openings by card types still counts every physical subset once.
  lemma VectorWeightIsChoose(counts: seq<nat>, index: nat, draw: nat)
    requires index <= |counts|
    ensures VectorWeight(counts, index, draw) ==
      ChooseOrZero(Decks.SumCounts(counts, index), draw)
    decreases |counts| - index, 2, 0
  {
    if index == |counts| {
      assert Decks.SumCounts(counts, index) == 0;
      if draw == 0 {
        assert ChooseOrZero(0, 0) == 1;
      } else {
        assert ChooseOrZero(0, draw) == 0;
      }
    } else {
      VectorWeightRangeMatchesVandermonde(counts, index, draw, 0, counts[index] + 1);
      assert Decks.SumCounts(counts, index) ==
        counts[index] + Decks.SumCounts(counts, index + 1);
      VandermondeWeightTotal(counts[index], Decks.SumCounts(counts, index + 1), draw);
    }
  }

  // The processed prefix fits the deck and the unfilled suffix starts at zero.
  ghost predicate PartialHand(deck: Deck, drawCount: nat, index: nat, cardsLeft: nat,
                              handCounts: seq<nat>)
  {
    |handCounts| == |deck.counts| &&
    index <= |deck.counts| &&
    (forall i | 0 <= i < index :: handCounts[i] <= deck.counts[i]) &&
    (forall i | index <= i < |deck.counts| :: handCounts[i] == 0) &&
    Decks.SumCounts(handCounts, 0) + cardsLeft == drawCount
  }

}
