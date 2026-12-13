include "OutcomeDistribution.dfy"
include "Probability.dfy"
include "CardCatalog.dfy"

module AggregationKernel {
  import opened DeckKernel
  import opened CombinatoricsKernel
  import opened GoldfishTurnKernel
  import opened OpeningTurnKernel
  import opened GameSimulationKernel
  import opened OutcomeDistributionKernel
  import opened ProbabilityKernel

  datatype AggregatedDistribution = AggregatedDistribution(
    turnCounts: seq<nat>,
    exhausted: nat,
    processed: nat
  )

  datatype DrawMemoEntry = DrawMemoEntry(
    state: State,
    remaining: seq<nat>,
    result: AggregatedDistribution
  )

  predicate DrawMemoValid(cache: seq<DrawMemoEntry>, turnCount: nat)
  {
    forall i | 0 <= i < |cache| ::
      |cache[i].result.turnCounts| == turnCount &&
      IsNormalized(cache[i].result) &&
      cache[i].result.processed == Factorial(DeckKernel.SumCounts(cache[i].remaining, 0))
  }

  // Each bucket's probability is its numerator divided by denominator.
  // The final bucket is the exhausted outcome.
  datatype AggregatedProbabilities = AggregatedProbabilities(
    turnNumerators: seq<nat>,
    exhaustedNumerator: nat,
    denominator: PositiveNat
  )

  method EmptyAggregatedDistribution(maxTurn: nat)
      returns (distribution: AggregatedDistribution)
    ensures |distribution.turnCounts| == maxTurn + 1
    ensures distribution.exhausted == 0
    ensures distribution.processed == 0
    ensures IsNormalized(distribution)
  {
    var base := EmptyDistribution(maxTurn);
    distribution := AggregatedDistribution(base.turnCounts, 0, 0);
    ZeroPrefix(distribution.turnCounts, |distribution.turnCounts|);
  }

  method AddAggregatedOutcome(
      distribution: AggregatedDistribution,
      outcome: Outcome
    ) returns (updated: AggregatedDistribution)
    requires outcome.Win? ==> outcome.turn < |distribution.turnCounts|
    requires IsNormalized(distribution)
    ensures |updated.turnCounts| == |distribution.turnCounts|
    ensures updated.processed == distribution.processed + 1
    ensures outcome.Exhausted? ==> updated.exhausted == distribution.exhausted + 1
    ensures outcome.Exhausted? ==> updated.turnCounts == distribution.turnCounts
    ensures IsNormalized(updated)
    ensures outcome.Win? ==>
      (updated.turnCounts[outcome.turn] == distribution.turnCounts[outcome.turn] + 1)
  {
    var counts := distribution.turnCounts;
    var exhausted := distribution.exhausted;

    match outcome {
      case Win(turn) =>
        counts := counts[turn := counts[turn] + 1];
        PrefixAfterIncrement(distribution.turnCounts, turn, |distribution.turnCounts|);
      case Exhausted =>
        exhausted := exhausted + 1;
    }

    updated := AggregatedDistribution(counts, exhausted, distribution.processed + 1);
  }

  method AddWeightedAggregatedOutcome(
      distribution: AggregatedDistribution,
      outcome: Outcome,
      weight: nat
    ) returns (updated: AggregatedDistribution)
    requires weight > 0
    requires outcome.Win? ==> outcome.turn < |distribution.turnCounts|
    requires IsNormalized(distribution)
    ensures |updated.turnCounts| == |distribution.turnCounts|
    ensures updated.processed == distribution.processed + weight
    ensures outcome.Exhausted? ==> updated.exhausted == distribution.exhausted + weight
    ensures outcome.Exhausted? ==> updated.turnCounts == distribution.turnCounts
    ensures outcome.Win? ==> updated.exhausted == distribution.exhausted
    ensures outcome.Win? ==>
      (updated.turnCounts[outcome.turn] == distribution.turnCounts[outcome.turn] + weight)
    ensures IsNormalized(updated)
  {
    var counts := distribution.turnCounts;
    var exhausted := distribution.exhausted;

    match outcome {
      case Win(turn) =>
        counts := counts[turn := counts[turn] + weight];
        PrefixAfterAdd(distribution.turnCounts, turn, weight, |distribution.turnCounts|);
      case Exhausted =>
        exhausted := exhausted + weight;
    }

    updated := AggregatedDistribution(counts, exhausted, distribution.processed + weight);
  }

  method FindDrawMemo(
      cache: seq<DrawMemoEntry>, state: State, remaining: seq<nat>,
      empty: AggregatedDistribution)
      returns (found: bool, result: AggregatedDistribution)
    requires DrawMemoValid(cache, |empty.turnCounts|)
    requires IsNormalized(empty) && empty.processed == 0
    ensures found <==> (
      exists i ::
        0 <= i < |cache| && cache[i].state == state &&
        cache[i].remaining == remaining)
    ensures found ==> (
      exists i ::
        0 <= i < |cache| && cache[i].state == state &&
        cache[i].remaining == remaining && result == cache[i].result)
    ensures !found ==> result == empty
  {
    found := false;
    result := empty;
    var i: nat := 0;
    while i < |cache| && !found
      invariant i <= |cache|
      invariant found ==> (
        exists j ::
          0 <= j < i && cache[j].state == state &&
          cache[j].remaining == remaining && result == cache[j].result)
      invariant !found ==> result == empty && forall j | 0 <= j < i ::
        cache[j].state != state || cache[j].remaining != remaining
    {
      if cache[i].state == state && cache[i].remaining == remaining {
        found := true;
        result := cache[i].result;
      }
      i := i + 1;
    }
    if !found {
      assert forall j | 0 <= j < |cache| ::
        cache[j].state != state || cache[j].remaining != remaining;
    }
  }

  method AddScaledAggregatedDistribution(
      distribution: AggregatedDistribution,
      suffix: AggregatedDistribution,
      multiplier: nat)
      returns (updated: AggregatedDistribution)
    requires multiplier > 0
    requires IsNormalized(distribution) && IsNormalized(suffix)
    requires |distribution.turnCounts| == |suffix.turnCounts|
    ensures IsNormalized(updated)
    ensures |updated.turnCounts| == |distribution.turnCounts|
    ensures updated.processed == distribution.processed + multiplier * suffix.processed
  {
    updated := distribution;
    var turn: nat := 0;
    while turn < |suffix.turnCounts|
      decreases |suffix.turnCounts| - turn
      invariant turn <= |suffix.turnCounts|
      invariant IsNormalized(updated)
      invariant |updated.turnCounts| == |distribution.turnCounts|
      invariant updated.processed == distribution.processed +
        multiplier * TurnCountPrefix(suffix.turnCounts, turn)
    {
      if suffix.turnCounts[turn] > 0 {
        var amount := multiplier * suffix.turnCounts[turn];
        var next := AddWeightedAggregatedOutcome(updated, Win(turn), amount);
        updated := next;
      }
      assert TurnCountPrefix(suffix.turnCounts, turn + 1) ==
        TurnCountPrefix(suffix.turnCounts, turn) + suffix.turnCounts[turn];
      assert updated.processed == distribution.processed +
        multiplier * TurnCountPrefix(suffix.turnCounts, turn + 1);
      turn := turn + 1;
    }
    if suffix.exhausted > 0 {
      var amount := multiplier * suffix.exhausted;
      updated := AddWeightedAggregatedOutcome(updated, Exhausted, amount);
    }
    assert suffix.processed == suffix.exhausted +
      TurnCountPrefix(suffix.turnCounts, |suffix.turnCounts|);
  }

  method AnalyzeMemoizedDrawSuffix(
      state: State,
      remaining: seq<nat>,
      cards: seq<CardBehavior>,
      life: nat,
      empty: AggregatedDistribution,
      cache: seq<DrawMemoEntry>)
      returns (result: AggregatedDistribution, updatedCache: seq<DrawMemoEntry>)
    requires |state.hand| == |cards| && |state.permanents| == |cards|
    requires |remaining| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires state.turn + DeckKernel.SumCounts(remaining, 0) < |empty.turnCounts|
    requires IsNormalized(empty) && empty.processed == 0
    requires DrawMemoValid(cache, |empty.turnCounts|)
    ensures IsNormalized(result)
    ensures |result.turnCounts| == |empty.turnCounts|
    ensures result.processed == Factorial(DeckKernel.SumCounts(remaining, 0))
    ensures DrawMemoValid(updatedCache, |empty.turnCounts|)
    decreases DeckKernel.SumCounts(remaining, 0)
  {
    var found, cached := FindDrawMemo(cache, state, remaining, empty);
    if found {
      result := cached;
      updatedCache := cache;
    } else {
      var deckSize := DeckKernel.SumCounts(remaining, 0);
      if state.life == 0 {
        FactorialPositive(deckSize);
        result := AddWeightedAggregatedOutcome(empty, Win(state.turn), Factorial(deckSize));
        updatedCache := cache;
      } else if deckSize == 0 {
        result := AddWeightedAggregatedOutcome(empty, Exhausted, 1);
        updatedCache := cache;
      } else {
        result := empty;
        updatedCache := cache;
        var cardIndex: nat := 0;
        while cardIndex < |remaining|
          decreases |remaining| - cardIndex
          invariant cardIndex <= |remaining|
          invariant IsNormalized(result)
          invariant |result.turnCounts| == |empty.turnCounts|
          invariant DrawMemoValid(updatedCache, |empty.turnCounts|)
          invariant result.processed == Factorial(deckSize - 1) *
            DeckKernel.SumPrefix(remaining, cardIndex)
        {
          if remaining[cardIndex] > 0 {
            var afterDeck, drew := DrawCard(Deck(remaining), cardIndex);
            assert drew;
            assert DeckSize(afterDeck) + 1 == deckSize;
            var afterDraw := cards[cardIndex].addToHand(state);
            var afterTurn := RunTurn(afterDraw, cards);
            var child, cacheAfterChild := AnalyzeMemoizedDrawSuffix(
              afterTurn, afterDeck.counts, cards, life, empty, updatedCache);
            updatedCache := cacheAfterChild;
            var merged := AddScaledAggregatedDistribution(
              result, child, remaining[cardIndex]);
            result := merged;
          }
          CountPrefixAppend(remaining, cardIndex);
          assert DeckKernel.SumPrefix(remaining, cardIndex + 1) ==
            DeckKernel.SumPrefix(remaining, cardIndex) + remaining[cardIndex];
          assert result.processed == Factorial(deckSize - 1) *
            DeckKernel.SumPrefix(remaining, cardIndex + 1);
          cardIndex := cardIndex + 1;
        }
        CountPrefixAllIsDeckSize(remaining);
        assert CountPrefix(remaining, |remaining|) == deckSize;
        assert deckSize * Factorial(deckSize - 1) == Factorial(deckSize);
        result := AggregatedDistribution(
          result.turnCounts, result.exhausted, Factorial(deckSize));
      }
      assert IsNormalized(result);
      assert result.processed == Factorial(deckSize);
      updatedCache := updatedCache + [DrawMemoEntry(state, remaining, result)];
    }
  }

  function TurnCountPrefix(counts: seq<nat>, length: nat): nat
    requires length <= |counts|
    decreases length
  {
    if length == 0 then 0 else
      TurnCountPrefix(counts, length - 1) + counts[length - 1]
  }

  predicate IsNormalized(distribution: AggregatedDistribution)
  {
    distribution.exhausted +
      TurnCountPrefix(distribution.turnCounts, |distribution.turnCounts|) ==
        distribution.processed
  }

  lemma ZeroPrefix(counts: seq<nat>, length: nat)
    requires length <= |counts|
    requires forall i | 0 <= i < |counts| :: counts[i] == 0
    ensures TurnCountPrefix(counts, length) == 0
    decreases length
  {
    if length > 0 {
      ZeroPrefix(counts, length - 1);
    }
  }

  lemma FactorialPositive(value: nat)
    ensures Factorial(value) > 0
    decreases value
  {
    if value > 0 {
      FactorialPositive(value - 1);
    }
  }

  lemma PrefixAfterIncrement(counts: seq<nat>, turn: nat, length: nat)
    requires turn < |counts|
    requires length <= |counts|
    ensures TurnCountPrefix(counts[turn := counts[turn] + 1], length) ==
      TurnCountPrefix(counts, length) + (if turn < length then 1 else 0)
    decreases length
  {
    if length > 0 {
      PrefixAfterIncrement(counts, turn, length - 1);
      if turn == length - 1 {
        assert counts[turn := counts[turn] + 1][length - 1] == counts[length - 1] + 1;
      } else if turn < length - 1 {
        assert counts[turn := counts[turn] + 1][length - 1] == counts[length - 1];
      } else {
        assert length <= turn;
        assert counts[turn := counts[turn] + 1][length - 1] == counts[length - 1];
      }
    }
  }

  lemma PrefixAfterAdd(counts: seq<nat>, turn: nat, amount: nat, length: nat)
    requires turn < |counts|
    requires length <= |counts|
    ensures TurnCountPrefix(counts[turn := counts[turn] + amount], length) ==
      TurnCountPrefix(counts, length) + (if turn < length then amount else 0)
    decreases length
  {
    if length > 0 {
      PrefixAfterAdd(counts, turn, amount, length - 1);
      if turn == length - 1 {
        assert counts[turn := counts[turn] + amount][length - 1] == counts[length - 1] + amount;
      } else if turn < length - 1 {
        assert counts[turn := counts[turn] + amount][length - 1] == counts[length - 1];
      } else {
        assert length <= turn;
        assert counts[turn := counts[turn] + amount][length - 1] == counts[length - 1];
      }
    }
  }

  function ChooseOrZero(n: nat, k: nat): nat
  {
    if k <= n then Binomial(n, k) else 0
  }

  function VandermondeWeight(n: nat, m: nat, draw: nat, first: nat): nat
  {
    if first <= draw then ChooseOrZero(n, first) * ChooseOrZero(m, draw - first) else 0
  }

  function VandermondeWeightRange(n: nat, m: nat, draw: nat, start: nat, end: nat): nat
    requires start <= end
    decreases end - start
  {
    if start == end then 0 else
      VandermondeWeight(n, m, draw, start) +
        VandermondeWeightRange(n, m, draw, start + 1, end)
  }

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

  lemma VandermondeRangeSplit(n: nat, m: nat, draw: nat, start: nat, middle: nat, end: nat)
    requires start <= middle <= end
    ensures VandermondeWeightRange(n, m, draw, start, end) ==
      VandermondeWeightRange(n, m, draw, start, middle) +
      VandermondeWeightRange(n, m, draw, middle, end)
    decreases end - start
  {
    if start < middle {
      VandermondeRangeSplit(n, m, draw, start + 1, middle, end);
    }
  }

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

  function VectorWeightRange(counts: seq<nat>, index: nat, draw: nat,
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

  function VectorWeight(counts: seq<nat>, index: nat, draw: nat): nat
    requires index <= |counts|
    decreases |counts| - index, 2, 0
  {
    if index == |counts| then (if draw == 0 then 1 else 0)
    else VectorWeightRange(counts, index, draw, 0, counts[index] + 1)
  }

  lemma VectorWeightRangeAppend(counts: seq<nat>, index: nat, draw: nat,
      start: nat, end: nat)
    requires index < |counts|
    requires start <= end < counts[index] + 1
    ensures VectorWeightRange(counts, index, draw, start, end + 1) ==
      VectorWeightRange(counts, index, draw, start, end) +
      Binomial(counts[index], end) *
        (if end <= draw then VectorWeight(counts, index + 1, draw - end) else 0)
    decreases end - start
  {
    if start < end {
      VectorWeightRangeAppend(counts, index, draw, start + 1, end);
    }
  }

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

  lemma VectorWeightRangeFirstSplit(counts: seq<nat>, index: nat,
      draw: nat, start: nat, end: nat)
    requires index < |counts|
    requires start < end <= counts[index] + 1
    ensures VectorWeightRange(counts, index, draw, start, end) ==
      Binomial(counts[index], start) *
        (if start <= draw then VectorWeight(counts, index + 1, draw - start) else 0) +
      VectorWeightRange(counts, index, draw, start + 1, end)
  {}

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

  lemma VectorWeightRangePrefixAppend(counts: seq<nat>, index: nat,
      draw: nat, start: nat, end: nat)
    requires index < |counts|
    requires start <= end < counts[index] + 1
    ensures VectorWeightRange(counts, index, draw, start, end + 1) ==
      VectorWeightRange(counts, index, draw, start, end) +
        Binomial(counts[index], end) *
          (if end <= draw then VectorWeight(counts, index + 1, draw - end) else 0)
  {
    VectorWeightRangeAppend(counts, index, draw, start, end);
  }

  lemma VectorWeightRangeMatchesVandermonde(counts: seq<nat>, index: nat,
      draw: nat, start: nat, end: nat)
    requires index < |counts|
    requires start <= end <= counts[index] + 1
    ensures VectorWeightRange(counts, index, draw, start, end) ==
      VandermondeWeightRange(counts[index], DeckKernel.SumCounts(counts, index + 1), draw, start, end)
    decreases |counts| - index, 1, end - start
  {
    if start < end {
      if start <= draw {
        VectorWeightIsChoose(counts, index + 1, draw - start);
      }
      VectorWeightRangeMatchesVandermonde(counts, index, draw, start + 1, end);
    }
  }

  lemma VectorWeightIsChoose(counts: seq<nat>, index: nat, draw: nat)
    requires index <= |counts|
    ensures VectorWeight(counts, index, draw) ==
      ChooseOrZero(DeckKernel.SumCounts(counts, index), draw)
    decreases |counts| - index, 2, 0
  {
    if index == |counts| {
      assert DeckKernel.SumCounts(counts, index) == 0;
      if draw == 0 {
        assert ChooseOrZero(0, 0) == 1;
      } else {
        assert ChooseOrZero(0, draw) == 0;
      }
    } else {
      VectorWeightRangeMatchesVandermonde(counts, index, draw, 0, counts[index] + 1);
      assert DeckKernel.SumCounts(counts, index) ==
        counts[index] + DeckKernel.SumCounts(counts, index + 1);
      VandermondeWeightTotal(counts[index], DeckKernel.SumCounts(counts, index + 1), draw);
    }
  }

  method BucketsSumToProcessed(distribution: AggregatedDistribution)
      returns (buckets: nat)
    requires IsNormalized(distribution)
    ensures buckets == distribution.exhausted +
      TurnCountPrefix(distribution.turnCounts, |distribution.turnCounts|)
    ensures buckets == distribution.processed
  {
    buckets := distribution.exhausted;
    var turn: nat := 0;

    while turn < |distribution.turnCounts|
      decreases |distribution.turnCounts| - turn
      invariant turn <= |distribution.turnCounts|
      invariant buckets == distribution.exhausted +
        TurnCountPrefix(distribution.turnCounts, turn)
    {
      buckets := buckets + distribution.turnCounts[turn];
      turn := turn + 1;
    }
  }

  method NormalizeAggregatedDistribution(distribution: AggregatedDistribution)
      returns (probabilities: AggregatedProbabilities)
    requires IsNormalized(distribution)
    requires distribution.processed > 0
    ensures probabilities.turnNumerators == distribution.turnCounts
    ensures probabilities.exhaustedNumerator == distribution.exhausted
    ensures probabilities.denominator == distribution.processed
    ensures probabilities.exhaustedNumerator +
      TurnCountPrefix(probabilities.turnNumerators, |probabilities.turnNumerators|) ==
        probabilities.denominator
  {
    var denominator := ToPositive(distribution.processed);
    probabilities := AggregatedProbabilities(
      distribution.turnCounts,
      distribution.exhausted,
      denominator
    );
  }

  method ProbabilityForBucket(
      probabilities: AggregatedProbabilities,
      bucket: nat
    ) returns (probability: Fraction)
    requires bucket <= |probabilities.turnNumerators|
    ensures probability.denominator == probabilities.denominator
    ensures probability.numerator ==
      (if bucket == |probabilities.turnNumerators| then
        probabilities.exhaustedNumerator else probabilities.turnNumerators[bucket])
  {
    if bucket == |probabilities.turnNumerators| {
      probability := Fraction(probabilities.exhaustedNumerator, probabilities.denominator);
    } else {
      probability := Fraction(probabilities.turnNumerators[bucket], probabilities.denominator);
    }
  }

  method AggregateFixedSequence(
      distribution: AggregatedDistribution,
      deck: Deck,
      openingHand: Hand,
      sequence: seq<Card>,
      cards: seq<CardBehavior>,
      life: nat
    ) returns (updated: AggregatedDistribution)
    requires |deck.counts| == |cards|
    requires |openingHand.counts| == |deck.counts|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires forall i | 0 <= i < |sequence| :: sequence[i] < |cards|
    requires forall i | 0 <= i < |deck.counts| ::
      openingHand.counts[i] <= deck.counts[i]
    requires IsNormalized(distribution)
    ensures IsNormalized(updated)
  {
    var outcome, remaining, finalState := RunDrawSequence(
      deck,
      openingHand,
      sequence,
      cards,
      life
    );

    match outcome {
      case Win(turn) =>
        if turn < |distribution.turnCounts| {
          updated := AddAggregatedOutcome(distribution, outcome);
        } else {
          updated := distribution;
        }
      case Exhausted =>
        updated := AddAggregatedOutcome(distribution, outcome);
    }
  }

  function CountPrefix(counts: seq<nat>, length: nat): nat
    requires length <= |counts|
  {
    DeckKernel.SumPrefix(counts, length)
  }

  lemma CountPrefixAppend(counts: seq<nat>, length: nat)
    requires length < |counts|
    ensures CountPrefix(counts, length + 1) == CountPrefix(counts, length) + counts[length]
    decreases length
  {
    assert CountPrefix(counts, length + 1) ==
      counts[length] + CountPrefix(counts, length);
  }

  lemma CountPrefixAllIsDeckSize(counts: seq<nat>)
    ensures CountPrefix(counts, |counts|) == DeckKernel.SumCounts(counts, 0)
  {
    DeckKernel.SumCountsDecompose(counts, |counts|);
    DeckKernel.AllZeroSum(counts, |counts|);
    assert DeckKernel.SumCounts(counts, |counts|) == 0;
  }

  lemma SumCountsPointwiseAdd(left: seq<nat>, right: seq<nat>, total: seq<nat>, index: nat)
    requires |left| == |right| == |total|
    requires index <= |left|
    requires forall i | 0 <= i < |left| :: left[i] + right[i] == total[i]
    ensures DeckKernel.SumCounts(left, index) + DeckKernel.SumCounts(right, index) == DeckKernel.SumCounts(total, index)
    decreases |left| - index
  {
    if index < |left| {
      SumCountsPointwiseAdd(left, right, total, index + 1);
    }
  }

  method AnalyzeHandTypes(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      weight: nat,
      distribution: AggregatedDistribution)
      returns (updated: AggregatedDistribution)
    requires |cards| == |deck.counts|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires index <= |deck.counts|
    requires |handCounts| == |deck.counts|
    requires forall i | 0 <= i < index :: handCounts[i] <= deck.counts[i]
    requires forall i | index <= i < |deck.counts| :: handCounts[i] == 0
    requires DeckKernel.SumCounts(handCounts, 0) + cardsLeft == drawCount
    requires drawCount == OpeningDraw(deck, drawCount)
    requires weight > 0
    requires IsNormalized(distribution)
    requires |distribution.turnCounts| == DeckSize(deck) + 2
    ensures IsNormalized(updated)
    ensures |updated.turnCounts| == |distribution.turnCounts|
    ensures updated.processed == distribution.processed + weight *
      VectorWeight(deck.counts, index, cardsLeft) * Factorial(DeckSize(deck) - drawCount)
    decreases |deck.counts| - index, 3, 0
  {
    var remainingDeckCount := DeckSize(deck) - drawCount;
    if index == |deck.counts| {
      if cardsLeft == 0 {
        var hand := Hand(handCounts);
        var remaining, afterOpeningTurn := RunOpeningTurn(deck, hand, cards, life);
        assert forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i];
        SumCountsPointwiseAdd(remaining.counts, hand.counts, deck.counts, 0);
        assert DeckSize(remaining) + DeckKernel.SumCounts(hand.counts, 0) == DeckSize(deck);
        assert DeckSize(remaining) == remainingDeckCount;
        var emptySuffix := EmptyAggregatedDistribution(|distribution.turnCounts| - 1);
        var suffix, memo := AnalyzeMemoizedDrawSuffix(
          afterOpeningTurn, remaining.counts, cards, life, emptySuffix, []);
        updated := AddScaledAggregatedDistribution(distribution, suffix, weight);
        assert VectorWeight(deck.counts, index, cardsLeft) == 1;
      } else {
        updated := distribution;
        assert VectorWeight(deck.counts, index, cardsLeft) == 0;
      }
    } else {
      updated := AnalyzeHandTypeChoices(
        deck, drawCount, life, cards, index, cardsLeft, handCounts, weight, distribution);
    }
  }

  method AnalyzeOneHandTypeChoice(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      count: nat,
      weight: nat,
      distribution: AggregatedDistribution)
      returns (updated: AggregatedDistribution)
    requires |cards| == |deck.counts|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires index < |deck.counts|
    requires count <= deck.counts[index]
    requires count <= cardsLeft
    requires |handCounts| == |deck.counts|
    requires forall i | 0 <= i < index :: handCounts[i] <= deck.counts[i]
    requires forall i | index <= i < |deck.counts| :: handCounts[i] == 0
    requires DeckKernel.SumCounts(handCounts, 0) + cardsLeft == drawCount
    requires drawCount == OpeningDraw(deck, drawCount)
    requires weight > 0
    requires IsNormalized(distribution)
    requires |distribution.turnCounts| == DeckSize(deck) + 2
    ensures IsNormalized(updated)
    ensures |updated.turnCounts| == |distribution.turnCounts|
    ensures updated.processed == distribution.processed +
      weight * Factorial(DeckSize(deck) - drawCount) *
        Binomial(deck.counts[index], count) *
        VectorWeight(deck.counts, index + 1, cardsLeft - count)
    decreases |deck.counts| - index, 0, 0
  {
    var nextHandCounts := handCounts[index := count];
    DeckKernel.SumCountsUpdate(handCounts, 0, index, count);
    assert handCounts[index] == 0;
    assert DeckKernel.SumCounts(nextHandCounts, 0) + (cardsLeft - count) == drawCount;
    assert forall i | 0 <= i < index :: nextHandCounts[i] <= deck.counts[i];
    assert nextHandCounts[index] <= deck.counts[index];
    assert forall i | index + 1 <= i < |deck.counts| :: nextHandCounts[i] == 0;
    BinomialPositive(deck.counts[index], count);
    assert Binomial(deck.counts[index], count) > 0;
    var nextWeight := weight * Binomial(deck.counts[index], count);
    assert nextWeight > 0;
    updated := AnalyzeHandTypes(
      deck, drawCount, life, cards, index + 1, cardsLeft - count,
      nextHandCounts, nextWeight, distribution);
    assert updated.processed == distribution.processed + nextWeight *
      VectorWeight(deck.counts, index + 1, cardsLeft - count) *
      Factorial(DeckSize(deck) - drawCount);
  }

  method AnalyzeHandTypeChoiceRange(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      weight: nat,
      start: nat,
      end: nat,
      distribution: AggregatedDistribution)
      returns (updated: AggregatedDistribution)
    requires |cards| == |deck.counts|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires index < |deck.counts|
    requires end <= deck.counts[index] + 1
    requires end <= cardsLeft + 1
    requires start <= end
    requires |handCounts| == |deck.counts|
    requires forall i | 0 <= i < index :: handCounts[i] <= deck.counts[i]
    requires forall i | index <= i < |deck.counts| :: handCounts[i] == 0
    requires DeckKernel.SumCounts(handCounts, 0) + cardsLeft == drawCount
    requires drawCount == OpeningDraw(deck, drawCount)
    requires weight > 0
    requires IsNormalized(distribution)
    requires |distribution.turnCounts| == DeckSize(deck) + 2
    ensures IsNormalized(updated)
    ensures |updated.turnCounts| == |distribution.turnCounts|
    ensures updated.processed == distribution.processed +
      weight * Factorial(DeckSize(deck) - drawCount) *
        VectorWeightRange(deck.counts, index, cardsLeft, start, end)
    decreases |deck.counts| - index, 1, end - start
  {
    if start == end {
      updated := distribution;
    } else {
      var afterChoice := AnalyzeOneHandTypeChoice(
        deck, drawCount, life, cards, index, cardsLeft, handCounts, start,
        weight, distribution);
      if start + 1 < end {
        updated := AnalyzeHandTypeChoiceRange(
          deck, drawCount, life, cards, index, cardsLeft, handCounts, weight,
          start + 1, end, afterChoice);
      } else {
        updated := afterChoice;
      }
      VectorWeightRangeFirstSplit(
        deck.counts, index, cardsLeft, start, end);
    }
  }

  method AnalyzeHandTypeChoices(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      weight: nat,
      distribution: AggregatedDistribution)
      returns (updated: AggregatedDistribution)
    requires |cards| == |deck.counts|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires index < |deck.counts|
    requires |handCounts| == |deck.counts|
    requires forall i | 0 <= i < index :: handCounts[i] <= deck.counts[i]
    requires forall i | index <= i < |deck.counts| :: handCounts[i] == 0
    requires DeckKernel.SumCounts(handCounts, 0) + cardsLeft == drawCount
    requires drawCount == OpeningDraw(deck, drawCount)
    requires weight > 0
    requires IsNormalized(distribution)
    requires |distribution.turnCounts| == DeckSize(deck) + 2
    ensures IsNormalized(updated)
    ensures |updated.turnCounts| == |distribution.turnCounts|
    ensures updated.processed == distribution.processed + weight *
      VectorWeight(deck.counts, index, cardsLeft) * Factorial(DeckSize(deck) - drawCount)
    decreases |deck.counts| - index, 2, 0
  {
    var remainingDeckCount := DeckSize(deck) - drawCount;
    var maximum := if deck.counts[index] < cardsLeft then deck.counts[index] else cardsLeft;
    var choiceEnd := maximum + 1;
    updated := AnalyzeHandTypeChoiceRange(
      deck, drawCount, life, cards, index, cardsLeft, handCounts, weight,
      0, choiceEnd, distribution);
    if choiceEnd < deck.counts[index] + 1 {
      assert maximum == cardsLeft;
      assert cardsLeft < choiceEnd;
      VectorWeightRangeCompletePrefix(
        deck.counts, index, cardsLeft, choiceEnd);
    }
    assert VectorWeight(deck.counts, index, cardsLeft) ==
      VectorWeightRange(deck.counts, index, cardsLeft, 0, choiceEnd);
    assert updated.processed == distribution.processed + weight *
      VectorWeight(deck.counts, index, cardsLeft) * Factorial(remainingDeckCount);
  }

  method AnalyzeAllPossibleDeals(
      deck: Deck, requestedOpening: nat, life: nat, cards: seq<CardBehavior>)
      returns (distribution: AggregatedDistribution)
    requires |deck.counts| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures IsNormalized(distribution)
    ensures distribution.processed ==
      Binomial(DeckSize(deck), OpeningDraw(deck, requestedOpening)) *
      Factorial(DeckSize(deck) - OpeningDraw(deck, requestedOpening))
  {
    var maximumTurn := DeckSize(deck) + 1;
    var drawCount := OpeningDraw(deck, requestedOpening);
    var remainingCount := DeckSize(deck) - drawCount;
    var initialHand := DeckKernel.ZeroCounts(|deck.counts|);
    AllZeroSum(initialHand, 0);
    var empty := EmptyAggregatedDistribution(maximumTurn);
    distribution := AnalyzeHandTypes(
      deck, drawCount, life, cards, 0, drawCount, initialHand, 1, empty);
    VectorWeightIsChoose(deck.counts, 0, drawCount);
    assert drawCount <= DeckSize(deck);
    assert ChooseOrZero(DeckSize(deck), drawCount) == Binomial(DeckSize(deck), drawCount);
    assert remainingCount == DeckSize(deck) - drawCount;
    assert distribution.processed == Factorial(remainingCount) *
      Binomial(DeckSize(deck), drawCount);
  }

  method AggregationTest()
  {
    var distribution := EmptyAggregatedDistribution(3);
    distribution := AddAggregatedOutcome(distribution, Win(2));
    distribution := AddAggregatedOutcome(distribution, Exhausted);

    var buckets := BucketsSumToProcessed(distribution);
    assert distribution.turnCounts[2] == 1;
    assert distribution.exhausted == 1;
    assert distribution.processed == 2;
    assert buckets == 2;

    var probabilities := NormalizeAggregatedDistribution(distribution);
    assert probabilities.denominator == 2;
    assert probabilities.turnNumerators[2] == 1;
    assert probabilities.exhaustedNumerator == 1;
    var winProbability := ProbabilityForBucket(probabilities, 2);
    var exhaustedProbability := ProbabilityForBucket(probabilities, 4);
    assert winProbability.numerator == 1;
    assert exhaustedProbability.numerator == 1;
    assert winProbability.denominator == 2;
    assert exhaustedProbability.denominator == 2;
  }

  method SmallDeckWeightingExample()
  {
    var deck := Deck([2, 1]);
    var openingTypeAMultiplicity := Binomial(2, 1) * Binomial(1, 0);
    var openingTypeBMultiplicity := Binomial(2, 0) * Binomial(1, 1);
    var mixedDrawOrderMultiplicity := Factorial(1) * Factorial(1);
    var typeADrawOrderMultiplicity := Factorial(2) * Factorial(0);
    assert openingTypeAMultiplicity == 2;
    assert openingTypeBMultiplicity == 1;
    assert mixedDrawOrderMultiplicity == 1;
    assert typeADrawOrderMultiplicity == 2;

    var distribution := EmptyAggregatedDistribution(DeckSize(deck) + 1);
    distribution := AddWeightedAggregatedOutcome(
      distribution, Exhausted, openingTypeAMultiplicity * mixedDrawOrderMultiplicity
    );
    distribution := AddWeightedAggregatedOutcome(
      distribution, Exhausted, openingTypeAMultiplicity * mixedDrawOrderMultiplicity
    );
    distribution := AddWeightedAggregatedOutcome(
      distribution, Exhausted, openingTypeBMultiplicity * typeADrawOrderMultiplicity
    );

    assert distribution.processed == Binomial(3, 1) * Factorial(2);
    assert distribution.processed == 6;
    assert distribution.exhausted == 6;
  }

}
