include "OutcomeDistribution.dfy"
include "Probability.dfy"
include "CardCatalog.dfy"
include "DrawMemo.dfy"

module AggregationKernel {
  import opened DeckKernel
  import opened CombinatoricsKernel
  import opened GoldfishTurnKernel
  import opened OpeningTurnKernel
  import opened GameSimulationKernel
  import opened OutcomeDistributionKernel
  import opened ProbabilityKernel
  import NativeDrawMemo

  datatype AggregatedDistribution = AggregatedDistribution(
    turnCounts: seq<nat>,
    exhausted: nat,
    processed: nat
  )

  // Cached results also record where a winning bucket may be nonzero.
  datatype DrawSuffix = DrawSuffix(
    distribution: AggregatedDistribution, firstTurn: nat, endTurn: nat)

  ghost predicate WinsInRange(counts: seq<nat>, firstTurn: nat, endTurn: nat)
  {
    firstTurn <= endTurn <= |counts| &&
    forall turn | 0 <= turn < |counts| && !(firstTurn <= turn < endTurn) ::
      counts[turn] == 0
  }

  datatype DrawMemoKey = DrawMemoKey(state: State, remaining: seq<nat>)

  // Each solve owns a fresh table for its card catalog and turn range.
  class DrawMemo {
    const cards: seq<CardBehavior>
    const turnCount: nat
    const table: NativeDrawMemo.Cache<DrawMemoKey, DrawSuffix>

    constructor(catalog: seq<CardBehavior>, bucketCount: nat)
      ensures cards == catalog && turnCount == bucketCount
      ensures fresh(table) && Valid()
    {
      cards := catalog;
      turnCount := bucketCount;
      table := new NativeDrawMemo.Cache<DrawMemoKey, DrawSuffix>();
    }

    ghost predicate Valid()
      reads this, table
    {
      forall key | key in table.entries :: ValidEntry(key, table.entries[key])
    }

    ghost predicate ValidEntry(key: DrawMemoKey, result: DrawSuffix)
      reads this
    {
      |result.distribution.turnCounts| == turnCount &&
      IsNormalized(result.distribution) &&
      WinsInRange(result.distribution.turnCounts, result.firstTurn, result.endTurn) &&
      result.distribution.processed == Factorial(DeckKernel.SumCounts(key.remaining, 0))
    }

    method Get(key: DrawMemoKey, fallback: DrawSuffix)
        returns (found: bool, result: DrawSuffix)
      requires Valid()
      ensures found <==> key in table.entries
      ensures found ==> result == table.entries[key]
      ensures !found ==> result == fallback
      ensures found ==> ValidEntry(key, result)
    {
      found, result := table.Get(key, fallback);
    }

    method Put(key: DrawMemoKey, result: DrawSuffix)
      requires Valid() && ValidEntry(key, result)
      modifies table
      ensures table.entries == old(table.entries)[key := result]
      ensures Valid()
    {
      table.Put(key, result);
    }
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
    ensures WinsInRange(distribution.turnCounts, 0, 0)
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
    ensures outcome.Win? ==>
      (updated.turnCounts ==
        distribution.turnCounts[outcome.turn := distribution.turnCounts[outcome.turn] + weight])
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

  lemma TurnPrefixThroughZeros(counts: seq<nat>, start: nat, end: nat)
    requires start <= end <= |counts|
    requires forall turn | start <= turn < end :: counts[turn] == 0
    ensures TurnCountPrefix(counts, start) == TurnCountPrefix(counts, end)
    decreases end - start
  {
    if start < end {
      TurnPrefixThroughZeros(counts, start, end - 1);
    }
  }

  // Only the parent accumulator is mutable. Cached child buckets stay immutable.
  method AddScaledTurnCounts(
      counts: array<nat>, suffix: seq<nat>, multiplier: nat,
      firstTurn: nat, endTurn: nat)
    requires counts.Length == |suffix|
    requires WinsInRange(suffix, firstTurn, endTurn)
    modifies counts
    ensures forall i | 0 <= i < counts.Length ::
      counts[i] == old(counts[i]) + multiplier * suffix[i]
    ensures TurnCountPrefix(counts[..], counts.Length) ==
      TurnCountPrefix(old(counts[..]), counts.Length) + multiplier * TurnCountPrefix(suffix, |suffix|)
  {
    ghost var initial := counts[..];
    TurnPrefixThroughZeros(suffix, 0, firstTurn);
    var turn := firstTurn;
    while turn < endTurn
      invariant firstTurn <= turn <= endTurn
      invariant forall i | firstTurn <= i < turn ::
        counts[i] == initial[i] + multiplier * suffix[i]
      invariant forall i | 0 <= i < counts.Length && !(firstTurn <= i < turn) ::
        counts[i] == initial[i]
      invariant TurnCountPrefix(counts[..], counts.Length) ==
        TurnCountPrefix(initial, counts.Length) + multiplier * TurnCountPrefix(suffix, turn)
    {
      ghost var before := counts[..];
      var weight := suffix[turn];
      if weight > 0 {
        var amount := multiplier * weight;
        counts[turn] := counts[turn] + amount;
        assert counts[..] == before[turn := before[turn] + amount] by {
          forall i | 0 <= i < counts.Length
            ensures counts[..][i] == before[turn := before[turn] + amount][i]
          {}
        }
        PrefixAfterAdd(before, turn, amount, counts.Length);
      }
      assert counts[turn] == initial[turn] + multiplier * suffix[turn];
      assert TurnCountPrefix(suffix, turn + 1) ==
        TurnCountPrefix(suffix, turn) + suffix[turn];
      turn := turn + 1;
    }
    TurnPrefixThroughZeros(suffix, endTurn, |suffix|);
    forall i | 0 <= i < counts.Length
      ensures counts[i] == initial[i] + multiplier * suffix[i]
    {
      if !(firstTurn <= i < endTurn) {
        assert suffix[i] == 0;
      }
    }
  }

  method MergeSuffixTurnCounts(
      counts: array<nat>, firstTurn: nat, endTurn: nat, suffix: DrawSuffix, multiplier: nat)
      returns (newFirst: nat, newEnd: nat)
    requires counts.Length == |suffix.distribution.turnCounts|
    requires WinsInRange(counts[..], firstTurn, endTurn)
    requires WinsInRange(suffix.distribution.turnCounts, suffix.firstTurn, suffix.endTurn)
    modifies counts
    ensures WinsInRange(counts[..], newFirst, newEnd)
    ensures TurnCountPrefix(counts[..], counts.Length) ==
      TurnCountPrefix(old(counts[..]), counts.Length) +
      multiplier * TurnCountPrefix(suffix.distribution.turnCounts, counts.Length)
  {
    ghost var before := counts[..];
    AddScaledTurnCounts(counts, suffix.distribution.turnCounts, multiplier,
      suffix.firstTurn, suffix.endTurn);
    if suffix.firstTurn == suffix.endTurn {
      newFirst, newEnd := firstTurn, endTurn;
    } else if firstTurn == endTurn {
      newFirst, newEnd := suffix.firstTurn, suffix.endTurn;
    } else {
      newFirst := if suffix.firstTurn < firstTurn then suffix.firstTurn else firstTurn;
      newEnd := if suffix.endTurn > endTurn then suffix.endTurn else endTurn;
    }
    forall turn | 0 <= turn < counts.Length && !(newFirst <= turn < newEnd)
      ensures counts[..][turn] == 0
    {
      assert !(firstTurn <= turn < endTurn);
      assert !(suffix.firstTurn <= turn < suffix.endTurn);
      assert before[turn] == 0;
      assert suffix.distribution.turnCounts[turn] == 0;
    }
  }

  method AddScaledAggregatedDistribution(
      distribution: AggregatedDistribution,
      suffix: DrawSuffix,
      multiplier: nat)
      returns (updated: AggregatedDistribution)
    requires multiplier > 0
    requires IsNormalized(distribution) && IsNormalized(suffix.distribution)
    requires |distribution.turnCounts| == |suffix.distribution.turnCounts|
    requires WinsInRange(suffix.distribution.turnCounts, suffix.firstTurn, suffix.endTurn)
    ensures IsNormalized(updated)
    ensures |updated.turnCounts| == |distribution.turnCounts|
    ensures updated.processed == distribution.processed + multiplier * suffix.distribution.processed
    ensures updated.exhausted == distribution.exhausted + multiplier * suffix.distribution.exhausted
    ensures forall i | 0 <= i < |updated.turnCounts| ::
      updated.turnCounts[i] == distribution.turnCounts[i] + multiplier * suffix.distribution.turnCounts[i]
  {
    var counts := new nat[|distribution.turnCounts|](
      i requires 0 <= i < |distribution.turnCounts| => distribution.turnCounts[i]);
    assert counts[..] == distribution.turnCounts;
    AddScaledTurnCounts(counts, suffix.distribution.turnCounts, multiplier, suffix.firstTurn, suffix.endTurn);
    updated := AggregatedDistribution(
      counts[..], distribution.exhausted + multiplier * suffix.distribution.exhausted,
      distribution.processed + multiplier * suffix.distribution.processed);
  }

  method AnalyzeMemoizedDrawSuffix(
      state: State,
      remaining: seq<nat>,
      cards: seq<CardBehavior>,
      factorials: seq<nat>,
      empty: AggregatedDistribution,
      cache: DrawMemo)
      returns (result: DrawSuffix)
    requires |state.hand| == |cards| && |state.permanents| == |cards|
    requires |remaining| == |cards|
    requires DeckKernel.SumCounts(remaining, 0) < |factorials|
    requires FactorialTableIsExact(factorials)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires state.turn + DeckKernel.SumCounts(remaining, 0) < |empty.turnCounts|
    requires IsNormalized(empty) && empty.processed == 0
    requires WinsInRange(empty.turnCounts, 0, 0)
    requires cache.cards == cards && cache.turnCount == |empty.turnCounts|
    requires cache.Valid()
    modifies cache.table
    ensures IsNormalized(result.distribution)
    ensures |result.distribution.turnCounts| == |empty.turnCounts|
    ensures result.distribution.processed == Factorial(DeckKernel.SumCounts(remaining, 0))
    ensures WinsInRange(result.distribution.turnCounts, result.firstTurn, result.endTurn)
    ensures cache.Valid()
    decreases DeckKernel.SumCounts(remaining, 0)
  {
    var key := DrawMemoKey(state, remaining);
    var found, cached := cache.Get(key, DrawSuffix(empty, 0, 0));
    if found {
      result := cached;
    } else {
      var deckSize := DeckKernel.SumCounts(remaining, 0);
      FactorialTableAt(factorials, deckSize);
      if state.life == 0 {
        FactorialPositive(deckSize);
        var distribution := AddWeightedAggregatedOutcome(empty, Win(state.turn), factorials[deckSize]);
        result := DrawSuffix(distribution, state.turn, state.turn + 1);
      } else if deckSize == 0 {
        var distribution := AddWeightedAggregatedOutcome(empty, Exhausted, 1);
        result := DrawSuffix(distribution, 0, 0);
      } else {
        var zero: nat := 0;
        var counts := new nat[|empty.turnCounts|](_ => zero);
        ZeroPrefix(counts[..], counts.Length);
        var firstTurn: nat := 0;
        var endTurn: nat := 0;
        var exhausted: nat := 0;
        ghost var processed: nat := 0;
        var cardIndex: nat := 0;
        while cardIndex < |remaining|
          decreases |remaining| - cardIndex
          invariant cardIndex <= |remaining|
          invariant exhausted + TurnCountPrefix(counts[..], counts.Length) == processed
          invariant WinsInRange(counts[..], firstTurn, endTurn)
          invariant cache.Valid()
          invariant processed == Factorial(deckSize - 1) *
            DeckKernel.SumPrefix(remaining, cardIndex)
        {
          if remaining[cardIndex] > 0 {
            var afterDeck, drew := DrawCard(Deck(remaining), cardIndex);
            assert drew;
            assert DeckSize(afterDeck) + 1 == deckSize;
            var afterDraw := cards[cardIndex].addToHand(state);
            var afterTurn := RunTurn(afterDraw, cards);
            var child := AnalyzeMemoizedDrawSuffix(
              afterTurn, afterDeck.counts, cards, factorials, empty, cache);
            var multiplier := remaining[cardIndex];
            firstTurn, endTurn := MergeSuffixTurnCounts(
              counts, firstTurn, endTurn, child, multiplier);
            if child.distribution.exhausted > 0 {
              exhausted := exhausted + multiplier * child.distribution.exhausted;
            }
            processed := processed + multiplier * child.distribution.processed;
          }
          CountPrefixAppend(remaining, cardIndex);
          assert DeckKernel.SumPrefix(remaining, cardIndex + 1) ==
            DeckKernel.SumPrefix(remaining, cardIndex) + remaining[cardIndex];
          assert processed == Factorial(deckSize - 1) *
            DeckKernel.SumPrefix(remaining, cardIndex + 1);
          cardIndex := cardIndex + 1;
        }
        CountPrefixAllIsDeckSize(remaining);
        assert CountPrefix(remaining, |remaining|) == deckSize;
        assert deckSize * Factorial(deckSize - 1) == Factorial(deckSize);
        result := DrawSuffix(AggregatedDistribution(counts[..], exhausted, factorials[deckSize]),
          firstTurn, endTurn);
      }
      assert IsNormalized(result.distribution);
      assert result.distribution.processed == Factorial(deckSize);
      cache.Put(key, result);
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
      factorials: seq<nat>,
      binomials: seq<seq<nat>>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      weight: nat,
      distribution: AggregatedDistribution,
      cache: DrawMemo)
      returns (updated: AggregatedDistribution)
    requires |cards| == |deck.counts|
    requires DeckSize(deck) - drawCount < |factorials|
    requires FactorialTableIsExact(factorials)
    requires DeckSize(deck) < |binomials|
    requires BinomialTableIsExact(binomials, drawCount)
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
    requires cache.cards == cards && cache.turnCount == |distribution.turnCounts|
    requires cache.Valid()
    modifies cache.table
    ensures cache.Valid()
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
        var suffix := AnalyzeMemoizedDrawSuffix(
          afterOpeningTurn, remaining.counts, cards, factorials, emptySuffix, cache);
        updated := AddScaledAggregatedDistribution(distribution, suffix, weight);
        assert VectorWeight(deck.counts, index, cardsLeft) == 1;
      } else {
        updated := distribution;
        assert VectorWeight(deck.counts, index, cardsLeft) == 0;
      }
    } else {
      updated := AnalyzeHandTypeChoices(
        deck, drawCount, life, cards, factorials, binomials, index, cardsLeft, handCounts, weight, distribution, cache);
    }
  }

  method AnalyzeOneHandTypeChoice(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      factorials: seq<nat>,
      binomials: seq<seq<nat>>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      count: nat,
      weight: nat,
      distribution: AggregatedDistribution,
      cache: DrawMemo)
      returns (updated: AggregatedDistribution)
    requires |cards| == |deck.counts|
    requires DeckSize(deck) - drawCount < |factorials|
    requires FactorialTableIsExact(factorials)
    requires DeckSize(deck) < |binomials|
    requires BinomialTableIsExact(binomials, drawCount)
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
    requires cache.cards == cards && cache.turnCount == |distribution.turnCounts|
    requires cache.Valid()
    modifies cache.table
    ensures cache.Valid()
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
    DeckKernel.SumCountsDecompose(deck.counts, index);
    DeckKernel.SumCountAtMostSuffix(deck.counts, index);
    var population := deck.counts[index];
    assert population <= DeckSize(deck);
    BinomialTableAt(binomials, drawCount, population, count);
    var nextWeight := weight * binomials[population][count];
    assert nextWeight > 0;
    updated := AnalyzeHandTypes(
      deck, drawCount, life, cards, factorials, binomials, index + 1, cardsLeft - count,
      nextHandCounts, nextWeight, distribution, cache);
    assert updated.processed == distribution.processed + nextWeight *
      VectorWeight(deck.counts, index + 1, cardsLeft - count) *
      Factorial(DeckSize(deck) - drawCount);
  }

  lemma AssociateWeights(scale: nat, first: nat, second: nat)
    ensures scale * first * second == scale * (first * second)
  {}

  method {:isolate_assertions} AnalyzeHandTypeChoiceRange(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      factorials: seq<nat>,
      binomials: seq<seq<nat>>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      weight: nat,
      start: nat,
      end: nat,
      distribution: AggregatedDistribution,
      cache: DrawMemo)
      returns (updated: AggregatedDistribution)
    requires |cards| == |deck.counts|
    requires DeckSize(deck) - drawCount < |factorials|
    requires FactorialTableIsExact(factorials)
    requires DeckSize(deck) < |binomials|
    requires BinomialTableIsExact(binomials, drawCount)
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
    requires cache.cards == cards && cache.turnCount == |distribution.turnCounts|
    requires cache.Valid()
    modifies cache.table
    ensures cache.Valid()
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
        deck, drawCount, life, cards, factorials, binomials, index, cardsLeft, handCounts, start,
        weight, distribution, cache);
      ghost var factorialWeight := weight * Factorial(DeckSize(deck) - drawCount);
      ghost var handWeight := Binomial(deck.counts[index], start);
      ghost var laterWeight := VectorWeight(deck.counts, index + 1, cardsLeft - start);
      ghost var firstWeight := handWeight * laterWeight;
      ghost var restWeight := VectorWeightRange(deck.counts, index, cardsLeft, start + 1, end);
      assert afterChoice.processed == distribution.processed + factorialWeight * handWeight * laterWeight;
      AssociateWeights(factorialWeight, handWeight, laterWeight);
      assert afterChoice.processed == distribution.processed + factorialWeight * firstWeight;
      if start + 1 < end {
        updated := AnalyzeHandTypeChoiceRange(
          deck, drawCount, life, cards, factorials, binomials, index, cardsLeft, handCounts, weight,
          start + 1, end, afterChoice, cache);
      } else {
        assert restWeight == 0;
        updated := afterChoice;
      }
      assert updated.processed == afterChoice.processed + factorialWeight * restWeight;
      VectorWeightRangeFirstSplit(deck.counts, index, cardsLeft, start, end);
      assert VectorWeightRange(deck.counts, index, cardsLeft, start, end) == firstWeight + restWeight;
      calc {
        updated.processed;
        == distribution.processed + factorialWeight * firstWeight + factorialWeight * restWeight;
        == distribution.processed + factorialWeight * (firstWeight + restWeight);
        == distribution.processed + factorialWeight *
             VectorWeightRange(deck.counts, index, cardsLeft, start, end);
      }
    }
  }

  method AnalyzeHandTypeChoices(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      factorials: seq<nat>,
      binomials: seq<seq<nat>>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      weight: nat,
      distribution: AggregatedDistribution,
      cache: DrawMemo)
      returns (updated: AggregatedDistribution)
    requires |cards| == |deck.counts|
    requires DeckSize(deck) - drawCount < |factorials|
    requires FactorialTableIsExact(factorials)
    requires DeckSize(deck) < |binomials|
    requires BinomialTableIsExact(binomials, drawCount)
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
    requires cache.cards == cards && cache.turnCount == |distribution.turnCounts|
    requires cache.Valid()
    modifies cache.table
    ensures cache.Valid()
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
      deck, drawCount, life, cards, factorials, binomials, index, cardsLeft, handCounts, weight,
      0, choiceEnd, distribution, cache);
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
    var factorials := BuildFactorialTable(remainingCount);
    var binomials := BuildBinomialTable(DeckSize(deck), drawCount);
    var initialHand := DeckKernel.ZeroCounts(|deck.counts|);
    AllZeroSum(initialHand, 0);
    var empty := EmptyAggregatedDistribution(maximumTurn);
    var cache := new DrawMemo(cards, |empty.turnCounts|);
    distribution := AnalyzeHandTypes(
      deck, drawCount, life, cards, factorials, binomials, 0, drawCount, initialHand, 1, empty, cache);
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
