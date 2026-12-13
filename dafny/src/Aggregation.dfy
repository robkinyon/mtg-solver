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

  datatype DrawState = DrawState(state: State, remaining: seq<nat>)
  datatype FrontierKeys = NoKeys | KeyNode(head: DrawState, tail: FrontierKeys)

  ghost function KeysOf(keys: FrontierKeys): set<DrawState>
  {
    if keys.NoKeys? then {} else {keys.head} + KeysOf(keys.tail)
  }

  ghost predicate DistinctKeys(keys: FrontierKeys)
  {
    keys.NoKeys? || (keys.head !in KeysOf(keys.tail) && DistinctKeys(keys.tail))
  }

  ghost function StoredWeight(weights: map<DrawState, nat>, key: DrawState): nat
  {
    if key in weights then weights[key] else 0
  }

  ghost function PendingWeight(keys: FrontierKeys, weights: map<DrawState, nat>): nat
  {
    if keys.NoKeys? then 0 else
      StoredWeight(weights, keys.head) + PendingWeight(keys.tail, weights)
  }

  lemma IncreasePendingWeight(keys: FrontierKeys, weights: map<DrawState, nat>,
                              key: DrawState, amount: nat)
    requires DistinctKeys(keys)
    ensures PendingWeight(keys, weights[key := StoredWeight(weights, key) + amount]) ==
      PendingWeight(keys, weights) + (if key in KeysOf(keys) then amount else 0)
  {
    if !keys.NoKeys? {
      IncreasePendingWeight(keys.tail, weights, key, amount);
    }
  }

  // The hash table merges weights. Dafny keeps the list of unique keys so
  // iterating a completed layer needs no additional native operations.
  class Frontier {
    const turn: nat
    const remaining: nat
    const cardCount: nat
    const table: NativeDrawMemo.Cache<DrawState, nat>
    var keys: FrontierKeys

    constructor(atTurn: nat, cardsRemaining: nat, width: nat)
      ensures turn == atTurn && remaining == cardsRemaining && cardCount == width
      ensures fresh(table) && Complete() && keys.NoKeys? && Total() == 0
    {
      turn := atTurn;
      remaining := cardsRemaining;
      cardCount := width;
      table := new NativeDrawMemo.Cache<DrawState, nat>();
      keys := NoKeys;
      reveal Valid();
      reveal Complete();
      reveal Total();
    }

    ghost predicate ValidKey(key: DrawState)
      reads this
    {
      key.state.turn == turn &&
      |key.state.hand| == cardCount && |key.state.permanents| == cardCount &&
      |key.remaining| == cardCount && DeckKernel.SumCounts(key.remaining, 0) == remaining
    }

    opaque ghost predicate Valid()
      reads this, table
    {
      DistinctKeys(keys) && KeysOf(keys) <= table.entries.Keys &&
      forall key | key in table.entries :: ValidKey(key) && table.entries[key] > 0
    }

    opaque ghost function Total(): nat
      reads this, table
    {
      PendingWeight(keys, table.entries)
    }

    lemma ZeroWeightWhenEmpty()
      requires keys.NoKeys?
      ensures Total() == 0
    {
      reveal Total();
    }

    method Take() returns (key: DrawState, weight: nat)
      requires Valid() && !keys.NoKeys?
      modifies this
      ensures Valid() && ValidKey(key) && weight > 0
      ensures key == old(keys.head) && keys == old(keys.tail)
      ensures old(Total()) == Total() + weight
    {
      reveal Valid();
      reveal Total();
      key := keys.head;
      var found;
      found, weight := table.Get(key, 0);
      assert found;
      // Release each key node now; dropping an entire linked list in Rust
      // would recursively release the nodes and could overflow the stack.
      keys := keys.tail;
    }

    opaque ghost predicate Complete()
      reads this, table
    {
      Valid() && KeysOf(keys) == table.entries.Keys
    }

    lemma CompleteIsValid()
      requires Complete()
      ensures Valid()
    {
      reveal Complete();
    }

    method Add(key: DrawState, amount: nat)
      requires Complete() && ValidKey(key) && amount > 0
      modifies this, table
      ensures Complete() && Total() == old(Total()) + amount
      ensures table.entries == old(table.entries)[key := StoredWeight(old(table.entries), key) + amount]
    {
      reveal Complete();
      reveal Valid();
      reveal Total();
      var found, previous := table.Get(key, 0);
      ghost var before := table.entries;
      ghost var priorKeys := keys;
      assert previous == StoredWeight(before, key);
      IncreasePendingWeight(priorKeys, before, key, amount);
      table.Put(key, previous + amount);
      if !found {
        keys := KeyNode(key, keys);
      }
      assert KeysOf(keys) == table.entries.Keys;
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

  method {:isolate_assertions} ExpandDraws(key: DrawState, weight: nat, cards: seq<CardBehavior>, next: Frontier)
    requires weight > 0 && DeckKernel.SumCounts(key.remaining, 0) > 0
    requires |key.remaining| == |cards|
    requires |key.state.hand| == |cards| && |key.state.permanents| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires next.Complete() && next.cardCount == |cards|
    requires next.turn == key.state.turn + 1
    requires next.remaining + 1 == DeckKernel.SumCounts(key.remaining, 0)
    modifies next, next.table
    ensures next.Complete()
    ensures next.Total() == old(next.Total()) + weight * DeckKernel.SumCounts(key.remaining, 0)
  {
    ghost var initial := next.Total();
    for i: nat := 0 to |key.remaining|
      invariant next.Complete()
      invariant next.Total() == initial + weight * DeckKernel.SumPrefix(key.remaining, i)
    {
      if key.remaining[i] > 0 {
        var afterDeck, drew := DrawCard(Deck(key.remaining), i);
        assert drew;
        var afterDraw := cards[i].addToHand(key.state);
        assert afterDraw.turn == key.state.turn;
        var afterTurn := RunTurn(afterDraw, cards);
        next.Add(DrawState(afterTurn, afterDeck.counts), weight * key.remaining[i]);
      }
      CountPrefixAppend(key.remaining, i);
    }
    CountPrefixAllIsDeckSize(key.remaining);
  }

  lemma ScaleFactorialStep(n: nat, weight: nat)
    requires n > 0
    ensures weight * Factorial(n) == weight * n * Factorial(n - 1)
  {
    assert Factorial(n) == n * Factorial(n - 1);
    AssociateWeights(weight, n, Factorial(n - 1));
  }

  // This layer can only win on its own turn. Completion mass accounts for
  // the remaining physical draw orders even if an outcome is already final.
  method {:isolate_assertions} AdvanceFrontier(current: Frontier, cards: seq<CardBehavior>, factorials: seq<nat>)
      returns (next: Frontier, wins: nat, exhausted: nat)
    requires current.Valid() && current.cardCount == |cards|
    requires current.remaining < |factorials| && FactorialTableIsExact(factorials)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    modifies current
    ensures current.Valid() && current.keys.NoKeys?
    ensures fresh(next) && fresh(next.table) && next.Valid()
    ensures next.cardCount == current.cardCount && next.turn == current.turn + 1
    ensures next.remaining == (if current.remaining > 0 then current.remaining - 1 else 0)
    ensures current.remaining == 0 ==> next.keys.NoKeys?
    ensures wins + exhausted + next.Total() * Factorial(next.remaining) ==
      old(current.Total()) * Factorial(current.remaining)
  {
    ghost var initial := current.Total();
    var n := current.remaining;
    var nextRemaining := if n > 0 then n - 1 else 0;
    next := new Frontier(current.turn + 1, nextRemaining, |cards|);
    FactorialTableAt(factorials, n);
    FactorialTableAt(factorials, nextRemaining);
    var suffixWeight := factorials[n];
    wins, exhausted := 0, 0;
    while !current.keys.NoKeys?
      decreases current.keys
      invariant current.Valid()
      invariant next.Complete()
      invariant n == 0 ==> next.keys.NoKeys?
      invariant wins + exhausted + next.Total() * Factorial(nextRemaining) +
        current.Total() * Factorial(n) == initial * Factorial(n)
    {
      ghost var before := current.Total();
      ghost var finalized := wins + exhausted;
      ghost var future := next.Total();
      var key, weight := current.Take();
      assert before == weight + current.Total();
      if key.state.life == 0 {
        wins := wins + weight * suffixWeight;
      } else if n == 0 {
        exhausted := exhausted + weight;
      } else {
        ExpandDraws(key, weight, cards, next);
        assert next.Total() == future + weight * n;
        calc {
          next.Total() * Factorial(nextRemaining);
          == (future + weight * n) * Factorial(nextRemaining);
          == { WeightedSum(0, Factorial(nextRemaining), future, weight * n); }
             future * Factorial(nextRemaining) + weight * n * Factorial(nextRemaining);
          == { ScaleFactorialStep(n, weight); }
             future * Factorial(nextRemaining) + weight * Factorial(n);
        }
      }
      assert wins + exhausted + next.Total() * Factorial(nextRemaining) ==
        finalized + future * Factorial(nextRemaining) + weight * Factorial(n);
      calc {
        before * Factorial(n);
        == (weight + current.Total()) * Factorial(n);
        == { WeightedSum(0, Factorial(n), weight, current.Total()); }
           weight * Factorial(n) + current.Total() * Factorial(n);
      }
    }
    current.ZeroWeightWhenEmpty();
    next.CompleteIsValid();
  }

  method ResolveFrontiers(first: Frontier, cards: seq<CardBehavior>, factorials: seq<nat>,
                          maximumTurn: nat)
      returns (distribution: AggregatedDistribution)
    requires first.Valid() && first.cardCount == |cards|
    requires first.remaining < |factorials| && FactorialTableIsExact(factorials)
    requires first.turn + first.remaining <= maximumTurn
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures IsNormalized(distribution)
    modifies first
    ensures distribution.processed == old(first.Total()) * Factorial(first.remaining)
  {
    ghost var expected := first.Total() * Factorial(first.remaining);
    distribution := EmptyAggregatedDistribution(maximumTurn);
    var current := first;
    while !current.keys.NoKeys?
      decreases if current.keys.NoKeys? then 0 else current.remaining + 1
      invariant IsNormalized(distribution) && |distribution.turnCounts| == maximumTurn + 1
      invariant current.Valid() && current.cardCount == |cards|
      invariant current == first || fresh(current)
      invariant current.remaining < |factorials|
      invariant !current.keys.NoKeys? ==> current.turn + current.remaining <= maximumTurn
      invariant distribution.processed + current.Total() * Factorial(current.remaining) ==
        expected
    {
      var next, wins, exhausted := AdvanceFrontier(current, cards, factorials);
      if wins > 0 {
        distribution := AddWeightedAggregatedOutcome(distribution, Win(current.turn), wins);
      }
      if exhausted > 0 {
        distribution := AddWeightedAggregatedOutcome(distribution, Exhausted, exhausted);
      }
      current := next;
    }
    current.ZeroWeightWhenEmpty();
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
      binomials: seq<seq<nat>>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      weight: nat,
      frontier: Frontier)
    requires |cards| == |deck.counts|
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
    requires frontier.Complete() && frontier.cardCount == |cards|
    requires frontier.turn == 1 && frontier.remaining == DeckSize(deck) - drawCount
    modifies frontier, frontier.table
    ensures frontier.Complete()
    ensures frontier.Total() == old(frontier.Total()) + weight *
      VectorWeight(deck.counts, index, cardsLeft)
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
        frontier.Add(DrawState(afterOpeningTurn, remaining.counts), weight);
        assert VectorWeight(deck.counts, index, cardsLeft) == 1;
      } else {
        assert VectorWeight(deck.counts, index, cardsLeft) == 0;
      }
    } else {
      AnalyzeHandTypeChoices(
        deck, drawCount, life, cards, binomials, index, cardsLeft, handCounts, weight, frontier);
    }
  }

  method AnalyzeOneHandTypeChoice(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      binomials: seq<seq<nat>>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      count: nat,
      weight: nat,
      frontier: Frontier)
    requires |cards| == |deck.counts|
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
    requires frontier.Complete() && frontier.cardCount == |cards|
    requires frontier.turn == 1 && frontier.remaining == DeckSize(deck) - drawCount
    modifies frontier, frontier.table
    ensures frontier.Complete()
    ensures frontier.Total() == old(frontier.Total()) +
      weight *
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
    AnalyzeHandTypes(
      deck, drawCount, life, cards, binomials, index + 1, cardsLeft - count,
      nextHandCounts, nextWeight, frontier);
  }

  lemma AssociateWeights(scale: nat, first: nat, second: nat)
    ensures scale * first * second == scale * (first * second)
  {}

  lemma WeightedSum(initial: nat, weight: nat, first: nat, second: nat)
    ensures initial + weight * first + weight * second == initial + weight * (first + second)
  {}

  method {:isolate_assertions} AnalyzeHandTypeChoiceRange(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      binomials: seq<seq<nat>>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      weight: nat,
      start: nat,
      end: nat,
      frontier: Frontier)
    requires |cards| == |deck.counts|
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
    requires frontier.Complete() && frontier.cardCount == |cards|
    requires frontier.turn == 1 && frontier.remaining == DeckSize(deck) - drawCount
    modifies frontier, frontier.table
    ensures frontier.Complete()
    ensures frontier.Total() == old(frontier.Total()) +
      weight *
        VectorWeightRange(deck.counts, index, cardsLeft, start, end)
    decreases |deck.counts| - index, 1, end - start
  {
    if start < end {
      ghost var initial := frontier.Total();
      AnalyzeOneHandTypeChoice(
        deck, drawCount, life, cards, binomials, index, cardsLeft, handCounts, start,
        weight, frontier);
      ghost var handWeight := Binomial(deck.counts[index], start);
      ghost var laterWeight := VectorWeight(deck.counts, index + 1, cardsLeft - start);
      ghost var firstWeight := handWeight * laterWeight;
      ghost var restWeight := VectorWeightRange(deck.counts, index, cardsLeft, start + 1, end);
      AssociateWeights(weight, handWeight, laterWeight);
      ghost var afterChoice := frontier.Total();
      assert afterChoice == initial + weight * firstWeight;
      if start + 1 < end {
        AnalyzeHandTypeChoiceRange(
          deck, drawCount, life, cards, binomials, index, cardsLeft, handCounts, weight,
          start + 1, end, frontier);
      } else {
        assert restWeight == 0;
      }
      assert frontier.Total() == afterChoice + weight * restWeight;
      VectorWeightRangeFirstSplit(deck.counts, index, cardsLeft, start, end);
      assert VectorWeightRange(deck.counts, index, cardsLeft, start, end) == firstWeight + restWeight;
      calc {
        frontier.Total();
        == initial + weight * firstWeight + weight * restWeight;
        == { WeightedSum(initial, weight, firstWeight, restWeight); }
           initial + weight * (firstWeight + restWeight);
        == initial + weight * VectorWeightRange(deck.counts, index, cardsLeft, start, end);
      }
    }
  }

  method AnalyzeHandTypeChoices(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      binomials: seq<seq<nat>>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      weight: nat,
      frontier: Frontier)
    requires |cards| == |deck.counts|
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
    requires frontier.Complete() && frontier.cardCount == |cards|
    requires frontier.turn == 1 && frontier.remaining == DeckSize(deck) - drawCount
    modifies frontier, frontier.table
    ensures frontier.Complete()
    ensures frontier.Total() == old(frontier.Total()) + weight *
      VectorWeight(deck.counts, index, cardsLeft)
    decreases |deck.counts| - index, 2, 0
  {
    var maximum := if deck.counts[index] < cardsLeft then deck.counts[index] else cardsLeft;
    var choiceEnd := maximum + 1;
    AnalyzeHandTypeChoiceRange(
      deck, drawCount, life, cards, binomials, index, cardsLeft, handCounts, weight,
      0, choiceEnd, frontier);
    if choiceEnd < deck.counts[index] + 1 {
      assert maximum == cardsLeft;
      assert cardsLeft < choiceEnd;
      VectorWeightRangeCompletePrefix(
        deck.counts, index, cardsLeft, choiceEnd);
    }
    assert VectorWeight(deck.counts, index, cardsLeft) ==
      VectorWeightRange(deck.counts, index, cardsLeft, 0, choiceEnd);
    assert frontier.Total() == old(frontier.Total()) + weight *
      VectorWeight(deck.counts, index, cardsLeft);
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
    var first := new Frontier(1, remainingCount, |cards|);
    AnalyzeHandTypes(deck, drawCount, life, cards, binomials, 0, drawCount, initialHand, 1, first);
    assert first.Total() == VectorWeight(deck.counts, 0, drawCount);
    first.CompleteIsValid();
    distribution := ResolveFrontiers(first, cards, factorials, maximumTurn);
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
