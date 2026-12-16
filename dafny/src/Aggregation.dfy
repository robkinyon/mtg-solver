include "Outcome.dfy"
include "Probability.dfy"
include "CardCatalog.dfy"
include "OpeningFrontier.dfy"

module AggregationKernel {
  import opened DeckKernel
  import opened CombinatoricsKernel
  import opened GoldfishTurnKernel
  import opened OutcomeKernel
  import opened ProbabilityKernel
  import opened DrawFrontierKernel
  import opened OpeningWeightsKernel
  import opened OpeningFrontierKernel

  datatype AggregatedDistribution = AggregatedDistribution(
    turnCounts: seq<nat>,
    exhausted: nat,
    processed: nat
  )

  // Each bucket's probability is its numerator divided by denominator.
  // The final bucket is the exhausted outcome.
  datatype AggregatedProbabilities = AggregatedProbabilities(
    turnNumerators: seq<nat>,
    exhaustedNumerator: nat,
    denominator: PositiveNat
  )

  // Allocate zeroed outcome buckets indexed from turn zero through maxTurn, inclusive.
  method EmptyAggregatedDistribution(maxTurn: nat)
      returns (distribution: AggregatedDistribution)
    ensures |distribution.turnCounts| == maxTurn + 1
    ensures distribution.exhausted == 0
    ensures distribution.processed == 0
    ensures IsNormalized(distribution)
  {
    distribution := AggregatedDistribution(DeckKernel.ZeroCounts(maxTurn + 1), 0, 0);
    DeckKernel.AllZeroSum(distribution.turnCounts, 0);
    DeckKernel.SumCountsDecompose(distribution.turnCounts, |distribution.turnCounts|);
  }

  // Add the deal weight to one outcome bucket and the processed total.
  method AddWeightedAggregatedOutcome(
      distribution: AggregatedDistribution,
      outcome: Outcome,
      weight: nat
    ) returns (updated: AggregatedDistribution)
    requires outcome.Win? ==> outcome.turn < |distribution.turnCounts|
    requires IsNormalized(distribution)
    ensures |updated.turnCounts| == |distribution.turnCounts|
    ensures updated.processed == distribution.processed + weight
    ensures outcome.Exhausted? ==> updated.exhausted == distribution.exhausted + weight
    ensures outcome.Exhausted? ==> updated.turnCounts == distribution.turnCounts
    ensures outcome.Win? ==> updated.exhausted == distribution.exhausted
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

  // Advance through turn layers until no unfinished state remains.
  // The completed mass plus the mass of all completions of pending prefixes stays constant.
  method ResolveFrontiers(first: Frontier, cards: seq<CardBehavior>, factorials: seq<nat>,
                          maximumTurn: nat)
      returns (distribution: AggregatedDistribution)
    requires first.Valid() && first.cardCount == |cards|
    requires first.remaining < |factorials| && FactorialTableIsExact(factorials)
    requires first.turn + first.remaining <= maximumTurn
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures IsNormalized(distribution)
    modifies first
    ensures |distribution.turnCounts| == maximumTurn + 1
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

  // Check that win and exhaustion counts account for every processed deal.
  predicate IsNormalized(distribution: AggregatedDistribution)
  {
    distribution.exhausted +
      DeckKernel.SumPrefix(distribution.turnCounts, |distribution.turnCounts|) ==
        distribution.processed
  }

  // Show how adding a weight to one turn changes prefixes that include that turn.
  lemma PrefixAfterAdd(counts: seq<nat>, turn: nat, amount: nat, length: nat)
    requires turn < |counts|
    requires length <= |counts|
    ensures DeckKernel.SumPrefix(counts[turn := counts[turn] + amount], length) ==
      DeckKernel.SumPrefix(counts, length) + (if turn < length then amount else 0)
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

  // Compute the bucket sum explicitly and prove it equals the declared processed count.
  method BucketsSumToProcessed(distribution: AggregatedDistribution)
      returns (buckets: nat)
    requires IsNormalized(distribution)
    ensures buckets == distribution.exhausted +
      DeckKernel.SumPrefix(distribution.turnCounts, |distribution.turnCounts|)
    ensures buckets == distribution.processed
  {
    buckets := distribution.exhausted;
    var turn: nat := 0;

    while turn < |distribution.turnCounts|
      decreases |distribution.turnCounts| - turn
      invariant turn <= |distribution.turnCounts|
      invariant buckets == distribution.exhausted +
        DeckKernel.SumPrefix(distribution.turnCounts, turn)
    {
      buckets := buckets + distribution.turnCounts[turn];
      turn := turn + 1;
    }
  }

  // Expose the counts as exact probabilities with a shared positive denominator.
  method NormalizeAggregatedDistribution(distribution: AggregatedDistribution)
      returns (probabilities: AggregatedProbabilities)
    requires IsNormalized(distribution)
    requires distribution.processed > 0
    ensures probabilities.turnNumerators == distribution.turnCounts
    ensures probabilities.exhaustedNumerator == distribution.exhausted
    ensures probabilities.denominator == distribution.processed
    ensures probabilities.exhaustedNumerator +
      DeckKernel.SumPrefix(probabilities.turnNumerators, |probabilities.turnNumerators|) ==
        probabilities.denominator
  {
    var denominator := ToPositive(distribution.processed);
    probabilities := AggregatedProbabilities(
      distribution.turnCounts,
      distribution.exhausted,
      denominator
    );
  }

  // Read a win bucket by turn index, with the index after the last win bucket denoting exhaustion.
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

  // Analyze all physical opening subsets and all orders of the remaining cards.
  // Seed one shared turn-one layer, then resolve it into exact win and exhaustion counts.
  method AnalyzeAllPossibleDeals(
      deck: Deck, requestedOpening: nat, life: nat, cards: seq<CardBehavior>)
      returns (distribution: AggregatedDistribution)
    requires |deck.counts| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures IsNormalized(distribution)
    ensures |distribution.turnCounts| == DeckSize(deck) + 2
    ensures distribution.processed > 0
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
    BinomialPositive(DeckSize(deck), drawCount);
  }


}
