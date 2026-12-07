include "OutcomeDistribution.dfy"
include "Probability.dfy"

module AggregationKernel {
  import opened DeckKernel
  import opened GoldfishTurnKernel
  import opened OpeningTurnKernel
  import opened MountainBoltSimulationKernel
  import opened OutcomeDistributionKernel
  import opened ProbabilityKernel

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
      life: nat
    ) returns (updated: AggregatedDistribution)
    requires |deck.counts| == CardCount
    requires |openingHand.counts| == CardCount
    requires forall i | 0 <= i < CardCount ::
      openingHand.counts[i] <= deck.counts[i]
    requires IsNormalized(distribution)
    ensures IsNormalized(updated)
  {
    var outcome, remaining, finalState := RunDrawSequence(
      deck,
      openingHand,
      sequence,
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
}
