include "OutcomeDistribution.dfy"
include "Probability.dfy"

module AggregationKernel {
  import opened DeckKernel
  import opened CombinatoricsKernel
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

  function HandTypeWeight(mountains: nat, bolts: nat, drawCount: nat, mountainHand: nat): nat
  {
    if mountainHand <= drawCount then
      ChooseOrZero(mountains, mountainHand) *
        ChooseOrZero(bolts, drawCount - mountainHand)
    else 0
  }

  function HandTypeWeightRange(
      mountains: nat,
      bolts: nat,
      drawCount: nat,
      start: nat,
      end: nat
    ): nat
    requires start <= end
    decreases end - start
  {
    if start == end then 0 else
      HandTypeWeight(mountains, bolts, drawCount, start) +
        HandTypeWeightRange(mountains, bolts, drawCount, start + 1, end)
  }

  lemma HandTypeRangeAppend(mountains: nat, bolts: nat, drawCount: nat, start: nat, end: nat)
    requires start <= end
    ensures HandTypeWeightRange(mountains, bolts, drawCount, start, end + 1) ==
      HandTypeWeightRange(mountains, bolts, drawCount, start, end) +
        HandTypeWeight(mountains, bolts, drawCount, end)
    decreases end - start
  {
    if start < end {
      HandTypeRangeAppend(mountains, bolts, drawCount, start + 1, end);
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

  lemma HandTypeWeightPascal(mountains: nat, bolts: nat, drawCount: nat, mountainHand: nat)
    requires mountains > 0
    ensures HandTypeWeight(mountains, bolts, drawCount, mountainHand) ==
      HandTypeWeight(mountains - 1, bolts, drawCount, mountainHand) +
      (if mountainHand == 0 || drawCount == 0 then 0 else
        HandTypeWeight(mountains - 1, bolts, drawCount - 1, mountainHand - 1))
  {
    if mountainHand <= drawCount {
      ChooseOrZeroPascal(mountains, mountainHand);
      if mountainHand == 0 || drawCount == 0 {
        assert mountainHand == 0;
        assert ChooseOrZero(mountains, 0) == ChooseOrZero(mountains - 1, 0);
      } else {
        assert mountainHand > 0 && drawCount > 0;
        assert drawCount - mountainHand == (drawCount - 1) - (mountainHand - 1);
      }
    } else if drawCount == 0 {
      assert HandTypeWeight(mountains, bolts, drawCount, mountainHand) == 0;
      assert HandTypeWeight(mountains - 1, bolts, drawCount, mountainHand) == 0;
    } else {
      assert HandTypeWeight(mountains - 1, bolts, drawCount, mountainHand) == 0;
      assert HandTypeWeight(mountains - 1, bolts, drawCount - 1, mountainHand - 1) == 0;
    }
  }

  lemma HandTypeRangePascal(mountains: nat, bolts: nat, drawCount: nat, start: nat)
    requires mountains > 0
    requires start <= mountains + 1
    ensures HandTypeWeightRange(mountains, bolts, drawCount, start, mountains + 1) ==
      HandTypeWeightRange(mountains - 1, bolts, drawCount, start, mountains + 1) +
      (if drawCount == 0 then 0 else
        HandTypeWeightRange(
          mountains - 1,
          bolts,
          drawCount - 1,
          if start == 0 then 0 else start - 1,
          mountains + 1
        ))
    decreases mountains + 1 - start
  {
    if start <= mountains {
      HandTypeWeightPascal(mountains, bolts, drawCount, start);
      HandTypeRangePascal(mountains, bolts, drawCount, start + 1);
    }
  }

  lemma Vandermonde(mountains: nat, bolts: nat, drawCount: nat)
    ensures HandTypeWeightRange(mountains, bolts, drawCount, 0, mountains + 1) ==
      ChooseOrZero(mountains + bolts, drawCount)
    decreases mountains
  {
    if mountains == 0 {
      assert HandTypeWeightRange(0, bolts, drawCount, 0, 1) ==
        HandTypeWeight(0, bolts, drawCount, 0);
      assert HandTypeWeight(0, bolts, drawCount, 0) == ChooseOrZero(bolts, drawCount);
    } else {
      HandTypeRangePascal(mountains, bolts, drawCount, 0);
      Vandermonde(mountains - 1, bolts, drawCount);
      assert HandTypeWeight(mountains - 1, bolts, drawCount, mountains) == 0;
      HandTypeRangeAppend(mountains - 1, bolts, drawCount, 0, mountains);
      assert HandTypeWeightRange(mountains - 1, bolts, drawCount, 0, mountains + 1) ==
        HandTypeWeightRange(mountains - 1, bolts, drawCount, 0, mountains);
      if drawCount > 0 {
        Vandermonde(mountains - 1, bolts, drawCount - 1);
        assert HandTypeWeight(mountains - 1, bolts, drawCount - 1, mountains) == 0;
        HandTypeRangeAppend(mountains - 1, bolts, drawCount - 1, 0, mountains);
        assert HandTypeWeightRange(mountains - 1, bolts, drawCount - 1, 0, mountains + 1) ==
          HandTypeWeightRange(mountains - 1, bolts, drawCount - 1, 0, mountains);
      }
      ChooseOrZeroPascal(mountains + bolts, drawCount);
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

  method AnalyzeAllPossibleDeals(deck: Deck, requestedOpening: nat, life: nat)
      returns (distribution: AggregatedDistribution)
    requires |deck.counts| == CardCount
    ensures IsNormalized(distribution)
  {
    var maximumTurn := DeckSize(deck) + 1;
    var hands := StartingHands(deck, requestedOpening);
    distribution := EmptyAggregatedDistribution(maximumTurn);

    var handIndex: nat := 0;
    while handIndex < |hands|
      decreases |hands| - handIndex
      invariant handIndex <= |hands|
      invariant IsNormalized(distribution)
      invariant |distribution.turnCounts| == maximumTurn + 1
    {
      var hand := hands[handIndex];
      assert |hand.counts| == CardCount;
      assert forall i | 0 <= i < CardCount :: hand.counts[i] <= deck.counts[i];
      var remaining := RemoveOpeningHand(deck, hand);
      var handWeight :=
        Binomial(deck.counts[0], hand.counts[0]) *
        Binomial(deck.counts[1], hand.counts[1]);
      var drawOrderWeight := Factorial(remaining.counts[0]) * Factorial(remaining.counts[1]);
      BinomialPositive(deck.counts[0], hand.counts[0]);
      BinomialPositive(deck.counts[1], hand.counts[1]);
      FactorialPositive(remaining.counts[0]);
      FactorialPositive(remaining.counts[1]);
      assert handWeight > 0;
      assert drawOrderWeight > 0;
      var sequences := EnumerateDrawSequences(remaining, []);

      var sequenceIndex: nat := 0;
      while sequenceIndex < |sequences|
        decreases |sequences| - sequenceIndex
        invariant sequenceIndex <= |sequences|
        invariant IsNormalized(distribution)
        invariant |distribution.turnCounts| == maximumTurn + 1
      {
        var outcome, finalDeck, finalState := RunDrawSequence(
          deck,
          hand,
          sequences[sequenceIndex].cards,
          life
        );
        var weight := handWeight * drawOrderWeight;
        assert weight > 0;
        assert |sequences[sequenceIndex].cards| <= DeckSize(remaining);
        assert DeckSize(remaining) <= DeckSize(deck);

        match outcome {
          case Win(turn) =>
            assert turn <= |sequences[sequenceIndex].cards| + 1;
            assert turn <= DeckSize(deck) + 1;
            assert maximumTurn == DeckSize(deck) + 1;
            assert |distribution.turnCounts| == maximumTurn + 1;
            assert turn < DeckSize(deck) + 2;
            assert turn < |distribution.turnCounts|;
            distribution := AddWeightedAggregatedOutcome(distribution, outcome, weight);
          case Exhausted =>
            distribution := AddWeightedAggregatedOutcome(distribution, outcome, weight);
        }

        sequenceIndex := sequenceIndex + 1;
      }

      handIndex := handIndex + 1;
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

  method SmallDeckWeightingExample()
  {
    var deck := Deck([2, 1]);
    var openingMountainMultiplicity := Binomial(2, 1) * Binomial(1, 0);
    var openingBoltMultiplicity := Binomial(2, 0) * Binomial(1, 1);
    var mixedDrawOrderMultiplicity := Factorial(1) * Factorial(1);
    var mountainDrawOrderMultiplicity := Factorial(2) * Factorial(0);
    assert openingMountainMultiplicity == 2;
    assert openingBoltMultiplicity == 1;
    assert mixedDrawOrderMultiplicity == 1;
    assert mountainDrawOrderMultiplicity == 2;

    var distribution := EmptyAggregatedDistribution(DeckSize(deck) + 1);
    distribution := AddWeightedAggregatedOutcome(
      distribution, Exhausted, openingMountainMultiplicity * mixedDrawOrderMultiplicity
    );
    distribution := AddWeightedAggregatedOutcome(
      distribution, Exhausted, openingMountainMultiplicity * mixedDrawOrderMultiplicity
    );
    distribution := AddWeightedAggregatedOutcome(
      distribution, Exhausted, openingBoltMultiplicity * mountainDrawOrderMultiplicity
    );

    assert distribution.processed == Binomial(3, 1) * Factorial(2);
    assert distribution.processed == 6;
    assert distribution.exhausted == 6;
  }

}
