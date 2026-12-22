include "DealOutcomes.dfy"
include "ExactFractions.dfy"
include "CardCatalog.dfy"
include "OpeningHandSeeding.dfy"

module DealAnalysis {
  import opened Decks
  import opened Combinatorics
  import opened TurnEngine
  import opened DealOutcomes
  import opened ExactFractions
  import opened DrawFrontier
  import opened OpeningHandWeights
  import opened OpeningHandSeeding
  import Lookahead
  import Progress
  import WeightedMapProofs

  datatype OutcomeCounts = OutcomeCounts(
    turnCounts: seq<nat>,
    exhausted: nat,
    processed: nat
  )

  // Each bucket's probability is its numerator divided by denominator.
  // The final bucket is the exhausted outcome.
  datatype OutcomeProbabilities = OutcomeProbabilities(
    turnNumerators: seq<nat>,
    exhaustedNumerator: nat,
    denominator: PositiveNat
  )

  ghost function OutcomeValue(distribution: OutcomeCounts, outcome: Outcome): nat
  {
    match outcome
    case Win(turn) => if turn < |distribution.turnCounts| then distribution.turnCounts[turn] else 0
    case Exhausted => distribution.exhausted
  }

  // Allocate zeroed outcome buckets indexed from turn zero through maxTurn, inclusive.
  method EmptyOutcomeCounts(maxTurn: nat)
      returns (distribution: OutcomeCounts)
    ensures |distribution.turnCounts| == maxTurn + 1
    ensures distribution.exhausted == 0
    ensures distribution.processed == 0
    ensures forall outcome: Outcome :: OutcomeValue(distribution,outcome) == 0
    ensures IsNormalized(distribution)
  {
    distribution := OutcomeCounts(Decks.ZeroCounts(maxTurn + 1), 0, 0);
    Decks.AllZeroSum(distribution.turnCounts, 0);
    Decks.SumCountsDecompose(distribution.turnCounts, |distribution.turnCounts|);
  }

  // Add the deal weight to one outcome bucket and the processed total.
  method AddWeightedOutcome(
      distribution: OutcomeCounts,
      outcome: Outcome,
      weight: nat
    ) returns (updated: OutcomeCounts)
    requires outcome.Win? ==> outcome.turn < |distribution.turnCounts|
    requires IsNormalized(distribution)
    ensures |updated.turnCounts| == |distribution.turnCounts|
    ensures updated.processed == distribution.processed + weight
    ensures outcome.Exhausted? ==> updated.exhausted == distribution.exhausted + weight
    ensures outcome.Exhausted? ==> updated.turnCounts == distribution.turnCounts
    ensures forall bucket: Outcome :: OutcomeValue(updated,bucket) == OutcomeValue(distribution,bucket)+(if bucket == outcome then weight else 0)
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

    updated := OutcomeCounts(counts, exhausted, distribution.processed + weight);
  }

  // Advance through turn layers until no unfinished state remains.
  // The completed mass plus the mass of all completions of pending prefixes stays constant.
  method {:isolate_assertions} ResolveFrontiers(first: Frontier, cards: seq<CardBehavior>, factorials: seq<nat>,
                          maximumTurn: nat, lookahead: nat, progress: Progress.AnalysisProgress?)
      returns (distribution: OutcomeCounts)
    requires first.Valid() && first.cardCount == |cards|
    requires first.remaining < |factorials| && FactorialTableIsExact(factorials)
    requires first.turn + first.remaining <= maximumTurn
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures IsNormalized(distribution)
    modifies first.table
    ensures |distribution.turnCounts| == maximumTurn + 1
    ensures distribution.processed == old(first.Total()) * Factorial(first.remaining)
    ensures forall outcome: Outcome :: (OutcomeValue(distribution,outcome) ==
      WeightedMapProofs.Value(old(first.table.entries),OutcomeMeasure(cards,lookahead,outcome)))
  {
    ghost var expected := first.Total() * Factorial(first.remaining);
    distribution := EmptyOutcomeCounts(maximumTurn);
    var current := first;
    while !current.Empty()
      decreases if current.Empty() then 0 else current.remaining + 1
      invariant IsNormalized(distribution) && |distribution.turnCounts| == maximumTurn + 1
      invariant current.Valid() && current.cardCount == |cards|
      invariant current == first || (fresh(current) && fresh(current.table))
      invariant current.remaining < |factorials|
      invariant !current.Empty() ==> current.turn + current.remaining <= maximumTurn
      invariant distribution.processed + current.Total() * Factorial(current.remaining) == expected
      invariant forall outcome: Outcome :: (OutcomeValue(distribution,outcome) + WeightedMapProofs.Value(current.table.entries,OutcomeMeasure(cards,lookahead,outcome)) ==
        WeightedMapProofs.Value(old(first.table.entries),OutcomeMeasure(cards,lookahead,outcome)))
    {
      ghost var prior := distribution;
      var next, wins, exhausted := AdvanceFrontier(current, cards, factorials, lookahead, progress);
      if wins > 0 {
        distribution := AddWeightedOutcome(distribution, Win(current.turn), wins);
      }
      if exhausted > 0 {
        distribution := AddWeightedOutcome(distribution, Exhausted, exhausted);
      }
      forall outcome: Outcome
        ensures OutcomeValue(distribution,outcome)+WeightedMapProofs.Value(next.table.entries,OutcomeMeasure(cards,lookahead,outcome)) ==
          WeightedMapProofs.Value(old(first.table.entries),OutcomeMeasure(cards,lookahead,outcome))
      {
        assert OutcomeValue(distribution,outcome) == OutcomeValue(prior,outcome)+TerminalCredit(current.turn,wins,exhausted,outcome);
      }
      current := next;
    }
    assert current.table.entries == map[];
    forall outcome: Outcome
      ensures OutcomeValue(distribution,outcome)==WeightedMapProofs.Value(old(first.table.entries),OutcomeMeasure(cards,lookahead,outcome))
    { WeightedMapProofs.Empty(OutcomeMeasure(cards,lookahead,outcome)); }
  }

  // Check that win and exhaustion counts account for every processed deal.
  predicate IsNormalized(distribution: OutcomeCounts)
  {
    distribution.exhausted +
      Decks.SumPrefix(distribution.turnCounts, |distribution.turnCounts|) ==
        distribution.processed
  }

  // Show how adding a weight to one turn changes prefixes that include that turn.
  lemma PrefixAfterAdd(counts: seq<nat>, turn: nat, amount: nat, length: nat)
    requires turn < |counts|
    requires length <= |counts|
    ensures Decks.SumPrefix(counts[turn := counts[turn] + amount], length) ==
      Decks.SumPrefix(counts, length) + (if turn < length then amount else 0)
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
  method BucketsSumToProcessed(distribution: OutcomeCounts)
      returns (buckets: nat)
    requires IsNormalized(distribution)
    ensures buckets == distribution.exhausted +
      Decks.SumPrefix(distribution.turnCounts, |distribution.turnCounts|)
    ensures buckets == distribution.processed
  {
    buckets := distribution.exhausted + Decks.SumPrefix(distribution.turnCounts, |distribution.turnCounts|);
  }

  // Expose the counts as exact probabilities with a shared positive denominator.
  method NormalizeOutcomeCounts(distribution: OutcomeCounts)
      returns (probabilities: OutcomeProbabilities)
    requires IsNormalized(distribution)
    requires distribution.processed > 0
    ensures probabilities.turnNumerators == distribution.turnCounts
    ensures probabilities.exhaustedNumerator == distribution.exhausted
    ensures probabilities.denominator == distribution.processed
    ensures probabilities.exhaustedNumerator +
      Decks.SumPrefix(probabilities.turnNumerators, |probabilities.turnNumerators|) ==
        probabilities.denominator
  {
    var denominator := ToPositive(distribution.processed);
    probabilities := OutcomeProbabilities(
      distribution.turnCounts,
      distribution.exhausted,
      denominator
    );
  }

  // Read a win bucket by turn index, with the index after the last win bucket denoting exhaustion.
  method ProbabilityForBucket(
      probabilities: OutcomeProbabilities,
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

  // Evaluate each outcome directly from the reference recurrence. This executable
  // oracle uses neither a frontier nor native maps or parallel scheduling.
  method {:isolate_assertions} AnalyzeAllPossibleDealsReference(deck: Deck, requestedOpening: nat,
      life: nat, cards: seq<CardBehavior>, lookahead: nat) returns (distribution: OutcomeCounts)
    requires |deck.counts| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures |distribution.turnCounts| == DeckSize(deck) + 2
    ensures distribution.processed == Binomial(DeckSize(deck), OpeningDraw(deck, requestedOpening)) *
      Factorial(DeckSize(deck) - OpeningDraw(deck, requestedOpening))
    ensures forall outcome: Outcome | outcome.Exhausted? || outcome.turn < |distribution.turnCounts| ::
      (OutcomeValue(distribution,outcome) == OpeningValue(deck,OpeningDraw(deck,requestedOpening),life,cards,0,OpeningDraw(deck,requestedOpening),ZeroCounts(|deck.counts|),lookahead,outcome))
  {
    var draw := OpeningDraw(deck,requestedOpening);
    var hand := ZeroCounts(|cards|);
    AllZeroSum(hand,0);
    var turns := seq(DeckSize(deck)+2, i requires 0 <= i < DeckSize(deck)+2 =>
      OpeningValue(deck,draw,life,cards,0,draw,hand,lookahead,Win(i)));
    var exhausted := OpeningValue(deck,draw,life,cards,0,draw,hand,lookahead,Exhausted);
    distribution := OutcomeCounts(turns,exhausted,Binomial(DeckSize(deck),draw)*Factorial(DeckSize(deck)-draw));
  }

  // Analyze all physical opening subsets and all orders of the remaining cards.
  // Seed one shared turn-one layer, then resolve it into exact win and exhaustion counts.
  method {:isolate_assertions} AnalyzeAllPossibleDeals(
      deck: Deck, requestedOpening: nat, life: nat, cards: seq<CardBehavior>, lookahead: nat := Lookahead.DefaultHorizon)
      returns (distribution: OutcomeCounts)
    requires |deck.counts| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures IsNormalized(distribution)
    ensures |distribution.turnCounts| == DeckSize(deck) + 2
    ensures distribution.processed > 0
    ensures distribution.processed ==
      Binomial(DeckSize(deck), OpeningDraw(deck, requestedOpening)) *
      Factorial(DeckSize(deck) - OpeningDraw(deck, requestedOpening))
    ensures forall outcome: Outcome :: (OutcomeValue(distribution,outcome) ==
      OpeningValue(deck,OpeningDraw(deck,requestedOpening),life,cards,0,OpeningDraw(deck,requestedOpening),ZeroCounts(|deck.counts|),lookahead,outcome))
  {
    distribution := AnalyzeAllPossibleDealsWithProgress(deck, requestedOpening, life, cards, lookahead, null);
  }

  // Analyze the same exact single-deck deals while reporting progress.
  method {:isolate_assertions} AnalyzeAllPossibleDealsWithProgress(
      deck: Deck, requestedOpening: nat, life: nat, cards: seq<CardBehavior>, lookahead: nat,
      progress: Progress.AnalysisProgress?) returns (distribution: OutcomeCounts)
    requires |deck.counts| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures IsNormalized(distribution)
    ensures |distribution.turnCounts| == DeckSize(deck) + 2
    ensures distribution.processed > 0
    ensures distribution.processed ==
      Binomial(DeckSize(deck), OpeningDraw(deck, requestedOpening)) *
      Factorial(DeckSize(deck) - OpeningDraw(deck, requestedOpening))
    ensures forall outcome: Outcome :: (OutcomeValue(distribution,outcome) ==
      OpeningValue(deck,OpeningDraw(deck,requestedOpening),life,cards,0,OpeningDraw(deck,requestedOpening),ZeroCounts(|deck.counts|),lookahead,outcome))
  {
    var maximumTurn := DeckSize(deck) + 1;
    var drawCount := OpeningDraw(deck, requestedOpening);
    var remainingCount := DeckSize(deck) - drawCount;
    var factorials := BuildFactorialTable(remainingCount);
    var binomials := BuildBinomialTable(DeckSize(deck), drawCount);
    if progress != null {
      BinomialTableAt(binomials, drawCount, DeckSize(deck), drawCount);
      progress.Start(Progress.WeightedDeals(binomials[DeckSize(deck)][drawCount], factorials[remainingCount]));
    }
    var initialHand := Decks.ZeroCounts(|deck.counts|);
    AllZeroSum(initialHand, 0);
    var first := new Frontier(1, remainingCount, |cards|);
    AnalyzeHandTypes(deck, drawCount, life, cards, binomials, 0, drawCount, initialHand, 1, first, lookahead);
    forall outcome: Outcome
      ensures WeightedMapProofs.Value(first.table.entries,OutcomeMeasure(cards,lookahead,outcome)) ==
        OpeningValue(deck,drawCount,life,cards,0,drawCount,initialHand,lookahead,outcome)
    {
      WeightedMapProofs.Empty(OutcomeMeasure(cards,lookahead,outcome));
    }

    assert first.Total() == VectorWeight(deck.counts, 0, drawCount);
    ghost var openingWeight := first.Total();
    distribution := ResolveFrontiers(first, cards, factorials, maximumTurn, lookahead, progress);
    calc {
      distribution.processed;
    == openingWeight * Factorial(remainingCount);
    == { VectorWeightIsChoose(deck.counts, 0, drawCount); }
      ChooseOrZero(DeckSize(deck), drawCount) * Factorial(remainingCount);
    == Binomial(DeckSize(deck), drawCount) * Factorial(remainingCount);
    }
    BinomialPositive(DeckSize(deck), drawCount);
  }


}
