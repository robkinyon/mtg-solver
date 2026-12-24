include "DealOutcomes.dfy"
include "ExactFractions.dfy"
include "CardCatalog.dfy"
include "GoldfishGame.dfy"
include "Openings.dfy"
include "OpeningTurn.dfy"

module DealAnalysis {
  import opened Decks
  import opened Combinatorics
  import opened TurnEngine
  import opened DealOutcomes
  import opened ExactFractions
  import opened Openings
  import opened OpeningTurn
  import opened Weighted
  import opened GoldfishGame
  import GoldfishSolver
  import NativeMap
  import Lookahead
  import Progress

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

  // Value one outcome's completions as one and every other as zero.
  function Only(outcome: Outcome, lastTurn: nat): nat -> nat
  {
    (index: nat) => if (if index == lastTurn + 1 then Exhausted else Win(index)) == outcome then 1 else 0
  }

  // The state after turn one for a dealt opening.
  function Join(r: Rules, life: nat): Opening --> State
  {
    (opening: Opening) requires |opening.hand| == |r.cards| =>
      State(OpeningState(opening.hand, opening.library, r.cards, r.strategy, life, r.lookahead), opening.library.counts)
  }

  ghost function GoldfishRules(deck: Deck, requestedOpening: nat,
      cards: seq<EngineCard>, strategy: Strategy, lookahead: nat): Rules
  {
    Rules(cards, strategy, lookahead, DeckSize(deck) + 1,
      Factorials(DeckSize(deck) - OpeningDraw(deck, requestedOpening)))
  }

  // Every opening, weighted, with the reference recurrence for one outcome.
  ghost function OpeningValue(deck: Deck, requestedOpening: nat, life: nat, cards: seq<EngineCard>,
      strategy: Strategy, lookahead: nat, outcome: Outcome): nat
  {
    var r := GoldfishRules(deck, requestedOpening, cards, strategy, lookahead);
    Sum(Openings.Reference(deck, requestedOpening),
      GoldfishSolver.Composed(Join(r, life), GoldfishSolver.Measure(r, Only(outcome, r.lastTurn))))
  }

  ghost function DeckMass(deck: Deck, requestedOpening: nat): nat
  {
    Binomial(DeckSize(deck), OpeningDraw(deck, requestedOpening)) *
      Factorial(DeckSize(deck) - OpeningDraw(deck, requestedOpening))
  }

  lemma ValidOpenings(r: Rules, deck: Deck, requestedOpening: nat, openers: seq<(nat, Opening)>, life: nat)
    requires |deck.counts| == |r.cards|
    requires r == GoldfishRules(deck, requestedOpening, r.cards, r.strategy, r.lookahead)
    requires forall p <- openers :: Fits(deck, OpeningDraw(deck, requestedOpening), p.1)
    ensures forall p <- openers :: (Join(r, life).requires(p.1) && Valid(r, Join(r, life)(p.1)) &&
      Rank(r, Join(r, life)(p.1)) == DeckSize(deck) - OpeningDraw(deck, requestedOpening))
  {}

  // Count each bucket with the reference recurrence. This executable oracle uses
  // no merging, native maps or parallel scheduling.
  method AnalyzeAllPossibleDealsReference(deck: Deck, requestedOpening: nat,
      life: nat, cards: seq<EngineCard>, strategy: Strategy, lookahead: nat) returns (distribution: OutcomeCounts)
    requires |deck.counts| == |cards|
    ensures |distribution.turnCounts| == DeckSize(deck) + 2
    ensures distribution.processed == DeckMass(deck, requestedOpening)
    ensures forall outcome: Outcome | outcome.Exhausted? || outcome.turn < |distribution.turnCounts| ::
      OutcomeValue(distribution,outcome) == OpeningValue(deck,requestedOpening,life,cards,strategy,lookahead,outcome)
  {
    var openers, mass := Openings.Enumerate(deck, requestedOpening);
    var remaining := DeckSize(deck) - OpeningDraw(deck, requestedOpening);
    var r := Rules(cards, strategy, lookahead, DeckSize(deck) + 1, Factorials(remaining));
    assert r == GoldfishRules(deck, requestedOpening, cards, strategy, lookahead);
    ValidOpenings(r, deck, requestedOpening, openers, life);
    var turns: seq<nat> := [];
    for i := 0 to DeckSize(deck) + 2
      invariant |turns| == i
      invariant forall j | 0 <= j < i ::
        turns[j] == OpeningValue(deck,requestedOpening,life,cards,strategy,lookahead,Win(j))
    {
      var count := GoldfishSolver.Unmerged(r, openers, Join(r, life), Only(Win(i), r.lastTurn));
      assert count == OpeningValue(deck,requestedOpening,life,cards,strategy,lookahead,Win(i));
      turns := turns + [count];
    }
    var exhausted := GoldfishSolver.Unmerged(r, openers, Join(r, life), Only(Exhausted, r.lastTurn));
    assert exhausted == OpeningValue(deck,requestedOpening,life,cards,strategy,lookahead,Exhausted);
    distribution := OutcomeCounts(turns, exhausted, mass * r.factorials[remaining]);
  }

  // Analyze all physical opening subsets and all orders of the remaining cards.
  method AnalyzeAllPossibleDeals(
      deck: Deck, requestedOpening: nat, life: nat, cards: seq<EngineCard>, strategy: Strategy, lookahead: nat := Lookahead.DefaultHorizon)
      returns (distribution: OutcomeCounts)
    requires |deck.counts| == |cards|
    ensures IsNormalized(distribution)
    ensures |distribution.turnCounts| == DeckSize(deck) + 2
    ensures distribution.processed > 0
    ensures distribution.processed == DeckMass(deck, requestedOpening)
    ensures forall outcome: Outcome :: (OutcomeValue(distribution,outcome) ==
      OpeningValue(deck,requestedOpening,life,cards,strategy,lookahead,outcome))
  {
    distribution := AnalyzeAllPossibleDealsWithProgress(deck, requestedOpening, life, cards, strategy, lookahead, null);
  }

  // Seed one turn-one layer and resolve it into exact win and exhaustion counts,
  // reporting progress.
  method {:isolate_assertions} AnalyzeAllPossibleDealsWithProgress(
      deck: Deck, requestedOpening: nat, life: nat, cards: seq<EngineCard>, strategy: Strategy, lookahead: nat,
      progress: Progress.AnalysisProgress?) returns (distribution: OutcomeCounts)
    requires |deck.counts| == |cards|
    ensures IsNormalized(distribution)
    ensures |distribution.turnCounts| == DeckSize(deck) + 2
    ensures distribution.processed > 0
    ensures distribution.processed == DeckMass(deck, requestedOpening)
    ensures forall outcome: Outcome :: (OutcomeValue(distribution,outcome) ==
      OpeningValue(deck,requestedOpening,life,cards,strategy,lookahead,outcome))
  {
    var openers, mass := Openings.Enumerate(deck, requestedOpening);
    var remaining := DeckSize(deck) - OpeningDraw(deck, requestedOpening);
    var lastTurn := DeckSize(deck) + 1;
    var r := Rules(cards, strategy, lookahead, lastTurn, Factorials(remaining));
    if progress != null {
      progress.Start(mass * r.factorials[remaining]);
    }
    var join := Join(r, life);
    ValidOpenings(r, deck, requestedOpening, openers, life);
    var table := new NativeMap.WeightMap<State>();
    GoldfishSolver.Seed(r, table, 1, openers, join, remaining + 1);
    forall m: State -> nat
      ensures MapSum(table.entries, m) == Sum(openers, GoldfishSolver.Composed(join, m))
    {
      Empty(m);
    }
    var tally := GoldfishSolver.Solve(r, table, remaining + 1, progress, Progress.SingleDeck);
    distribution := OutcomeCounts(tally[..lastTurn + 1], tally[lastTurn + 1], Decks.SumCounts(tally, 0));

    var each := Factorial(remaining);
    forall p <- openers
      ensures GoldfishSolver.Composed(join, GoldfishSolver.Mass(r))(p.1) == each
    {}
    SumConstant(openers, GoldfishSolver.Composed(join, GoldfishSolver.Mass(r)), each);
    assert distribution.processed == DeckMass(deck, requestedOpening);
    BinomialPositive(DeckSize(deck), OpeningDraw(deck, requestedOpening));
    Decks.SumCountsDecompose(tally, lastTurn + 1);
    assert Decks.SumCounts(tally, lastTurn + 2) == 0;
    Decks.EqualPrefixSum(tally, distribution.turnCounts, lastTurn + 1);

    forall outcome: Outcome
      ensures OutcomeValue(distribution,outcome) ==
        OpeningValue(deck,requestedOpening,life,cards,strategy,lookahead,outcome)
    {
      var index := if outcome.Exhausted? then lastTurn + 1
        else if outcome.turn <= lastTurn then outcome.turn else lastTurn + 2;
      TallyOnly(tally, index, Only(outcome, lastTurn));
    }
  }
}
