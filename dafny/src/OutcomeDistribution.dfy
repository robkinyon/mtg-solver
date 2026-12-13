include "GameSimulation.dfy"

module OutcomeDistributionKernel {
  import opened DeckKernel
  import opened GoldfishTurnKernel
  import opened OpeningTurnKernel
  import opened GameSimulationKernel

  datatype Distribution = Distribution(turnCounts: seq<nat>, exhausted: nat)

  method EmptyDistribution(maxTurn: nat)
      returns (distribution: Distribution)
    ensures |distribution.turnCounts| == maxTurn + 1
    ensures distribution.exhausted == 0
    ensures forall turn | 0 <= turn <= maxTurn :: distribution.turnCounts[turn] == 0
  {
    var turnCounts: seq<nat> := [];
    var turn: nat := 0;

    while turn <= maxTurn
      invariant turn <= maxTurn + 1
      invariant |turnCounts| == turn
      invariant forall index | 0 <= index < turn :: turnCounts[index] == 0
    {
      turnCounts := turnCounts + [0];
      turn := turn + 1;
    }

    distribution := Distribution(turnCounts, 0);
  }

  method AddOutcome(distribution: Distribution, outcome: Outcome)
      returns (updated: Distribution)
    requires outcome.Win? ==> outcome.turn < |distribution.turnCounts|
    ensures |updated.turnCounts| == |distribution.turnCounts|
    ensures outcome.Exhausted? ==>
      updated.exhausted == distribution.exhausted + 1
    ensures outcome.Exhausted? ==>
      updated.turnCounts == distribution.turnCounts
    ensures outcome.Win? ==>
      updated.exhausted == distribution.exhausted
    ensures outcome.Win? ==>
      updated.turnCounts[outcome.turn] == distribution.turnCounts[outcome.turn] + 1
    ensures outcome.Win? ==>
      forall turn | 0 <= turn < |distribution.turnCounts| && turn != outcome.turn ::
        updated.turnCounts[turn] == distribution.turnCounts[turn]
  {
    match outcome {
      case Exhausted =>
        updated := Distribution(distribution.turnCounts, distribution.exhausted + 1);
      case Win(turn) =>
        var counts := distribution.turnCounts;
        counts := counts[turn := counts[turn] + 1];
        updated := Distribution(counts, distribution.exhausted);
    }
  }

  method AddFixedSequence(
      distribution: Distribution,
      deck: Deck,
      openingHand: Hand,
      sequence: seq<Card>,
      cards: seq<CardBehavior>,
      life: nat
    ) returns (updated: Distribution)
    requires |openingHand.counts| == |deck.counts|
    requires |cards| == |deck.counts|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires forall i | 0 <= i < |sequence| :: sequence[i] < |cards|
    requires forall i | 0 <= i < |deck.counts| ::
      openingHand.counts[i] <= deck.counts[i]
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
          updated := AddOutcome(distribution, outcome);
        } else {
          updated := distribution;
        }
      case Exhausted =>
        updated := AddOutcome(distribution, outcome);
    }
  }

  method OutcomeDistributionTest()
  {
    var distribution := EmptyDistribution(3);
    distribution := AddOutcome(distribution, Win(2));
    distribution := AddOutcome(distribution, Exhausted);

    assert |distribution.turnCounts| == 4;
    assert distribution.turnCounts[2] == 1;
    assert distribution.exhausted == 1;
  }
}
