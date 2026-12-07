include "Deck.dfy"
include "GoldfishTurn.dfy"
include "OpeningTurn.dfy"

module MountainBoltSimulationKernel {
  import opened DeckKernel
  import opened GoldfishTurnKernel
  import opened OpeningTurnKernel

  datatype Outcome = Win(turn: nat) | Exhausted

  method RunDrawSequence(
      deck: Deck,
      openingHand: Hand,
      sequence: seq<Card>,
      life: nat
    ) returns (outcome: Outcome, remaining: Deck, finalState: State)
    requires |deck.counts| == CardCount
    requires |openingHand.counts| == CardCount
    requires forall i | 0 <= i < CardCount ::
      openingHand.counts[i] <= deck.counts[i]
    ensures |remaining.counts| == CardCount
    ensures outcome.Win? ==> outcome.turn <= |sequence| + 1
  {
    var afterOpeningRemaining := RemoveOpeningHand(deck, openingHand);

    var initial := State(
      openingHand.counts[0],
      openingHand.counts[1],
      0,
      0,
      life,
      0
    );

    var afterBeginning := BeginTurn(initial);
    var gameState := CastAllBolts(afterBeginning);
    remaining := afterOpeningRemaining;

    if gameState.life == 0 {
      outcome := Win(gameState.turn);
      finalState := gameState;
      assert outcome.turn <= |sequence| + 1;
      return;
    }

    var index: nat := 0;
    while index < |sequence|
      decreases |sequence| - index
      invariant index <= |sequence|
      invariant |remaining.counts| == CardCount
      invariant gameState.turn <= index + 1
    {
      var card := sequence[index];
      var remainingAfterDraw, drew := DrawCard(remaining, card);

      if drew {
        remaining := remainingAfterDraw;
        var handMountains := gameState.handMountains;
        var handBolts := gameState.handBolts;

        match card {
          case Mountain => handMountains := handMountains + 1;
          case Bolt => handBolts := handBolts + 1;
        }

        gameState := RunTurn(State(
          handMountains,
          handBolts,
          gameState.mountains,
          0,
          gameState.life,
          gameState.turn
        ));

        if gameState.life == 0 {
          outcome := Win(gameState.turn);
          finalState := gameState;
          assert index < |sequence|;
          assert outcome.turn <= index + 2;
          assert outcome.turn <= |sequence| + 1;
          return;
        }
      }

      index := index + 1;
    }

    outcome := Exhausted;
    finalState := gameState;
  }

  method FixedSequenceTest()
  {
    var deck := Deck([2, 1]);
    var hand := Hand([1, 1]);

    var outcome, remaining, finalState := RunDrawSequence(
      deck,
      hand,
      [Mountain],
      7
    );

    assert |remaining.counts| == CardCount;
  }
}
