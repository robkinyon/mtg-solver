include "Deck.dfy"
include "GoldfishTurn.dfy"
include "OpeningTurn.dfy"

module GameSimulationKernel {
  import opened DeckKernel
  import opened GoldfishTurnKernel
  import opened OpeningTurnKernel

  datatype Outcome = Win(turn: nat) | Exhausted

  method RunDrawSequence(
      deck: Deck,
      openingHand: Hand,
      sequence: seq<Card>,
      cards: seq<CardBehavior>,
      life: nat
    ) returns (outcome: Outcome, remaining: Deck, finalState: State)
    requires |openingHand.counts| == |deck.counts|
    requires |cards| == |deck.counts|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |openingHand.counts|
    requires forall i | 0 <= i < |sequence| :: sequence[i] < |cards|
    requires forall i | 0 <= i < |deck.counts| ::
      openingHand.counts[i] <= deck.counts[i]
    ensures |remaining.counts| == |deck.counts|
    ensures outcome.Win? ==> outcome.turn <= |sequence| + 1
  {
    var afterOpeningRemaining := RemoveOpeningHand(deck, openingHand);
    var initial := State(
      openingHand.counts,
      GoldfishTurnKernel.ZeroCounts(|cards|),
      0,
      life,
      0,
      0,
      SpellPhase
    );

    var afterBeginning := BeginTurn(initial, cards);
    var gameState := ResolveCurrentPhase(afterBeginning, cards);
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
      invariant |remaining.counts| == |deck.counts|
      invariant gameState.turn <= index + 1
      invariant |gameState.hand| == |cards| && |gameState.permanents| == |cards|
    {
      var card := sequence[index];
      assert card < |cards|;
      assert |remaining.counts| == |deck.counts|;
      assert |cards| == |deck.counts|;
      assert card < |remaining.counts|;
      var remainingAfterDraw, drew := DrawCard(remaining, card);

      if drew {
        remaining := remainingAfterDraw;
        gameState := AddDrawnCardToHand(gameState, cards, card);

        var previousTurn := gameState.turn;
        gameState := RunTurn(State(
          gameState.hand,
          gameState.permanents,
          gameState.mana,
          gameState.life,
          gameState.turn,
          gameState.landPlaysThisTurn,
          gameState.phase
        ), cards);
        assert gameState.turn == previousTurn + 1;
        assert previousTurn <= index + 1;
        assert gameState.turn <= index + 2;

        if gameState.life == 0 {
          outcome := Win(gameState.turn);
          finalState := gameState;
          assert index < |sequence|;
          assert outcome.turn <= index + 2;
          assert outcome.turn <= |sequence| + 1;
          return;
        }
      }

      assert gameState.turn <= index + 2;
      index := index + 1;
    }

    outcome := Exhausted;
    finalState := gameState;
  }

}
