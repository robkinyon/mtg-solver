include "../src/DealAnalysis.dfy"

module ScriptedDeals {
  import opened DealAnalysis
  import opened Decks
  import opened TurnEngine
  import opened OpeningTurn
  import opened Lookahead
  import Utilities = TargetUtilities
  import opened DealOutcomes

  // Scripted input can end early or ask for a card that cannot be drawn.
  datatype ScriptResult = Completed(outcome: Outcome) | ScriptEnded | UnavailableDraw(card: CardIndex)

  // Use the same opening turn and draw transitions as the weighted solver.
  // A completed deal stops at lethal or library exhaustion.
  method RunDrawSequence(
      deck: Deck, openingHand: Hand, sequence: seq<CardIndex>, cards: seq<CardBehavior>, life: nat, lookahead: nat := DefaultHorizon)
    returns (result: ScriptResult, remaining: Deck, finalState: GameState)
    requires |openingHand.counts| == |deck.counts| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires forall i | 0 <= i < |deck.counts| :: openingHand.counts[i] <= deck.counts[i]
    ensures |remaining.counts| == |deck.counts|
    ensures result.Completed? && result.outcome.Win? ==> result.outcome.turn <= |sequence| + 1
    ensures result == Completed(Exhausted) <==> finalState.life > 0 && DeckSize(remaining) == 0
    ensures result.ScriptEnded? ==> DeckSize(remaining) > 0
    ensures result.UnavailableDraw? ==> result.card >= |remaining.counts| || remaining.counts[result.card] == 0
  {
    remaining, finalState := RunOpeningTurn(deck, openingHand, cards, life, lookahead);
    var index := 0;
    while index < |sequence| && finalState.life > 0 && DeckSize(remaining) > 0
      invariant 0 <= index <= |sequence|
      invariant |remaining.counts| == |deck.counts|
      invariant |finalState.hand| == |cards| && |finalState.permanents| == |cards|
      invariant finalState.turn == index + 1
    {
      var card := sequence[index];
      if card >= |remaining.counts| || remaining.counts[card] == 0 {
        result := UnavailableDraw(card);
        return;
      }

      var afterDraw, drew := DrawCard(remaining, card);
      assert drew;
      remaining := afterDraw;
      finalState := AddDrawnCardToHand(finalState, cards, card);
      finalState := RunPlannedTurn(finalState, cards, Utilities.Min(lookahead, DeckSize(remaining)) as nat);
      index := index + 1;
    }
    result := if finalState.life == 0 then Completed(Win(finalState.turn))
      else if DeckSize(remaining) == 0 then Completed(Exhausted)
      else ScriptEnded;
  }

  // Add a completed, in-range scripted deal with weight one. The result reports the script's
  // outcome even when it finishes with a win past the last allocated bucket. Partial and invalid
  // scripts, as well as out-of-range wins, leave the histogram unchanged.
  method AggregateFixedSequence(
      distribution: OutcomeCounts, deck: Deck, openingHand: Hand,
      sequence: seq<CardIndex>, cards: seq<CardBehavior>, life: nat, lookahead: nat := DefaultHorizon)
    returns (updated: OutcomeCounts, result: ScriptResult)
    requires |openingHand.counts| == |deck.counts| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires forall i | 0 <= i < |deck.counts| :: openingHand.counts[i] <= deck.counts[i]
    requires IsNormalized(distribution)
    ensures IsNormalized(updated)
    ensures if result.Completed? && (!result.outcome.Win? || result.outcome.turn < |distribution.turnCounts|)
      then updated.processed == distribution.processed + 1 else updated == distribution
  {
    var scripted, _, _ := RunDrawSequence(deck, openingHand, sequence, cards, life, lookahead);
    result := scripted;
    if result.Completed? && (!result.outcome.Win? || result.outcome.turn < |distribution.turnCounts|) {
      updated := AddWeightedOutcome(distribution, result.outcome, 1);
    } else {
      updated := distribution;
    }
  }
}
