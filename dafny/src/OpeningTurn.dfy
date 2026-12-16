include "Deck.dfy"
include "GoldfishTurn.dfy"

module OpeningTurnKernel {
  import opened DeckKernel
  import opened GoldfishTurnKernel

  // Remove the opening hand from the deck, then resolve turn one without a normal draw. Start with
  // empty permanents and no mana.
  method RunOpeningTurn(deck: Deck, hand: Hand, cards: seq<CardBehavior>, life: nat)
      returns (remaining: Deck, afterTurn: State)
    requires |hand.counts| == |deck.counts|
    requires |cards| == |deck.counts|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    ensures |remaining.counts| == |deck.counts|
    ensures forall i | 0 <= i < |deck.counts| ::
      remaining.counts[i] + hand.counts[i] == deck.counts[i]
    ensures afterTurn.life <= life
    ensures afterTurn.turn == 1
    ensures |afterTurn.hand| == |hand.counts|
    ensures |afterTurn.permanents| == |hand.counts|
  {
    remaining := RemoveOpeningHand(deck, hand);
    var initial := State(
      hand.counts,
      ZeroCounts(|cards|),
      0,
      life,
      0,
      0,
      SpellPhase
    );

    afterTurn := RunTurn(initial, cards);
  }

}
