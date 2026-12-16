include "Decks.dfy"
include "Lookahead.dfy"

module OpeningTurn {
  import opened Decks
  import opened TurnEngine
  import opened Lookahead
  import Utilities = TargetUtilities

  // Remove the opening hand from the deck, then resolve turn one without a normal draw. Start with
  // empty permanents and no mana.
  method RunOpeningTurn(deck: Deck, hand: Hand, cards: seq<CardBehavior>, life: nat, lookahead: nat)
      returns (remaining: Deck, afterTurn: GameState)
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
    var initial := GameState(
      hand.counts,
      ZeroCounts(|cards|),
      0,
      life,
      0,
      0,
      SpellPhase
    );

    afterTurn := RunPlannedTurn(initial, cards, Utilities.Min(lookahead, DeckSize(remaining)) as nat);
  }

}
