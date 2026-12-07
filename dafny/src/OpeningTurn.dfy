include "Deck.dfy"
include "GoldfishTurn.dfy"

module OpeningTurnKernel {
  import opened DeckKernel
  import opened GoldfishTurnKernel

  method RunOpeningTurn(deck: Deck, hand: Hand, life: nat)
      returns (remaining: Deck, afterTurn: State)
    requires |deck.counts| == CardCount
    requires |hand.counts| == CardCount
    requires forall i | 0 <= i < CardCount :: hand.counts[i] <= deck.counts[i]
    ensures |remaining.counts| == CardCount
    ensures forall i | 0 <= i < CardCount ::
      remaining.counts[i] + hand.counts[i] == deck.counts[i]
    ensures afterTurn.life <= life
    ensures afterTurn.turn == 1
    ensures afterTurn.mountains == (if hand.counts[0] > 0 then 1 else 0)
    ensures hand.counts[0] == 1 && hand.counts[1] == 1 ==>
      afterTurn.life == (if life <= 3 then 0 else life - 3)
    ensures hand.counts[0] == 1 && hand.counts[1] == 1 ==>
      afterTurn.handBolts == 0
  {
    remaining := RemoveOpeningHand(deck, hand);

    var initial := State(
      hand.counts[0],
      hand.counts[1],
      0,
      0,
      life,
      0
    );

    var afterBeginning := BeginTurn(initial);
    afterTurn := CastAllBolts(afterBeginning);
  }

  method OpeningTurnTest()
  {
    var deck := Deck([2, 1]);
    var hand := Hand([1, 1]);

    var remaining, afterTurn := RunOpeningTurn(deck, hand, 7);

    assert remaining.counts[0] == 1;
    assert remaining.counts[1] == 0;
    assert afterTurn.turn == 1;
    assert afterTurn.mountains == 1;
    assert afterTurn.life == 4;
  }
}
