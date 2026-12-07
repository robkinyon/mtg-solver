include "Combinatorics.dfy"

module DeckKernel {
  import opened CombinatoricsKernel
  const CardCount: nat := 2

  datatype Card = Mountain | Bolt

  datatype Deck = Deck(counts: seq<nat>)

  datatype Hand = Hand(counts: seq<nat>)

  datatype DrawSequence = DrawSequence(cards: seq<Card>)

  predicate UniqueHands(hands: seq<Hand>)
  {
    forall i, j | 0 <= i < j < |hands| ::
      hands[i].counts != hands[j].counts
  }

  predicate DisjointHands(left: seq<Hand>, right: seq<Hand>)
  {
    forall i | 0 <= i < |left| ::
      forall j | 0 <= j < |right| ::
        left[i].counts != right[j].counts
  }

  lemma AppendUnique(left: seq<Hand>, right: seq<Hand>)
    requires UniqueHands(left)
    requires UniqueHands(right)
    requires DisjointHands(left, right)
    ensures UniqueHands(left + right)
  {
  }

  function CardIndex(card: Card): nat
  {
    match card
    case Mountain => 0
    case Bolt => 1
  }

  function Count(counts: seq<nat>, card: Card): nat
    requires |counts| == CardCount
  {
    counts[CardIndex(card)]
  }

  function DeckSize(deck: Deck): nat
    requires |deck.counts| == CardCount
  {
    deck.counts[0] + deck.counts[1]
  }

  function OpeningDraw(deck: Deck, requested: nat): nat
    requires |deck.counts| == CardCount
  {
    if requested <= DeckSize(deck) then requested else DeckSize(deck)
  }

  method DrawCard(deck: Deck, card: Card)
      returns (remaining: Deck, drew: bool)
    requires |deck.counts| == CardCount
    ensures |remaining.counts| == CardCount
    ensures !drew ==> remaining == deck
    ensures drew <==> Count(deck.counts, card) > 0
    ensures drew ==>
      Count(remaining.counts, card) + 1 == Count(deck.counts, card)
    ensures drew ==>
      forall i | 0 <= i < CardCount && i != CardIndex(card) ::
        remaining.counts[i] == deck.counts[i]
  {
    var index := CardIndex(card);
    if deck.counts[index] == 0 {
      remaining := deck;
      drew := false;
    } else {
      remaining := Deck(deck.counts[index := deck.counts[index] - 1]);
      drew := true;
    }
  }

  method EnumerateStartingHands(
      deck: Deck,
      cardIndex: nat,
      cardsLeft: nat,
      drawCount: nat,
      hand: seq<nat>
    ) returns (hands: seq<Hand>)
    requires |deck.counts| == CardCount
    requires |hand| == CardCount
    requires cardIndex <= CardCount
    requires hand[0] + hand[1] + cardsLeft == drawCount
    requires forall i | cardIndex <= i < CardCount :: hand[i] == 0
    requires forall i | 0 <= i < CardCount :: hand[i] <= deck.counts[i]
    decreases CardCount - cardIndex
    ensures UniqueHands(hands)
    ensures forall i | 0 <= i < cardIndex ::
      forall result <- hands ::
        |result.counts| == CardCount &&
        result.counts[i] == hand[i]
    ensures forall result <- hands ::
      |result.counts| == CardCount &&
      result.counts[0] + result.counts[1] == drawCount &&
      forall i | 0 <= i < CardCount :: result.counts[i] <= deck.counts[i]
  {
    hands := [];

    if cardIndex == CardCount {
      if cardsLeft == 0 {
        hands := [Hand(hand)];
        assert forall i | 0 <= i < cardIndex ::
          forall result <- hands :: result.counts[i] == hand[i];
      }
      return;
    }

    var count: nat := 0;
    while count <= deck.counts[cardIndex] && count <= cardsLeft
      invariant count <= deck.counts[cardIndex] + 1
      invariant cardIndex < CardCount
      invariant count <= cardsLeft + 1
      invariant hand[0] + hand[1] + cardsLeft == drawCount
      invariant forall i | cardIndex <= i < CardCount :: hand[i] == 0
      invariant forall i | 0 <= i < cardIndex ::
        forall result <- hands ::
          |result.counts| == CardCount && result.counts[i] == hand[i]
      invariant UniqueHands(hands)
      invariant cardIndex < CardCount ==>
        forall result <- hands ::
          |result.counts| == CardCount &&
          result.counts[cardIndex] < count
      invariant forall result <- hands ::
        |result.counts| == CardCount &&
        result.counts[0] + result.counts[1] == drawCount &&
        forall i | 0 <= i < CardCount :: result.counts[i] <= deck.counts[i]
    {
      var nextHand := hand[cardIndex := count];
      if cardIndex == 0 {
        assert nextHand[0] == count;
        assert nextHand[1] == hand[1];
      } else {
        assert cardIndex == 1;
        assert nextHand[0] == hand[0];
        assert nextHand[1] == count;
      }
      assert nextHand[0] + nextHand[1] + (cardsLeft - count) == drawCount;
      assert forall i | 0 <= i < CardCount :: nextHand[i] <= deck.counts[i];
      var tails := EnumerateStartingHands(
        deck,
        cardIndex + 1,
        cardsLeft - count,
        drawCount,
        nextHand
      );
      assert cardIndex < CardCount;
      assert forall tail <- tails ::
        |tail.counts| == CardCount && tail.counts[cardIndex] == count;
      assert DisjointHands(hands, tails);
      AppendUnique(hands, tails);
      hands := hands + tails;
      count := count + 1;
    }
  }

  method RemoveOpeningHand(deck: Deck, hand: Hand)
      returns (remaining: Deck)
    requires |deck.counts| == CardCount
    requires |hand.counts| == CardCount
    requires forall i | 0 <= i < CardCount :: hand.counts[i] <= deck.counts[i]
    ensures |remaining.counts| == CardCount
    ensures forall i | 0 <= i < CardCount ::
      remaining.counts[i] + hand.counts[i] == deck.counts[i]
  {
    remaining := Deck([
      deck.counts[0] - hand.counts[0],
      deck.counts[1] - hand.counts[1]
    ]);
  }

  method StartingHands(deck: Deck, requested: nat)
      returns (hands: seq<Hand>)
    requires |deck.counts| == CardCount
    ensures UniqueHands(hands)
    ensures |hands| ==
      (if OpeningDraw(deck, requested) < deck.counts[0]
        then OpeningDraw(deck, requested) else deck.counts[0]) -
      (if OpeningDraw(deck, requested) > deck.counts[1]
        then OpeningDraw(deck, requested) - deck.counts[1] else 0) + 1
    ensures forall hand <- hands ::
      |hand.counts| == CardCount &&
      hand.counts[0] + hand.counts[1] == OpeningDraw(deck, requested) &&
      forall i | 0 <= i < CardCount :: hand.counts[i] <= deck.counts[i]
  {
    var drawCount := OpeningDraw(deck, requested);
    var minMountains := if drawCount > deck.counts[1] then drawCount - deck.counts[1] else 0;
    var maxMountains := if drawCount < deck.counts[0] then drawCount else deck.counts[0];
    assert drawCount <= DeckSize(deck);
    assert minMountains <= maxMountains;
    hands := [];

    var mountainCount := minMountains;
    while mountainCount <= maxMountains
      decreases maxMountains - mountainCount
      invariant minMountains <= mountainCount <= maxMountains + 1
      invariant |hands| == mountainCount - minMountains
      invariant forall i | 0 <= i < |hands| :: |hands[i].counts| == CardCount
      invariant forall i | 0 <= i < |hands| :: hands[i].counts[0] == minMountains + i
      invariant UniqueHands(hands)
      invariant forall hand <- hands ::
        |hand.counts| == CardCount &&
        hand.counts[0] + hand.counts[1] == drawCount &&
        forall i | 0 <= i < CardCount :: hand.counts[i] <= deck.counts[i]
    {
      var boltCount := drawCount - mountainCount;
      var nextHand := Hand([mountainCount, boltCount]);
      assert mountainCount <= deck.counts[0];
      assert boltCount <= deck.counts[1];
      assert nextHand.counts[0] + nextHand.counts[1] == drawCount;
      assert forall i | 0 <= i < CardCount :: nextHand.counts[i] <= deck.counts[i];
      assert mountainCount == minMountains + |hands|;
      assert forall i | 0 <= i < |hands| :: hands[i].counts[0] != mountainCount;
      hands := hands + [nextHand];
      mountainCount := mountainCount + 1;
    }
  }

  method TwoCardDeckTest()
  {
    var deck := Deck([1, 1]);
    var hands := StartingHands(deck, 7);

    assert OpeningDraw(deck, 7) == 2;
    assert forall hand <- hands ::
      |hand.counts| == CardCount &&
      hand.counts[0] + hand.counts[1] == 2;
  }

  method TwoMountainsOneBoltTest()
  {
    var deck := Deck([2, 1]);
    var hands := StartingHands(deck, 2);

    assert UniqueHands(hands);
    assert forall hand <- hands ::
      hand.counts[0] + hand.counts[1] == 2;
  }

  method OpeningHandRemovalTest()
  {
    var deck := Deck([2, 1]);
    var remaining := RemoveOpeningHand(deck, Hand([1, 1]));

    assert remaining.counts[0] == 1;
    assert remaining.counts[1] == 0;
  }

  method EnumerateDrawSequences(
      deck: Deck,
      prefix: seq<Card>
    ) returns (sequences: seq<DrawSequence>)
    requires |deck.counts| == CardCount
    decreases DeckSize(deck)
    ensures forall sequence <- sequences ::
      |sequence.cards| <= DeckSize(deck) + |prefix|
    ensures |sequences| == Binomial(DeckSize(deck), deck.counts[0])
  {
    sequences := [];

    if deck.counts[0] == 0 && deck.counts[1] == 0 {
      sequences := [DrawSequence(prefix)];
      assert DeckSize(deck) == 0;
      assert Binomial(0, 0) == 1;
      return;
    }

    var mountainRemaining, drewMountain := DrawCard(deck, Mountain);
    if drewMountain {
      var tails := EnumerateDrawSequences(mountainRemaining, prefix + [Mountain]);
      sequences := sequences + tails;
    }

    var boltRemaining, drewBolt := DrawCard(deck, Bolt);
    if drewBolt {
      var tails := EnumerateDrawSequences(boltRemaining, prefix + [Bolt]);
      sequences := sequences + tails;
    }

    if deck.counts[0] == 0 {
      assert deck.counts[1] > 0;
      assert drewBolt;
      assert boltRemaining.counts[0] == 0;
      assert boltRemaining.counts[1] + 1 == deck.counts[1];
      assert DeckSize(boltRemaining) + 1 == DeckSize(deck);
      assert |sequences| == Binomial(DeckSize(boltRemaining), 0);
      assert Binomial(DeckSize(deck), 0) == 1;
      assert Binomial(DeckSize(boltRemaining), 0) == 1;
    } else if deck.counts[1] == 0 {
      assert deck.counts[0] > 0;
      assert drewMountain;
      assert mountainRemaining.counts[0] + 1 == deck.counts[0];
      assert mountainRemaining.counts[1] == 0;
      assert DeckSize(mountainRemaining) + 1 == DeckSize(deck);
      assert |sequences| == Binomial(DeckSize(mountainRemaining), DeckSize(mountainRemaining));
      assert Binomial(DeckSize(deck), DeckSize(deck)) == 1;
      assert Binomial(DeckSize(mountainRemaining), DeckSize(mountainRemaining)) == 1;
    } else {
      assert deck.counts[0] > 0 && deck.counts[1] > 0;
      assert drewMountain && drewBolt;
      assert mountainRemaining.counts[0] + 1 == deck.counts[0];
      assert mountainRemaining.counts[1] == deck.counts[1];
      assert boltRemaining.counts[0] == deck.counts[0];
      assert boltRemaining.counts[1] + 1 == deck.counts[1];
      assert DeckSize(mountainRemaining) + 1 == DeckSize(deck);
      assert DeckSize(boltRemaining) + 1 == DeckSize(deck);
      assert deck.counts[0] < DeckSize(deck);
      assert Binomial(DeckSize(deck), deck.counts[0]) ==
        Binomial(DeckSize(deck) - 1, deck.counts[0] - 1) +
        Binomial(DeckSize(deck) - 1, deck.counts[0]);
    }
  }

  method CardConservationTest()
  {
    var deck := Deck([1, 1]);
    var remaining, drew := DrawCard(deck, Mountain);

    assert drew;
    assert remaining.counts[0] + 1 == deck.counts[0];
    assert remaining.counts[1] == deck.counts[1];
  }
}
