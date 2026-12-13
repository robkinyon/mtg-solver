include "Combinatorics.dfy"

module DeckKernel {
  import opened CombinatoricsKernel

  // Cards are stable numeric indexes into the shared card catalog. Deck and
  // hand vectors use that same order, and can therefore grow with the catalog.
  type Card = nat

  datatype Deck = Deck(counts: seq<nat>)
  datatype Hand = Hand(counts: seq<nat>)
  datatype DrawSequence = DrawSequence(cards: seq<Card>)

  function CardIndex(card: Card): nat { card }

  function Count(counts: seq<nat>, card: Card): nat
    requires CardIndex(card) < |counts|
  {
    counts[CardIndex(card)]
  }

  function SumCounts(counts: seq<nat>, index: nat): nat
    requires index <= |counts|
    decreases |counts| - index
  {
    if index == |counts| then 0
    else counts[index] + SumCounts(counts, index + 1)
  }

  function SumPrefix(counts: seq<nat>, length: nat): nat
    requires length <= |counts|
    decreases length
  {
    if length == 0 then 0 else counts[length - 1] + SumPrefix(counts, length - 1)
  }

  lemma SumCountsDecompose(counts: seq<nat>, length: nat)
    requires length <= |counts|
    ensures SumCounts(counts, 0) == SumPrefix(counts, length) + SumCounts(counts, length)
    decreases length
  {
    if length > 0 {
      SumCountsDecompose(counts, length - 1);
      assert SumCounts(counts, length - 1) == counts[length - 1] + SumCounts(counts, length);
    }
  }

  lemma SumCountAtMostSuffix(counts: seq<nat>, index: nat)
    requires index < |counts|
    ensures counts[index] <= SumCounts(counts, index)
  {
  }

  lemma EqualPrefixSum(left: seq<nat>, right: seq<nat>, length: nat)
    requires |left| == |right|
    requires length <= |left|
    requires forall i | 0 <= i < length :: left[i] == right[i]
    ensures SumPrefix(left, length) == SumPrefix(right, length)
    decreases length
  {
    if length > 0 {
      assert SumPrefix(left, length) == left[length - 1] + SumPrefix(left, length - 1);
      assert SumPrefix(right, length) == right[length - 1] + SumPrefix(right, length - 1);
      EqualPrefixSum(left, right, length - 1);
    }
  }

  lemma CandidateCountLeLeft(hand: seq<nat>, candidate: seq<nat>, index: nat,
      cardsLeft: nat, drawCount: nat)
    requires |hand| == |candidate|
    requires index < |hand|
    requires SumCounts(hand, 0) + cardsLeft == drawCount
    requires SumCounts(candidate, 0) == drawCount
    requires forall i | index <= i < |hand| :: hand[i] == 0
    requires forall i | 0 <= i < index :: candidate[i] == hand[i]
    ensures candidate[index] <= cardsLeft
  {
    SumCountsDecompose(hand, index);
    SumCountsDecompose(candidate, index);
    EqualPrefixSum(hand, candidate, index);
    assert SumPrefix(hand, index) == SumPrefix(candidate, index);
    assert SumCounts(hand, 0) == SumPrefix(hand, index) + SumCounts(hand, index);
    assert SumCounts(candidate, 0) == SumPrefix(candidate, index) + SumCounts(candidate, index);
    AllZeroSum(hand, index);
    assert SumCounts(hand, index) == 0;
    assert SumCounts(candidate, index) == cardsLeft;
    SumCountAtMostSuffix(candidate, index);
    assert candidate[index] <= SumCounts(candidate, index);
  }

  lemma SumCountsUpdate(counts: seq<nat>, start: nat, target: nat, value: nat)
    requires start <= target < |counts|
    ensures SumCounts(counts[target := value], start) + counts[target] ==
      SumCounts(counts, start) + value
    decreases |counts| - start
  {
    if start < target {
      assert counts[start] == counts[target := value][start];
      assert SumCounts(counts, start) == counts[start] + SumCounts(counts, start + 1);
      assert SumCounts(counts[target := value], start) ==
        counts[target := value][start] + SumCounts(counts[target := value], start + 1);
      SumCountsUpdate(counts, start + 1, target, value);
    } else {
      assert start == target;
      assert SumCounts(counts, start) == counts[start] + SumCounts(counts, start + 1);
      assert SumCounts(counts[target := value], start) ==
        value + SumCounts(counts[target := value], start + 1);
      SumCountsSuffixUnchanged(counts, start + 1, target, value);
      assert SumCounts(counts[target := value], start + 1) == SumCounts(counts, start + 1);
    }
  }

  lemma SumCountsSuffixUnchanged(counts: seq<nat>, start: nat, target: nat, value: nat)
    requires target < start <= |counts|
    ensures SumCounts(counts[target := value], start) == SumCounts(counts, start)
    decreases |counts| - start
  {
    if start < |counts| {
      assert counts[start] == counts[target := value][start];
      SumCountsSuffixUnchanged(counts, start + 1, target, value);
    }
  }

  lemma AllZeroSum(counts: seq<nat>, index: nat)
    requires index <= |counts|
    requires forall i | index <= i < |counts| :: counts[i] == 0
    ensures SumCounts(counts, index) == 0
    decreases |counts| - index
  {
    if index < |counts| {
      AllZeroSum(counts, index + 1);
    }
  }

  function DeckSize(deck: Deck): nat { SumCounts(deck.counts, 0) }

  function ZeroCounts(length: nat): seq<nat>
    decreases length
    ensures |ZeroCounts(length)| == length
    ensures forall i | 0 <= i < length :: ZeroCounts(length)[i] == 0
  {
    if length == 0 then [] else [0] + ZeroCounts(length - 1)
  }

  function DeckHandWeight(counts: seq<nat>, hand: seq<nat>, index: nat): nat
    requires |counts| == |hand|
    requires forall i | 0 <= i < |counts| :: hand[i] <= counts[i]
    requires index <= |counts|
    decreases |counts| - index
  {
    if index == |counts| then 1 else
      Binomial(counts[index], hand[index]) * DeckHandWeight(counts, hand, index + 1)
  }

  function OpeningDraw(deck: Deck, requested: nat): nat
  {
    if requested <= DeckSize(deck) then requested else DeckSize(deck)
  }

  predicate UniqueHands(hands: seq<Hand>)
  {
    forall i, j | 0 <= i < j < |hands| :: hands[i].counts != hands[j].counts
  }

  predicate DisjointHands(left: seq<Hand>, right: seq<Hand>)
  {
    forall i | 0 <= i < |left| ::
      forall j | 0 <= j < |right| :: left[i].counts != right[j].counts
  }

  lemma AppendUnique(left: seq<Hand>, right: seq<Hand>)
    requires UniqueHands(left)
    requires UniqueHands(right)
    requires DisjointHands(left, right)
    ensures UniqueHands(left + right)
  {
  }

  method DrawCard(deck: Deck, card: Card)
      returns (remaining: Deck, drew: bool)
    requires CardIndex(card) < |deck.counts|
    ensures |remaining.counts| == |deck.counts|
    ensures !drew ==> remaining == deck
    ensures drew <==> Count(deck.counts, card) > 0
    ensures drew ==> Count(remaining.counts, card) + 1 == Count(deck.counts, card)
    ensures drew ==> DeckSize(remaining) + 1 == DeckSize(deck)
    ensures drew ==> forall i | 0 <= i < |deck.counts| && i != CardIndex(card) ::
      remaining.counts[i] == deck.counts[i]
  {
    var index := CardIndex(card);
    if deck.counts[index] == 0 {
      remaining := deck;
      drew := false;
    } else {
      SumCountsUpdate(deck.counts, 0, index, deck.counts[index] - 1);
      remaining := Deck(deck.counts[index := deck.counts[index] - 1]);
      drew := true;
    }
  }

  method EnumerateStartingHands(
      deck: Deck, cardIndex: nat, cardsLeft: nat, drawCount: nat, hand: seq<nat>
    ) returns (hands: seq<Hand>)
    requires |hand| == |deck.counts|
    requires cardIndex <= |deck.counts|
    requires SumCounts(hand, 0) + cardsLeft == drawCount
    requires forall i | cardIndex <= i < |hand| :: hand[i] == 0
    requires forall i | 0 <= i < |hand| :: hand[i] <= deck.counts[i]
    decreases |deck.counts| - cardIndex
    ensures UniqueHands(hands)
    ensures forall result <- hands ::
      |result.counts| == |deck.counts| &&
      SumCounts(result.counts, 0) == drawCount &&
      forall i | 0 <= i < |deck.counts| :: result.counts[i] <= deck.counts[i]
    ensures forall result <- hands ::
      |result.counts| == |deck.counts| &&
      (forall i | 0 <= i < cardIndex :: result.counts[i] == hand[i])
    ensures forall candidate: seq<nat> ::
      |candidate| == |deck.counts| &&
      SumCounts(candidate, 0) == drawCount &&
      (forall i | 0 <= i < |deck.counts| :: candidate[i] <= deck.counts[i]) &&
      (forall i | 0 <= i < cardIndex :: candidate[i] == hand[i])
      ==> (exists result <- hands :: result.counts == candidate)
  {
    hands := [];
    if cardIndex == |deck.counts| {
      assert forall candidate: seq<nat> ::
        |candidate| == |deck.counts| &&
        SumCounts(candidate, 0) == drawCount &&
        (forall i | 0 <= i < |deck.counts| :: candidate[i] <= deck.counts[i]) &&
        (forall i | 0 <= i < cardIndex :: candidate[i] == hand[i])
        ==> candidate == hand;
      assert forall candidate: seq<nat> ::
        |candidate| == |deck.counts| &&
        SumCounts(candidate, 0) == drawCount &&
        (forall i | 0 <= i < |deck.counts| :: candidate[i] <= deck.counts[i]) &&
        (forall i | 0 <= i < cardIndex :: candidate[i] == hand[i])
        ==> cardsLeft == 0;
      if cardsLeft == 0 {
        hands := [Hand(hand)];
      } else {
        hands := [];
      }
      return;
    }

    var count: nat := 0;
    var maximum := if deck.counts[cardIndex] < cardsLeft
      then deck.counts[cardIndex] else cardsLeft;
    while count <= maximum
      decreases maximum - count
      invariant count <= maximum + 1
      invariant UniqueHands(hands)
      invariant forall result <- hands ::
        |result.counts| == |deck.counts| &&
        (forall i | 0 <= i < cardIndex :: result.counts[i] == hand[i])
      invariant forall result <- hands ::
        |result.counts| == |deck.counts| &&
        SumCounts(result.counts, 0) == drawCount &&
        forall i | 0 <= i < |deck.counts| :: result.counts[i] <= deck.counts[i]
      invariant forall result <- hands :: result.counts[cardIndex] < count
      invariant forall candidate: seq<nat> ::
        |candidate| == |deck.counts| &&
        SumCounts(candidate, 0) == drawCount &&
        (forall i | 0 <= i < |deck.counts| :: candidate[i] <= deck.counts[i]) &&
        (forall i | 0 <= i < cardIndex :: candidate[i] == hand[i]) &&
        candidate[cardIndex] < count
        ==> (exists result <- hands :: result.counts == candidate)
    {
      var nextHand := hand[cardIndex := count];
      SumCountsUpdate(hand, 0, cardIndex, count);
      assert SumCounts(nextHand, 0) + (cardsLeft - count) == drawCount;
      assert forall i | 0 <= i < |nextHand| :: nextHand[i] <= deck.counts[i];
      var tails := EnumerateStartingHands(
        deck, cardIndex + 1, cardsLeft - count, drawCount, nextHand);
      assert forall tail <- tails :: tail.counts[cardIndex] == nextHand[cardIndex];
      assert forall tail <- tails ::
        forall i | 0 <= i < cardIndex :: tail.counts[i] == hand[i];
      assert DisjointHands(hands, tails);
      assert forall candidate: seq<nat> ::
        |candidate| == |deck.counts| &&
        SumCounts(candidate, 0) == drawCount &&
        (forall i | 0 <= i < |deck.counts| :: candidate[i] <= deck.counts[i]) &&
        (forall i | 0 <= i < cardIndex :: candidate[i] == hand[i]) &&
        candidate[cardIndex] == count
        ==> (exists tail <- tails :: tail.counts == candidate);
      AppendUnique(hands, tails);
      hands := hands + tails;
      count := count + 1;
    }
    assert count == maximum + 1;
    forall candidate: seq<nat> | |candidate| == |deck.counts| &&
        SumCounts(candidate, 0) == drawCount &&
        (forall i | 0 <= i < |deck.counts| :: candidate[i] <= deck.counts[i]) &&
        (forall i | 0 <= i < cardIndex :: candidate[i] == hand[i])
      ensures candidate[cardIndex] < count
    {
      CandidateCountLeLeft(hand, candidate, cardIndex, cardsLeft, drawCount);
      assert candidate[cardIndex] <= deck.counts[cardIndex];
      assert candidate[cardIndex] <= maximum;
      assert candidate[cardIndex] < count;
    }
    assert forall candidate: seq<nat> ::
      |candidate| == |deck.counts| &&
      SumCounts(candidate, 0) == drawCount &&
      (forall i | 0 <= i < |deck.counts| :: candidate[i] <= deck.counts[i]) &&
      (forall i | 0 <= i < cardIndex :: candidate[i] == hand[i])
      ==> (exists result <- hands :: result.counts == candidate);
  }

  method RemoveOpeningHand(deck: Deck, hand: Hand)
      returns (remaining: Deck)
    requires |hand.counts| == |deck.counts|
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    ensures |remaining.counts| == |deck.counts|
    ensures forall i | 0 <= i < |deck.counts| ::
      remaining.counts[i] + hand.counts[i] == deck.counts[i]
  {
    var result: seq<nat> := [];
    var i: nat := 0;
    while i < |deck.counts|
      decreases |deck.counts| - i
      invariant i <= |deck.counts|
      invariant |result| == i
      invariant forall j | 0 <= j < i :: result[j] + hand.counts[j] == deck.counts[j]
    {
      result := result + [deck.counts[i] - hand.counts[i]];
      i := i + 1;
    }
    remaining := Deck(result);
  }

  method StartingHands(deck: Deck, requested: nat)
      returns (hands: seq<Hand>)
    ensures UniqueHands(hands)
    ensures forall hand <- hands ::
      |hand.counts| == |deck.counts| &&
      SumCounts(hand.counts, 0) == OpeningDraw(deck, requested) &&
      forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    ensures forall candidate: seq<nat> ::
      |candidate| == |deck.counts| &&
      SumCounts(candidate, 0) == OpeningDraw(deck, requested) &&
      (forall i | 0 <= i < |deck.counts| :: candidate[i] <= deck.counts[i])
      ==> (exists hand <- hands :: hand.counts == candidate)
  {
    var drawCount := OpeningDraw(deck, requested);
    var zeroes := ZeroCounts(|deck.counts|);
    AllZeroSum(zeroes, 0);
    hands := EnumerateStartingHands(deck, 0, drawCount, drawCount, zeroes);
  }

  method TwoCardDeckTest()
  {
    var deck := Deck([1, 1]);
    var hands := StartingHands(deck, 7);
    assert OpeningDraw(deck, 7) == 2;
    assert forall hand <- hands :: SumCounts(hand.counts, 0) == 2;
  }

  method TwoCategoryDeckTest()
  {
    var deck := Deck([2, 1]);
    var hands := StartingHands(deck, 2);
    assert UniqueHands(hands);
  }

  method OpeningHandRemovalTest()
  {
    var deck := Deck([2, 1]);
    var remaining := RemoveOpeningHand(deck, Hand([1, 1]));
    assert remaining.counts[0] == 1;
    assert remaining.counts[1] == 0;
  }

  method EnumerateDrawSequences(deck: Deck, prefix: seq<Card>)
      returns (sequences: seq<DrawSequence>)
    requires |deck.counts| > 0
    decreases DeckSize(deck)
    ensures forall sequence <- sequences :: |sequence.cards| <= DeckSize(deck) + |prefix|
  {
    sequences := [];
    if DeckSize(deck) == 0 {
      sequences := [DrawSequence(prefix)];
      return;
    }
    var index: nat := 0;
    while index < |deck.counts|
      decreases |deck.counts| - index
      invariant index <= |deck.counts|
      invariant forall sequence <- sequences ::
        |sequence.cards| <= DeckSize(deck) + |prefix|
    {
      var remaining, drew := DrawCard(deck, index);
      if drew {
        var tails := EnumerateDrawSequences(remaining, prefix + [index]);
        sequences := sequences + tails;
      }
      index := index + 1;
    }
  }

  method CardConservationTest()
  {
    var deck := Deck([1, 1]);
    var remaining, drew := DrawCard(deck, 0);
    assert drew;
    assert remaining.counts[0] + 1 == deck.counts[0];
    assert remaining.counts[1] == deck.counts[1];
  }
}
