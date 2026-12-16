include "../src/Deck.dfy"

module ReferenceDeckEnumeration {
  import opened DeckKernel

  // Lift agreement on each prefix coordinate to agreement of prefix sums.
  lemma EqualPrefixSum(left: seq<nat>, right: seq<nat>, length: nat)
    requires length <= |left| && length <= |right|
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

  // Show that a candidate matching the chosen prefix cannot spend more than the remaining draw
  // budget at the next coordinate.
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
    assert candidate[index] <= SumCounts(candidate, index);
  }

  datatype DrawSequence = DrawSequence(cards: seq<Card>)

  // Express that no two entries represent the same hand composition.
  predicate UniqueHands(hands: seq<Hand>)
  {
    forall i, j | 0 <= i < j < |hands| :: hands[i].counts != hands[j].counts
  }

  // Express that two enumeration branches have no composition in common.
  predicate DisjointHands(left: seq<Hand>, right: seq<Hand>)
  {
    forall i | 0 <= i < |left| ::
      forall j | 0 <= j < |right| :: left[i].counts != right[j].counts
  }

  // Preserve uniqueness when concatenating disjoint lists of unique compositions.
  lemma AppendUnique(left: seq<Hand>, right: seq<Hand>)
    requires UniqueHands(left)
    requires UniqueHands(right)
    requires DisjointHands(left, right)
    ensures UniqueHands(left + right)
  {
  }

  // Complete a partial hand by choosing one count per remaining card type. Prove uniqueness,
  // validity, prefix agreement, and completeness.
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

  // Enumerate each admissible composition for the clamped opening draw once. Physical multiplicity
  // is calculated separately.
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

  // Materialize card-type draw orders from a supplied prefix for reference use. The production
  // solver merges weighted states instead.
  method EnumerateDrawSequences(deck: Deck, prefix: seq<Card>)
      returns (sequences: seq<DrawSequence>)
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
}
