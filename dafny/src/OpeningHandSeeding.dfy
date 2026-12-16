include "DrawFrontier.dfy"
include "OpeningHandWeights.dfy"
include "OpeningTurn.dfy"

module OpeningHandSeeding {
  import Utilities = TargetUtilities
  import opened Decks
  import opened Combinatorics
  import opened TurnEngine
  import opened OpeningTurn
  import opened DrawFrontier
  import opened OpeningHandWeights

  // Lift pointwise conservation across the hand and remaining deck to conservation of their sizes.
  lemma SumCountsPointwiseAdd(left: seq<nat>, right: seq<nat>, total: seq<nat>, index: nat)
    requires |left| == |right| == |total|
    requires index <= |left|
    requires forall i | 0 <= i < |left| :: left[i] + right[i] == total[i]
    ensures Decks.SumCounts(left, index) + Decks.SumCounts(right, index) == Decks.SumCounts(total, index)
    decreases |left| - index
  {
    if index < |left| {
      SumCountsPointwiseAdd(left, right, total, index + 1);
    }
  }

  // Check shared catalog, draw bound, and exact table for an opening enumeration.
  ghost predicate OpeningContext(deck: Deck, drawCount: nat, cards: seq<CardBehavior>,
                                 binomials: seq<seq<nat>>)
  {
    |cards| == |deck.counts| &&
    (forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i) &&
    drawCount <= DeckSize(deck) &&
    DeckSize(deck) < |binomials| &&
    BinomialTableIsExact(binomials, drawCount)
  }

  // The processed prefix fits the deck and the unfilled suffix starts at zero.
  ghost predicate PartialHand(deck: Deck, drawCount: nat, index: nat, cardsLeft: nat,
                              handCounts: seq<nat>)
  {
    |handCounts| == |deck.counts| &&
    index <= |deck.counts| &&
    (forall i | 0 <= i < index :: handCounts[i] <= deck.counts[i]) &&
    (forall i | index <= i < |deck.counts| :: handCounts[i] == 0) &&
    Decks.SumCounts(handCounts, 0) + cardsLeft == drawCount
  }

  // Enumerate weighted opening counts by card type and seed turn one when all slots are filled.
  method AnalyzeHandTypes(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      binomials: seq<seq<nat>>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      weight: nat,
      frontier: Frontier,
      lookahead: nat)
    requires OpeningContext(deck, drawCount, cards, binomials)
    requires PartialHand(deck, drawCount, index, cardsLeft, handCounts)
    requires weight > 0
    requires frontier.Complete() && frontier.cardCount == |cards|
    requires frontier.turn == 1 && frontier.remaining == DeckSize(deck) - drawCount
    modifies frontier, frontier.table
    ensures frontier.Complete()
    ensures frontier.Total() == old(frontier.Total()) + weight *
      VectorWeight(deck.counts, index, cardsLeft)
    decreases |deck.counts| - index, 2, 0
  {
    var remainingDeckCount := DeckSize(deck) - drawCount;
    if index == |deck.counts| {
      if cardsLeft == 0 {
        var hand := Hand(handCounts);
        var remaining, afterOpeningTurn := RunOpeningTurn(deck, hand, cards, life, lookahead);
        assert forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i];
        SumCountsPointwiseAdd(remaining.counts, hand.counts, deck.counts, 0);
        assert DeckSize(remaining) + Decks.SumCounts(hand.counts, 0) == DeckSize(deck);
        assert DeckSize(remaining) == remainingDeckCount;
        frontier.Add(DrawState(afterOpeningTurn, remaining.counts), weight);
        assert VectorWeight(deck.counts, index, cardsLeft) == 1;
      } else {
        assert VectorWeight(deck.counts, index, cardsLeft) == 0;
      }
    } else {
      var maximum := Utilities.Min(deck.counts[index], cardsLeft) as nat;
      var choiceEnd := maximum + 1;
      AnalyzeHandTypeChoiceRange(
        deck, drawCount, life, cards, binomials, index, cardsLeft, handCounts, weight,
        0, choiceEnd, frontier, lookahead);
      if choiceEnd < deck.counts[index] + 1 {
        assert maximum == cardsLeft;
        VectorWeightRangeCompletePrefix(
          deck.counts, index, cardsLeft, choiceEnd);
      }
      assert VectorWeight(deck.counts, index, cardsLeft) ==
        VectorWeightRange(deck.counts, index, cardsLeft, 0, choiceEnd);
    }
  }

  // Fix one count, multiply by its physical subset count, and recurse into the next card type.
  method {:isolate_assertions} AnalyzeOneHandTypeChoice(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      binomials: seq<seq<nat>>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      count: nat,
      weight: nat,
      frontier: Frontier,
      lookahead: nat)
    requires OpeningContext(deck, drawCount, cards, binomials)
    requires index < |deck.counts|
    requires count <= deck.counts[index]
    requires count <= cardsLeft
    requires PartialHand(deck, drawCount, index, cardsLeft, handCounts)
    requires weight > 0
    requires frontier.Complete() && frontier.cardCount == |cards|
    requires frontier.turn == 1 && frontier.remaining == DeckSize(deck) - drawCount
    modifies frontier, frontier.table
    ensures frontier.Complete()
    ensures frontier.Total() == old(frontier.Total()) +
      weight *
        Binomial(deck.counts[index], count) *
        VectorWeight(deck.counts, index + 1, cardsLeft - count)
    decreases |deck.counts| - index, 0, 0
  {
    var nextHandCounts := handCounts[index := count];
    Decks.SumCountsUpdate(handCounts, 0, index, count);
    assert handCounts[index] == 0;
    assert Decks.SumCounts(nextHandCounts, 0) + (cardsLeft - count) == drawCount;
    assert forall i | 0 <= i < index :: nextHandCounts[i] <= deck.counts[i];
    assert nextHandCounts[index] <= deck.counts[index];
    assert forall i | index + 1 <= i < |deck.counts| :: nextHandCounts[i] == 0;
    BinomialPositive(deck.counts[index], count);
    Decks.SumCountsDecompose(deck.counts, index);
    assert deck.counts[index] <= Decks.SumCounts(deck.counts, index);
    var population := deck.counts[index];
    assert population <= DeckSize(deck);
    BinomialTableAt(binomials, drawCount, population, count);
    var nextWeight := weight * binomials[population][count];
    AnalyzeHandTypes(
      deck, drawCount, life, cards, binomials, index + 1, cardsLeft - count,
      nextHandCounts, nextWeight, frontier, lookahead);
  }

  // Visit a half-open range of counts for one card type and sum the weights added to the frontier.
  method {:isolate_assertions} AnalyzeHandTypeChoiceRange(
      deck: Deck,
      drawCount: nat,
      life: nat,
      cards: seq<CardBehavior>,
      binomials: seq<seq<nat>>,
      index: nat,
      cardsLeft: nat,
      handCounts: seq<nat>,
      weight: nat,
      start: nat,
      end: nat,
      frontier: Frontier,
      lookahead: nat)
    requires OpeningContext(deck, drawCount, cards, binomials)
    requires index < |deck.counts|
    requires end <= deck.counts[index] + 1
    requires end <= cardsLeft + 1
    requires start <= end
    requires PartialHand(deck, drawCount, index, cardsLeft, handCounts)
    requires weight > 0
    requires frontier.Complete() && frontier.cardCount == |cards|
    requires frontier.turn == 1 && frontier.remaining == DeckSize(deck) - drawCount
    modifies frontier, frontier.table
    ensures frontier.Complete()
    ensures frontier.Total() == old(frontier.Total()) +
      weight *
        VectorWeightRange(deck.counts, index, cardsLeft, start, end)
    decreases |deck.counts| - index, 1, end - start
  {
    if start < end {
      ghost var initial := frontier.Total();
      AnalyzeOneHandTypeChoice(
        deck, drawCount, life, cards, binomials, index, cardsLeft, handCounts, start,
        weight, frontier, lookahead);
      ghost var handWeight := Binomial(deck.counts[index], start);
      ghost var laterWeight := VectorWeight(deck.counts, index + 1, cardsLeft - start);
      ghost var firstWeight := handWeight * laterWeight;
      ghost var restWeight := VectorWeightRange(deck.counts, index, cardsLeft, start + 1, end);
      AssociateWeights(weight, handWeight, laterWeight);
      ghost var afterChoice := frontier.Total();
      assert afterChoice == initial + weight * firstWeight;
      if start + 1 < end {
        AnalyzeHandTypeChoiceRange(
          deck, drawCount, life, cards, binomials, index, cardsLeft, handCounts, weight,
          start + 1, end, frontier, lookahead);
      } else {
        assert restWeight == 0;
      }
      assert frontier.Total() == afterChoice + weight * restWeight;
      VectorWeightRangeFirstSplit(deck.counts, index, cardsLeft, start, end);
      assert VectorWeightRange(deck.counts, index, cardsLeft, start, end) == firstWeight + restWeight;
      calc {
        frontier.Total();
        == initial + weight * firstWeight + weight * restWeight;
        == { WeightedSum(initial, weight, firstWeight, restWeight); }
           initial + weight * (firstWeight + restWeight);
        == initial + weight * VectorWeightRange(deck.counts, index, cardsLeft, start, end);
      }
    }
  }

}
