include "DeckEnumeration.dfy"
include "../src/ExactFractions.dfy"
include "../src/Combinatorics.dfy"

module OpeningHandProbabilities {
  import opened Decks
  import opened Combinatorics
  import opened ExactFractions
  import opened DeckEnumeration

  // Count the physical choices that realize the hand coordinates from index onward.
  function CountHandCombinations(deck: Deck, hand: Hand, index: nat): nat
    requires |deck.counts| == |hand.counts|
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    requires index <= |deck.counts|
    decreases |deck.counts| - index
  {
    if index == |deck.counts| then 1 else
      Binomial(deck.counts[index], hand.counts[index]) * CountHandCombinations(deck, hand, index + 1)
  }

  // Weight a supplied composition against the total number of clamped opening subsets. The caller
  // supplies a composition of the requested draw size.
  method OpeningHandProbability(deck: Deck, hand: Hand, requested: nat)
      returns (weight: Fraction)
    requires |hand.counts| == |deck.counts|
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    requires SumCounts(hand.counts, 0) == OpeningDraw(deck, requested)
    ensures weight.numerator == CountHandCombinations(deck, hand, 0)
    ensures weight.denominator == Binomial(DeckSize(deck), OpeningDraw(deck, requested))
  {
    var size := DeckSize(deck);
    var drawCount := OpeningDraw(deck, requested);

    var denominatorValue := Binomial(size, drawCount);
    BinomialPositive(size, drawCount);
    weight := Fraction(CountHandCombinations(deck, hand, 0), ToPositive(denominatorValue));
  }

  // Enumerate clamped opening compositions and return their exact weights in matching order.
  method EnumerateOpeningHandProbabilities(deck: Deck, requested: nat)
      returns (weights: seq<Fraction>)
  {
    var hands := StartingHands(deck, requested);
    weights := [];

    var index: nat := 0;
    while index < |hands|
      decreases |hands| - index
      invariant index <= |hands|
      invariant |weights| == index
    {
      var weight := OpeningHandProbability(deck, hands[index], requested);
      weights := weights + [weight];
      index := index + 1;
    }
  }
}
