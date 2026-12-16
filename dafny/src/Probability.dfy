include "Deck.dfy"
include "Combinatorics.dfy"

module ProbabilityKernel {
  import opened DeckKernel
  import opened CombinatoricsKernel

  type PositiveNat = x: nat | x > 0 witness 1

  datatype Fraction = Fraction(numerator: nat, denominator: PositiveNat)

  // Construct a positive denominator from a natural number known to be nonzero.
  function ToPositive(value: nat): PositiveNat
    requires value > 0
  {
    value
  }

  // Count the physical choices that realize the hand coordinates from index onward.
  function HandWays(deck: Deck, hand: Hand, index: nat): nat
    requires |deck.counts| == |hand.counts|
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    requires index <= |deck.counts|
    decreases |deck.counts| - index
  {
    if index == |deck.counts| then 1 else
      Binomial(deck.counts[index], hand.counts[index]) * HandWays(deck, hand, index + 1)
  }

  // Multiply two exact fractions, leaving numerator and denominator unreduced.
  method Multiply(left: Fraction, right: Fraction)
      returns (product: Fraction)
    ensures product.numerator == left.numerator * right.numerator
    ensures product.denominator == left.denominator * right.denominator
  {
    product := Fraction(
      left.numerator * right.numerator,
      ToPositive(left.denominator * right.denominator)
    );
  }

  // Add two exact fractions over the product of their denominators without reducing.
  method Add(left: Fraction, right: Fraction)
      returns (sum: Fraction)
    ensures sum.numerator ==
      left.numerator * right.denominator + right.numerator * left.denominator
    ensures sum.denominator == left.denominator * right.denominator
  {
    sum := Fraction(
      left.numerator * right.denominator + right.numerator * left.denominator,
      ToPositive(left.denominator * right.denominator)
    );
  }

  // Weight a supplied composition against the total number of clamped opening subsets. The caller
  // supplies a composition of the requested draw size.
  method OpeningHandFraction(deck: Deck, hand: Hand, requested: nat)
      returns (weight: Fraction)
    requires |hand.counts| == |deck.counts|
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    requires SumCounts(hand.counts, 0) == OpeningDraw(deck, requested)
    ensures weight.numerator == HandWays(deck, hand, 0)
    ensures weight.denominator == Binomial(DeckSize(deck), OpeningDraw(deck, requested))
  {
    var size := DeckSize(deck);
    var drawCount := OpeningDraw(deck, requested);

    var denominatorValue := Binomial(size, drawCount);
    BinomialPositive(size, drawCount);
    weight := Fraction(HandWays(deck, hand, 0), ToPositive(denominatorValue));
  }

  // Fold exact addition over a sequence of fractions, with zero over one as the identity.
  method SumFractions(fractions: seq<Fraction>)
      returns (sum: Fraction)
  {
    sum := Fraction(0, ToPositive(1));
    var index: nat := 0;

    while index < |fractions|
      decreases |fractions| - index
      invariant index <= |fractions|
    {
      sum := Add(sum, fractions[index]);
      index := index + 1;
    }
  }


}
