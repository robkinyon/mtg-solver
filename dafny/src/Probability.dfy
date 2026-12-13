include "Deck.dfy"
include "Combinatorics.dfy"

module ProbabilityKernel {
  import opened DeckKernel
  import opened CombinatoricsKernel

  type PositiveNat = x: nat | x > 0 witness 1

  datatype Fraction = Fraction(numerator: nat, denominator: PositiveNat)

  function ToPositive(value: nat): PositiveNat
    requires value > 0
  {
    value
  }

  function HandWays(deck: Deck, hand: Hand, index: nat): nat
    requires |deck.counts| == |hand.counts|
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    requires index <= |deck.counts|
  {
    DeckHandWeight(deck.counts, hand.counts, index)
  }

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

  method OpeningHandFraction(deck: Deck, hand: Hand, requested: nat)
      returns (weight: Fraction)
    requires |hand.counts| == |deck.counts|
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    ensures weight.numerator == HandWays(deck, hand, 0)
    ensures weight.denominator == Binomial(DeckSize(deck), OpeningDraw(deck, requested))
  {
    var size := DeckSize(deck);
    var drawCount := OpeningDraw(deck, requested);

    assert drawCount <= size;
    var denominatorValue := Binomial(size, drawCount);
    BinomialPositive(size, drawCount);
    weight := Fraction(HandWays(deck, hand, 0), ToPositive(denominatorValue));
  }

  method OpeningHandWeights(deck: Deck, requested: nat)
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
      var weight := OpeningHandFraction(deck, hands[index], requested);
      weights := weights + [weight];
      index := index + 1;
    }
  }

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

  method OpeningHandNormalizationTest()
  {
    var deck := Deck([1, 1]);
    var firstTypeHand := Hand([1, 0]);
    var secondTypeHand := Hand([0, 1]);

    var firstTypeWeight := OpeningHandFraction(deck, firstTypeHand, 1);
    var secondTypeWeight := OpeningHandFraction(deck, secondTypeHand, 1);
    var sum := Add(firstTypeWeight, secondTypeWeight);

    assert firstTypeWeight.numerator == 1;
    assert firstTypeWeight.denominator == 2;
    assert secondTypeWeight.numerator == 1;
    assert secondTypeWeight.denominator == 2;
    assert sum.numerator == 4;
    assert sum.denominator == 4;
  }

  method FractionTest()
  {
    var half := Fraction(1, ToPositive(2));
    var quarter := Fraction(1, ToPositive(4));

    var sum := Add(half, quarter);
    assert sum.numerator == 6;
    assert sum.denominator == 8;

    var product := Multiply(half, quarter);
    assert product.numerator == 1;
    assert product.denominator == 8;
  }
}
