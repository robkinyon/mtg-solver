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
    requires |deck.counts| == CardCount
    requires |hand.counts| == CardCount
    requires forall i | 0 <= i < CardCount :: hand.counts[i] <= deck.counts[i]
  {
    var size := DeckSize(deck);
    var drawCount := OpeningDraw(deck, requested);

    assert drawCount <= size;
    var denominatorValue := Binomial(size, drawCount);
    BinomialPositive(size, drawCount);
    weight := Fraction(
      Binomial(deck.counts[0], hand.counts[0]) *
        Binomial(deck.counts[1], hand.counts[1]),
      ToPositive(denominatorValue)
    );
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
