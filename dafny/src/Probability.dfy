include "Deck.dfy"
include "Combinatorics.dfy"

module ProbabilityKernel {
  import opened DeckKernel
  import opened CombinatoricsKernel

  datatype Fraction = Fraction(numerator: nat, denominator: nat)

  method Multiply(left: Fraction, right: Fraction)
      returns (product: Fraction)
    requires left.denominator > 0
    requires right.denominator > 0
    ensures product.numerator == left.numerator * right.numerator
    ensures product.denominator == left.denominator * right.denominator
    ensures product.denominator > 0
  {
    product := Fraction(
      left.numerator * right.numerator,
      left.denominator * right.denominator
    );
  }

  method Add(left: Fraction, right: Fraction)
      returns (sum: Fraction)
    requires left.denominator > 0
    requires right.denominator > 0
    ensures sum.numerator ==
      left.numerator * right.denominator + right.numerator * left.denominator
    ensures sum.denominator == left.denominator * right.denominator
    ensures sum.denominator > 0
  {
    sum := Fraction(
      left.numerator * right.denominator + right.numerator * left.denominator,
      left.denominator * right.denominator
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

    weight := Fraction(
      Binomial(deck.counts[0], hand.counts[0]) *
        Binomial(deck.counts[1], hand.counts[1]),
      Binomial(size, drawCount)
    );
  }

  method FractionTest()
  {
    var half := Fraction(1, 2);
    var quarter := Fraction(1, 4);

    var sum := Add(half, quarter);
    assert sum.numerator == 6;
    assert sum.denominator == 8;

    var product := Multiply(half, quarter);
    assert product.numerator == 1;
    assert product.denominator == 8;
  }
}
