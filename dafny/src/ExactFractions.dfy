module ExactFractions {
  import Utilities = TargetUtilities

  type PositiveNat = x: nat | x > 0 witness 1

  datatype Fraction = Fraction(numerator: nat, denominator: PositiveNat)

  // Construct a positive denominator from a natural number known to be nonzero.
  function ToPositive(value: nat): PositiveNat
    requires value > 0
  {
    value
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
  opaque function Add(left: Fraction, right: Fraction): (sum: Fraction)
    ensures sum.numerator ==
      left.numerator * right.denominator + right.numerator * left.denominator
    ensures sum.denominator == left.denominator * right.denominator
  {
    Fraction(
      left.numerator * right.denominator + right.numerator * left.denominator,
      ToPositive(left.denominator * right.denominator)
    )
  }

  // Fold exact addition over a sequence of fractions, with zero over one as the identity.
  function SumFractions(fractions: seq<Fraction>): Fraction
  {
    Utilities.FoldLeft(Add, Fraction(0, ToPositive(1)), fractions)
  }
}
