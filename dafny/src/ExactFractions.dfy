module ExactFractions {
  type PositiveNat = x: nat | x > 0 witness 1

  datatype Fraction = Fraction(numerator: nat, denominator: PositiveNat)

  // Construct a positive denominator from a natural number known to be nonzero.
  function ToPositive(value: nat): PositiveNat
    requires value > 0
  {
    value
  }
}
