include "Decks.dfy"

module ExactFractions {
  import opened Decks

  type PositiveNat = x: nat | x > 0 witness 1

  datatype Fraction = Fraction(numerator: nat, denominator: PositiveNat)

  // Construct a positive denominator from a natural number known to be nonzero.
  function ToPositive(value: nat): PositiveNat
    requires value > 0
  {
    value
  }

  // The sum of two counts scales to the sum of their scaled values.
  lemma ScaledTotal(first: nat, second: nat, divisor: nat, scaledFirst: nat, scaledSecond: nat)
    requires first * divisor == scaledFirst && second * divisor == scaledSecond
    ensures (first + second) * divisor == scaledFirst + scaledSecond
  {
    assert (first + second) * divisor == first * divisor + second * divisor;
  }

  // A value bracketed by two scaled counts stays bracketed once both are
  // divided by the common factor.
  lemma ScaledBounds(count: nat, unknown: nat, divisor: nat, value: nat, lower: nat, missing: nat)
    requires count * divisor == lower && unknown * divisor == missing
    requires lower <= value <= lower + missing
    ensures count * divisor <= value <= (count + unknown) * divisor
  {
    assert (count + unknown) * divisor == count * divisor + unknown * divisor;
  }

  // Divide a factor that one count must contain out of it.
  method ExactQuotient(count: nat, divisor: PositiveNat) returns (quotient: nat)
    ensures quotient * divisor == count
    ensures count == 0 ==> quotient == 0
  {
    expect count % divisor == 0, "a deal count is not a multiple of the opening orders";
    quotient := count / divisor;
  }

  // Divide a factor that every count must contain out of all of them. A
  // remainder would mean a miscount, so it stops the program.
  method ExactQuotients(counts: seq<nat>, divisor: PositiveNat) returns (quotients: seq<nat>)
    ensures |quotients| == |counts|
    ensures forall i | 0 <= i < |counts| :: quotients[i] * divisor == counts[i]
    ensures SumCounts(quotients, 0) * divisor == SumCounts(counts, 0)
  {
    quotients := [];
    for i := 0 to |counts|
      invariant |quotients| == i
      invariant forall j | 0 <= j < i :: quotients[j] * divisor == counts[j]
    {
      var quotient := ExactQuotient(counts[i], divisor);
      quotients := quotients + [quotient];
    }
    ScaledSum(quotients, counts, divisor, 0);
  }

  lemma ScaledSum(quotients: seq<nat>, counts: seq<nat>, divisor: nat, index: nat)
    requires |quotients| == |counts| && index <= |counts|
    requires forall i | 0 <= i < |counts| :: quotients[i] * divisor == counts[i]
    ensures SumCounts(quotients, index) * divisor == SumCounts(counts, index)
    decreases |counts| - index
  {
    if index < |counts| {
      ScaledSum(quotients, counts, divisor, index + 1);
      // Nonlinear steps are left to a lemma with nothing else in scope.
      ScaledTotal(quotients[index], SumCounts(quotients, index + 1), divisor,
        counts[index], SumCounts(counts, index + 1));
    }
  }
}
