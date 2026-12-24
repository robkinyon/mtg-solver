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
      expect counts[i] % divisor == 0, "a deal count is not a multiple of the opening orders";
      quotients := quotients + [counts[i] / divisor];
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
      var rest := SumCounts(quotients, index + 1);
      assert (quotients[index] + rest) * divisor == quotients[index] * divisor + rest * divisor;
    }
  }
}
