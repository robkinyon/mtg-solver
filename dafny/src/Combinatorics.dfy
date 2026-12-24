module Combinatorics {
  // Define the number of permutations of n distinct cards, including one empty permutation.
  function Factorial(n: nat): (value: nat)
    ensures value > 0
    decreases n
  {
    if n == 0 then 1 else n * Factorial(n - 1)
  }

  // Factorials from zero through maximum, computed once per analysis.
  function Factorials(maximum: nat): (table: seq<nat>)
    ensures |table| == maximum + 1
    ensures forall n | 0 <= n <= maximum :: table[n] == Factorial(n)
  {
    seq(maximum + 1, n requires 0 <= n => Factorial(n))
  }

  // Reassociate three factors.
  lemma AssociateWeights(scale: nat, first: nat, second: nat)
    ensures scale * first * second == scale * (first * second)
  {}
}
