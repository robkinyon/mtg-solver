module Combinatorics {
  import Utilities = TargetUtilities

  // Define the number of permutations of n distinct cards, including one empty permutation.
  function Factorial(n: nat): (value: nat)
    ensures value > 0
    decreases n
  {
    if n == 0 then 1 else n * Factorial(n - 1)
  }

  // Define the number of unordered k-card subsets of n physical cards using Pascal’s recurrence.
  function Binomial(n: nat, k: nat): nat
    requires k <= n
    decreases n
  {
    if k == 0 || k == n then
      1
    else
      Binomial(n - 1, k - 1) + Binomial(n - 1, k)
  }

  // Relate every stored entry to the factorial definition while hiding the quantifier from ordinary
  // callers.
  opaque predicate FactorialTableIsExact(table: seq<nat>)
  {
    forall n | 0 <= n < |table| :: table[n] == Factorial(n)
  }

  // Build exact prefix products once for all draw suffix sizes.
  method BuildFactorialTable(maximum: nat) returns (table: seq<nat>)
    ensures |table| == maximum + 1
    ensures FactorialTableIsExact(table)
  {
    var values := new nat[maximum + 1](i => 0);
    values[0] := 1;
    for n: nat := 1 to maximum + 1
      invariant forall i | 0 <= i < n :: values[i] == Factorial(i)
    {
      values[n] := n * values[n - 1];
    }
    table := values[..];
    reveal FactorialTableIsExact();
  }

  // Expose the exact meaning of one in-range factorial table entry to the verifier.
  lemma FactorialTableAt(table: seq<nat>, n: nat)
    requires n < |table|
    requires FactorialTableIsExact(table)
    ensures table[n] == Factorial(n)
  {
    reveal FactorialTableIsExact();
  }

  // Describe the valid entries of a bounded Pascal row. Columns greater than n have no
  // specification.
  predicate BinomialRowIsExact(row: seq<nat>, n: nat, maximumK: nat)
  {
    |row| == maximumK + 1 &&
    forall k | 0 <= k <= n && k <= maximumK :: row[k] == Binomial(n, k)
  }

  // Relate all stored rows to their indices and shared column bound without automatically unfolding
  // the quantifier.
  opaque predicate BinomialTableIsExact(table: seq<seq<nat>>, maximumK: nat)
  {
    forall n | 0 <= n < |table| :: BinomialRowIsExact(table[n], n, maximumK)
  }

  // The opening draw bounds the number of choices needed from each population.
  method BuildBinomialTable(maximumN: nat, maximumK: nat)
    returns (table: seq<seq<nat>>)
    ensures |table| == maximumN + 1
    ensures BinomialTableIsExact(table, maximumK)
  {
    var rows := new seq<nat>[maximumN + 1](i => []);
    for n: nat := 0 to maximumN + 1
      invariant forall i | 0 <= i < n :: BinomialRowIsExact(rows[i], i, maximumK)
    {
      var values := new nat[maximumK + 1](i => 0);
      var previous := if n == 0 then [] else rows[n - 1];
      if n > 0 {
        assert BinomialRowIsExact(previous, n - 1, maximumK);
      }
      var limit := Utilities.Min(n, maximumK) as nat;
      for k: nat := 0 to limit + 1
        modifies values
        invariant forall j | 0 <= j < k :: values[j] == Binomial(n, j)
      {
        if k == 0 || k == n {
          values[k] := 1;
        } else {
          values[k] := previous[k - 1] + previous[k];
          assert previous[k - 1] == Binomial(n - 1, k - 1);
          assert previous[k] == Binomial(n - 1, k);
        }
        assert values[k] == Binomial(n, k);
      }
      rows[n] := values[..];
      assert BinomialRowIsExact(rows[n], n, maximumK);
    }
    table := rows[..];
    reveal BinomialTableIsExact();
  }

  // Establish the width and exact value needed for one Pascal table lookup.
  lemma BinomialTableAt(table: seq<seq<nat>>, maximumK: nat, n: nat, k: nat)
    requires n < |table|
    requires k <= n && k <= maximumK
    requires BinomialTableIsExact(table, maximumK)
    ensures k < |table[n]|
    ensures table[n][k] == Binomial(n, k)
  {
    reveal BinomialTableIsExact();
    assert BinomialRowIsExact(table[n], n, maximumK);
  }

  // Prove that choosing an admissible number of cards yields at least one subset.
  lemma BinomialPositive(n: nat, k: nat)
    requires k <= n
    ensures Binomial(n, k) > 0
    decreases n
  {
    if k == 0 || k == n {
      // Boundary case.
    } else {
      BinomialPositive(n - 1, k - 1);
      BinomialPositive(n - 1, k);
    }
  }

  // Preserve the pending and finalized mass after consuming a weighted entry.
  lemma PreserveMass(previous: nat, updated: nat, scale: nat, before: nat,
      consumed: nat, after: nat, initial: nat)
    requires before == consumed + after
    requires updated == previous + consumed * scale
    requires previous + before * scale == initial
    ensures updated + after * scale == initial
  {
    WeightedSum(previous, scale, consumed, after);
  }

  // Transfer one weighted branch from the unresolved recurrence into the result.
  lemma PreserveBranch(previous: nat, updated: nat, weight: nat, copies: nat,
      continuation: nat, remaining: nat, branches: nat, total: nat)
    requires branches == copies * continuation + remaining
    requires updated == previous + weight * copies * continuation
    requires previous + weight * branches == total
    ensures updated + weight * remaining == total
  {
    AssociateWeights(weight, copies, continuation);
    WeightedSum(previous, weight, copies * continuation, remaining);
  }

  // Combine the contributions of two partitions of the same outcomes.
  lemma SumPartitions(leftA: nat, leftB: nat, rightA: nat, rightB: nat, left: nat, right: nat)
    requires leftA + leftB == left
    requires rightA + rightB == right
    ensures (leftA + rightA) + (leftB + rightB) == left + right
  {}

  // Distribute a common product of two factors over two weights.
  lemma ProductSum(first: nat, second: nat, scale: nat, unit: nat)
    ensures first * scale * unit + second * scale * unit == (first + second) * scale * unit
  {
    AssociateWeights(first, scale, unit);
    AssociateWeights(second, scale, unit);
    AssociateWeights(first + second, scale, unit);
    WeightedSum(0, scale * unit, first, second);
  }

  // Reassociate the three factors when matching the enumerator contract with the sum specification.
  lemma AssociateWeights(scale: nat, first: nat, second: nat)
    ensures scale * first * second == scale * (first * second)
  {}

  // Combine two contributions under a common scale in conservation and enumeration proofs.
  lemma WeightedSum(initial: nat, weight: nat, first: nat, second: nat)
    ensures initial + weight * first + weight * second == initial + weight * (first + second)
  {}
}
