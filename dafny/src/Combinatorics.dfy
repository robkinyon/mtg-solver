module CombinatoricsKernel {
  function Factorial(n: nat): nat
    decreases n
  {
    if n == 0 then 1 else n * Factorial(n - 1)
  }

  function Binomial(n: nat, k: nat): nat
    requires k <= n
    decreases n
  {
    if k == 0 || k == n then
      1
    else
      Binomial(n - 1, k - 1) + Binomial(n - 1, k)
  }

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

  lemma FactorialTableAt(table: seq<nat>, n: nat)
    requires n < |table|
    requires FactorialTableIsExact(table)
    ensures table[n] == Factorial(n)
  {
    reveal FactorialTableIsExact();
  }

  predicate BinomialRowIsExact(row: seq<nat>, n: nat, maximumK: nat)
  {
    |row| == maximumK + 1 &&
    forall k | 0 <= k <= n && k <= maximumK :: row[k] == Binomial(n, k)
  }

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
      var limit := if n <= maximumK then n else maximumK;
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

  function TotalCombinationsTwoTypes(n: nat, a: nat): nat
    requires a <= n
  {
    Binomial(n, a)
  }

  method FactorialTest()
  {
    assert Factorial(0) == 1;
    assert Factorial(5) == 120;
  }

  method BinomialTest()
  {
    assert Binomial(5, 2) == 10;
    assert Binomial(6, 3) == 20;
  }
}
