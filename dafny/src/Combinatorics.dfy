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
