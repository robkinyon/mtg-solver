module TargetUtilities refines UtilityContracts {
  opaque function SumCounts ...
  {
    if index == |counts| then 0 else counts[index] + SumCounts(counts, index + 1)
  }

  opaque function SumPrefix ...
  {
    if length == 0 then 0 else SumPrefix(counts, length - 1) + counts[length - 1]
  }

  lemma EqualSuffixSum ...
  {
    if index < |left| {
      assert left[index] == right[index];
      assert left[index + 1..] == right[index + 1..];
      EqualSuffixSum(left, right, index + 1);
    } else {
      assert index == |right|;
    }
  }

  lemma EqualPrefixSum ...
  {
    if length > 0 {
      assert left[length - 1] == right[length - 1];
      assert left[..length - 1] == right[..length - 1];
      EqualPrefixSum(left, right, length - 1);
    }
  }

  function Min ... { if a <= b then a else b }

  function Max ... { if a >= b then a else b }

  function FoldLeft ... { FoldFrom(step, init, values, 0) }

  // Use a tail-recursive index walk to accumulate without allocating sequence slices.
  function FoldFrom<A, T>(step: (A, T) -> A, init: A, values: seq<T>, index: nat): A
    requires index <= |values|
    decreases |values| - index
  {
    if index == |values| then init
    else FoldFrom(step, step(init, values[index]), values, index + 1)
  }
}
