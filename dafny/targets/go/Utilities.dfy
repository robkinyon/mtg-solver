module TargetUtilities refines UtilityContracts {
  import Seq = Std.Collections.Seq
  import Math = Std.Math

  // Add two natural counts as the operation passed to the standard folds.
  function AddCounts(left: nat, right: nat): nat { left + right }

  opaque function SumCounts ...
  {
    if index == |counts| then 0 else
      reveal SumCounts();
      Seq.LemmaSliceOfSlice(counts, index, |counts|, 1, |counts| - index);
      Seq.FoldRight<nat, nat>(AddCounts, counts[index..], 0)
  }

  opaque function SumPrefix ...
  {
    if length == 0 then 0 else
      reveal SumPrefix();
      assert counts[..length] == counts[..length - 1] + [counts[length - 1]];
      Seq.LemmaFoldLeftDistributesOverConcat<nat, nat>(
        AddCounts, 0, counts[..length - 1], [counts[length - 1]]);
      Seq.FoldLeft<nat, nat>(AddCounts, 0, counts[..length])
  }

  lemma EqualSuffixSum ...
  {
    reveal SumCounts();
  }

  lemma EqualPrefixSum ...
  {
    reveal SumPrefix();
  }

  function Min ... { Math.Min(a, b) }

  function Max ... { Math.Max(a, b) }

  function FoldLeft ... { Seq.FoldLeft(step, init, values) }
}
