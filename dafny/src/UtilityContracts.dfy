abstract module UtilityContracts {
  // Sum a suffix, with zero as the identity and the first count as its next term.
  function SumCounts(counts: seq<nat>, index: nat): (sum: nat)
    requires index <= |counts|
    ensures index == |counts| ==> sum == 0
    ensures index < |counts| ==> sum == counts[index] + SumCounts(counts, index + 1)
    decreases |counts| - index

  // Sum a prefix, extending it by the final count.
  function SumPrefix(counts: seq<nat>, length: nat): (sum: nat)
    requires length <= |counts|
    ensures length == 0 ==> sum == 0
    ensures length > 0 ==> sum == SumPrefix(counts, length - 1) + counts[length - 1]
    decreases length

  // Equal suffixes have equal sums even if the preceding entries differ.
  lemma EqualSuffixSum(left: seq<nat>, right: seq<nat>, index: nat)
    requires index <= |left| && index <= |right|
    requires left[index..] == right[index..]
    ensures SumCounts(left, index) == SumCounts(right, index)
    decreases |left| - index

  // Equal prefixes have equal sums even if the following entries differ.
  lemma EqualPrefixSum(left: seq<nat>, right: seq<nat>, length: nat)
    requires length <= |left| && length <= |right|
    requires left[..length] == right[..length]
    ensures SumPrefix(left, length) == SumPrefix(right, length)
    decreases length

  // Return the lower or higher operand, respectively.
  function Min(a: int, b: int): (result: int)
    ensures result == (if a <= b then a else b)

  function Max(a: int, b: int): (result: int)
    ensures result == (if a >= b then a else b)

  // Accumulate a sequence in order, starting at init.
  function FoldLeft<A, T>(step: (A, T) -> A, init: A, values: seq<T>): A
}
