include "Weighted.dfy"
include "Decks.dfy"

// Drawing one card without replacement: one branch per card type, weighted by
// its remaining copies. Any card game can use this to conserve its deals.
module Deal {
  import opened Weighted
  import Decks

  // When every possible draw leads to the same number of completions, the
  // completions before the draw are that number times the cards left.
  lemma DrawEach<T>(branches: seq<(nat, T)>, measure: T -> nat, counts: seq<nat>, each: nat)
    requires |branches| == |counts|
    requires forall i | 0 <= i < |counts| ::
      branches[i].0 == counts[i] && (counts[i] > 0 ==> measure(branches[i].1) == each)
    ensures Sum(branches, measure) == Decks.SumCounts(counts, 0) * each
  {
    SumConstant(branches, measure, each);
    CardsSum(branches, counts, |counts|);
    assert branches[..|counts|] == branches;
    Decks.SumCountsDecompose(counts, |counts|);
  }

  lemma CardsSum<T>(branches: seq<(nat, T)>, counts: seq<nat>, length: nat)
    requires length <= |counts| == |branches|
    requires forall i | 0 <= i < |counts| :: branches[i].0 == counts[i]
    ensures Sum(branches[..length], _ => 1) == Decks.SumPrefix(counts, length)
  {
    if length > 0 {
      CardsSum(branches, counts, length - 1);
      SumPrefixStep(branches, length - 1, _ => 1);
    }
  }
}
