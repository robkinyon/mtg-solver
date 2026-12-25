include "Weighted.dfy"
include "Decks.dfy"
include "Combinatorics.dfy"
include "NativeMap.dfy"

// Drawing without replacement: one branch per card type, weighted by its
// remaining copies. Any card game can use this to deal and to conserve deals.
module Deal {
  import opened Weighted
  import opened Decks
  import opened Combinatorics
  import NativeMap

  // The cards drawn so far and the cards still in the library.
  datatype Opening = Opening(hand: seq<nat>, library: Deck)

  function Undealt(deck: Deck): Opening { Opening(ZeroCounts(|deck.counts|), deck) }

  // A state reached by drawing `drawn` cards from the deck.
  ghost predicate Fits(deck: Deck, drawn: nat, dealt: Opening)
  {
    |dealt.hand| == |dealt.library.counts| == |deck.counts| &&
    DeckSize(dealt.library) + drawn == DeckSize(deck)
  }

  // Every way to draw one more card.
  function Draws(dealt: Opening): (branches: seq<(nat, Opening)>)
    ensures |branches| == |dealt.library.counts|
  {
    var counts := dealt.library.counts;
    seq(|counts|, i requires 0 <= i < |counts| =>
      if counts[i] == 0 || |dealt.hand| != |counts| then (0, dealt)
      else (counts[i], Opening(dealt.hand[i := dealt.hand[i] + 1], RemoveAvailableCard(dealt.library, i))))
  }

  lemma DrawsFit(deck: Deck, drawn: nat, dealt: Opening)
    requires Fits(deck, drawn, dealt)
    ensures forall p <- Draws(dealt) :: p.0 > 0 ==> Fits(deck, drawn + 1, p.1)
  {}

  // The specification of dealing: draw k cards one at a time, in every order,
  // and value each result with f.
  ghost function DealValue(dealt: Opening, k: nat, f: Opening -> nat): nat
    decreases k, 0
  {
    if k == 0 then f(dealt) else Sum(Draws(dealt), Drawn(k - 1, f))
  }

  ghost function Drawn(k: nat, f: Opening -> nat): Opening -> nat
    decreases k, 1
  {
    dealt => DealValue(dealt, k, f)
  }

  // The number of orders of the cards still in the library.
  ghost function LibraryOrders(dealt: Opening): nat { Factorial(DeckSize(dealt.library)) }

  // Every order of the whole library belongs to exactly one sequence of draws.
  lemma DealsAreOrders(dealt: Opening, k: nat)
    requires |dealt.hand| == |dealt.library.counts| && k <= DeckSize(dealt.library)
    ensures DealValue(dealt, k, LibraryOrders) == LibraryOrders(dealt)
    decreases k
  {
    if k > 0 {
      var counts := dealt.library.counts;
      var branches := Draws(dealt);
      var n := DeckSize(dealt.library);
      forall i | 0 <= i < |counts| && counts[i] > 0
        ensures Drawn(k - 1, LibraryOrders)(branches[i].1) == Factorial(n - 1)
      {
        DealsAreOrders(branches[i].1, k - 1);
      }
      DrawEach(branches, Drawn(k - 1, LibraryOrders), counts, Factorial(n - 1));
    }
  }

  // Draw a hand one card at a time, merging equal hands after every draw. Each
  // weight counts the ordered draws that give that hand. Hands are listed
  // heaviest first, so that a budget can keep a leading part.
  method Hands(deck: Deck, draw: nat) returns (openers: seq<(nat, Opening)>)
    requires draw <= DeckSize(deck)
    ensures forall p <- openers :: Fits(deck, draw, p.1)
    ensures forall f: Opening -> nat :: Sum(openers, f) == DealValue(Undealt(deck), draw, f)
    ensures Sum(openers, LibraryOrders) == Factorial(DeckSize(deck))
  {
    var layer := new NativeMap.WeightMap<Opening>();
    layer.AddWeight(Undealt(deck), 1);
    forall f: Opening -> nat
      ensures MapSum(layer.entries, Drawn(draw, f)) == DealValue(Undealt(deck), draw, f)
    {
      Add(map[], Undealt(deck), 1, Drawn(draw, f));
      Empty(Drawn(draw, f));
    }
    for drawn := 0 to draw
      invariant fresh(layer)
      invariant forall s <- layer.entries :: Fits(deck, drawn, s)
      invariant forall f: Opening -> nat ::
        MapSum(layer.entries, Drawn(draw - drawn, f)) == DealValue(Undealt(deck), draw, f)
    {
      layer := DrawLayer(deck, layer, drawn, draw - drawn - 1);
    }
    openers := HeaviestFirst(deck, draw, layer);
    forall f: Opening -> nat
      ensures Sum(openers, f) == DealValue(Undealt(deck), draw, f)
    {
      assert Drawn(0, f) == Drawn(draw - draw, f);
    }
    DealsAreOrders(Undealt(deck), draw);
  }

  // Empty a layer into a list, filling from the back as the lightest comes out.
  method HeaviestFirst(deck: Deck, draw: nat, layer: NativeMap.WeightMap<Opening>)
      returns (openers: seq<(nat, Opening)>)
    requires forall s <- layer.entries :: Fits(deck, draw, s)
    modifies layer
    ensures forall p <- openers :: Fits(deck, draw, p.1)
    ensures forall f: Opening -> nat :: Sum(openers, f) == old(MapSum(layer.entries, Drawn(0, f)))
  {
    // Fill an array: appending one at a time nests sequences too deeply for Rust.
    // The initializer keeps Rust from dropping uninitialized slots.
    var listed: array<(nat, Opening)> := new (nat, Opening)[layer.Size()](_ => (0, Undealt(deck)));
    var at := listed.Length;
    while at > 0
      invariant 0 <= at <= listed.Length && |layer.entries| == at
      invariant forall s <- layer.entries :: Fits(deck, draw, s)
      invariant forall p <- listed[at..] :: Fits(deck, draw, p.1)
      invariant forall f: Opening -> nat ::
        Sum(listed[at..], f) + MapSum(layer.entries, Drawn(0, f)) == old(MapSum(layer.entries, Drawn(0, f)))
    {
      ghost var before := layer.entries;
      ghost var filled := listed[at..];
      var dealt, weight := layer.TakeLightest();
      at := at - 1;
      listed[at] := (weight, dealt);
      assert listed[at..] == [(weight, dealt)] + filled;
      assert before.Keys == layer.entries.Keys + {dealt};
      forall f: Opening -> nat
        ensures Sum(listed[at..], f) + MapSum(layer.entries, Drawn(0, f)) == old(MapSum(layer.entries, Drawn(0, f)))
      {
        Remove(before, dealt, Drawn(0, f));
        SumConcat([(weight, dealt)], filled, f);
        assert [(weight, dealt)][..0] == [];
        assert Sum([(weight, dealt)], f) == weight * f(dealt);
        assert Drawn(0, f)(dealt) == f(dealt);
      }
    }
    openers := listed[..];
    assert openers == listed[at..];
    forall f: Opening -> nat
      ensures Sum(openers, f) == old(MapSum(layer.entries, Drawn(0, f)))
    {
      Empty(Drawn(0, f));
    }
  }

  // Replace every dealt state by its draws, with `after` draws still to come.
  method DrawLayer(deck: Deck, layer: NativeMap.WeightMap<Opening>, drawn: nat, after: nat)
      returns (next: NativeMap.WeightMap<Opening>)
    requires forall s <- layer.entries :: Fits(deck, drawn, s)
    modifies layer
    ensures fresh(next) && forall s <- next.entries :: Fits(deck, drawn + 1, s)
    ensures forall f: Opening -> nat ::
      MapSum(next.entries, Drawn(after, f)) == old(MapSum(layer.entries, Drawn(after + 1, f)))
  {
    next := new NativeMap.WeightMap<Opening>();
    forall f: Opening -> nat
      ensures MapSum(next.entries, Drawn(after, f)) == 0
    {
      Empty(Drawn(after, f));
    }
    while !layer.Empty()
      invariant layer != next
      invariant forall s <- layer.entries :: Fits(deck, drawn, s)
      invariant forall s <- next.entries :: Fits(deck, drawn + 1, s)
      invariant forall f: Opening -> nat ::
        MapSum(layer.entries, Drawn(after + 1, f)) + MapSum(next.entries, Drawn(after, f)) ==
        old(MapSum(layer.entries, Drawn(after + 1, f)))
      decreases |layer.entries|
    {
      ghost var before := layer.entries;
      var dealt, weight := layer.TakeWeight();
      assert Fits(deck, drawn, dealt);
      var branches := Draws(dealt);
      DrawsFit(deck, drawn, dealt);
      MergeDraws(deck, drawn + 1, weight, branches, next);
      forall f: Opening -> nat
        ensures MapSum(layer.entries, Drawn(after + 1, f)) + MapSum(next.entries, Drawn(after, f)) ==
          old(MapSum(layer.entries, Drawn(after + 1, f)))
      {
        Remove(before, dealt, Drawn(after + 1, f));
        assert Drawn(after + 1, f)(dealt) == Sum(branches, Drawn(after, f));
      }
    }
    forall f: Opening -> nat
      ensures MapSum(next.entries, Drawn(after, f)) == old(MapSum(layer.entries, Drawn(after + 1, f)))
    {
      Empty(Drawn(after + 1, f));
    }
  }

  // Add the draws from one state, whose weight scales each branch.
  method MergeDraws(deck: Deck, drawn: nat, weight: nat, branches: seq<(nat, Opening)>,
      next: NativeMap.WeightMap<Opening>)
    requires forall p <- branches :: p.0 > 0 ==> Fits(deck, drawn, p.1)
    requires forall s <- next.entries :: Fits(deck, drawn, s)
    modifies next
    ensures forall s <- next.entries :: Fits(deck, drawn, s)
    ensures forall m: Opening -> nat ::
      MapSum(next.entries, m) == old(MapSum(next.entries, m)) + weight * Sum(branches, m)
  {
    for i := 0 to |branches|
      invariant forall s <- next.entries :: Fits(deck, drawn, s)
      invariant forall m: Opening -> nat ::
        MapSum(next.entries, m) == old(MapSum(next.entries, m)) + weight * Sum(branches[..i], m)
    {
      var (copies, child) := branches[i];
      assert branches[i] in branches;
      ghost var entries := next.entries;
      var amount := weight * copies;
      if amount > 0 {
        next.AddWeight(child, amount);
      }
      forall m: Opening -> nat
        ensures MapSum(next.entries, m) == old(MapSum(next.entries, m)) + weight * Sum(branches[..i+1], m)
      {
        SumPrefixStep(branches, i, m);
        if amount > 0 {
          Add(entries, child, amount, m);
        }
        var sum := Sum(branches[..i], m);
        // Nonlinear steps are left to a lemma with nothing else in scope.
        ScaleStep(weight, sum, copies, m(child));
      }
    }
    assert branches[..|branches|] == branches;
  }

  // When every possible draw leads to the same number of completions, the
  // completions before the draw are that number times the cards left.
  lemma DrawEach<T>(branches: seq<(nat, T)>, measure: T -> nat, counts: seq<nat>, each: nat)
    requires |branches| == |counts|
    requires forall i | 0 <= i < |counts| ::
      branches[i].0 == counts[i] && (counts[i] > 0 ==> measure(branches[i].1) == each)
    ensures Sum(branches, measure) == SumCounts(counts, 0) * each
  {
    SumConstant(branches, measure, each);
    CardsSum(branches, counts, |counts|);
    assert branches[..|counts|] == branches;
    SumCountsDecompose(counts, |counts|);
  }

  lemma CardsSum<T>(branches: seq<(nat, T)>, counts: seq<nat>, length: nat)
    requires length <= |counts| == |branches|
    requires forall i | 0 <= i < |counts| :: branches[i].0 == counts[i]
    ensures Sum(branches[..length], _ => 1) == SumPrefix(counts, length)
  {
    if length > 0 {
      CardsSum(branches, counts, length - 1);
      SumPrefixStep(branches, length - 1, _ => 1);
    }
  }
}
