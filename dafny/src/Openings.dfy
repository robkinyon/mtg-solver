include "Decks.dfy"
include "OpeningHandWeights.dfy"
include "Weighted.dfy"

// Opening hands by composition, each weighted by its number of physical subsets.
module Openings {
  import opened Decks
  import opened OpeningHandWeights
  import opened Combinatorics
  import opened Weighted
  import Utilities

  datatype Opening = Opening(hand: seq<nat>, library: Deck)

  ghost predicate Fits(deck: Deck, draw: nat, opening: Opening)
  {
    |opening.hand| == |opening.library.counts| == |deck.counts| &&
    DeckSize(opening.library) + draw == DeckSize(deck)
  }

  // Independent specification of all opening compositions, in catalog order.
  ghost function ReferenceOpenings(deck: Deck, draw: nat, index: nat, left: nat, hand: seq<nat>,
      weight: nat): seq<(nat, Opening)>
    requires PartialHand(deck,draw,index,left,hand)
    decreases |deck.counts|-index, 1, 0
  {
    if index == |deck.counts| then
      if left == 0 then [(weight, Opening(hand, RemoveOpeningHand(deck, Hand(hand))))] else []
    else ReferenceOpeningRange(deck,draw,index,left,hand,weight,Utilities.Min(deck.counts[index],left) as nat+1)
  }

  ghost function ReferenceOpeningRange(deck: Deck, draw: nat, index: nat, left: nat, hand: seq<nat>,
      weight: nat, end: nat): seq<(nat, Opening)>
    requires PartialHand(deck,draw,index,left,hand) && index < |deck.counts|
    requires end <= deck.counts[index]+1 && end <= left+1
    decreases |deck.counts|-index, 0, end
  {
    if end == 0 then [] else
      var count := end-1;
      SumCountsUpdate(hand,0,index,count);
      ReferenceOpeningRange(deck,draw,index,left,hand,weight,count)+
      ReferenceOpenings(deck,draw,index+1,left-count,hand[index := count],weight*Binomial(deck.counts[index],count))
  }

  ghost function Reference(deck: Deck, requested: nat): seq<(nat, Opening)>
  {
    var draw := OpeningDraw(deck,requested);
    ReferenceOpenings(deck,draw,0,draw,ZeroCounts(|deck.counts|),1)
  }

  // List every opening composition and the total number of opening subsets.
  method Enumerate(deck: Deck, requested: nat) returns (openers: seq<(nat, Opening)>, mass: nat)
    ensures openers == Reference(deck,requested)
    ensures mass == Sum(openers, _ => 1) == Binomial(DeckSize(deck), OpeningDraw(deck, requested))
    ensures forall p <- openers :: Fits(deck, OpeningDraw(deck, requested), p.1)
  {
    var draw := OpeningDraw(deck, requested);
    var binomials := BuildBinomialTable(DeckSize(deck), draw);
    var hand := ZeroCounts(|deck.counts|);
    openers := Complete(deck, draw, binomials, 0, draw, hand, 1);
    VectorWeightIsChoose(deck.counts, 0, draw);
    BinomialTableAt(binomials, draw, DeckSize(deck), draw);
    mass := binomials[DeckSize(deck)][draw];
  }

  // Visit each allowed count for the next card type and multiply its binomial weight.
  method {:isolate_assertions} Complete(deck: Deck, draw: nat, binomials: seq<seq<nat>>,
      index: nat, left: nat, hand: seq<nat>, weight: nat)
      returns (openers: seq<(nat, Opening)>)
    requires draw <= DeckSize(deck) < |binomials| && BinomialTableIsExact(binomials, draw)
    requires PartialHand(deck, draw, index, left, hand)
    ensures openers == ReferenceOpenings(deck,draw,index,left,hand,weight)
    ensures Sum(openers, _ => 1) == weight * VectorWeight(deck.counts, index, left)
    ensures forall p <- openers :: Fits(deck, draw, p.1)
    decreases |deck.counts| - index
  {
    openers := [];
    if index == |deck.counts| {
      if left == 0 {
        var library := RemoveOpeningHand(deck, Hand(hand));
        SumCountsPointwiseAdd(library.counts, hand, deck.counts, 0);
        openers := [(weight, Opening(hand, library))];
        assert Sum(openers, _ => 1) == weight;
      }
      return;
    }

    SumCountsDecompose(deck.counts, index);
    assert deck.counts[index] <= SumCounts(deck.counts, index);
    var population := deck.counts[index];
    assert population <= DeckSize(deck);
    var limit := Utilities.Min(population, left) as nat;
    for count: nat := 0 to limit + 1
      invariant openers == ReferenceOpeningRange(deck,draw,index,left,hand,weight,count)
      invariant Sum(openers, _ => 1) == weight * VectorWeightRange(deck.counts, index, left, 0, count)
      invariant forall p <- openers :: Fits(deck, draw, p.1)
    {
      var nextHand := hand[index := count];
      SumCountsUpdate(hand, 0, index, count);
      assert hand[index] == 0;
      assert SumCounts(nextHand, 0) + (left - count) == draw;
      BinomialTableAt(binomials, draw, population, count);
      var nextWeight := weight * binomials[population][count];
      var group := Complete(deck, draw, binomials, index + 1, left - count, nextHand, nextWeight);

      VectorWeightRangeSplit(deck.counts, index, left, 0, count, count + 1);
      VectorWeightRangeFirstSplit(deck.counts, index, left, count, count + 1);
      ghost var prefix := VectorWeightRange(deck.counts, index, left, 0, count);
      ghost var tail := VectorWeight(deck.counts, index + 1, left - count);
      ghost var choices := Binomial(population, count);
      calc {
        Sum(openers + group, _ => 1);
      == { SumConcat(openers, group, _ => 1); }
        weight * prefix + weight * choices * tail;
      == { AssociateWeights(weight, choices, tail); }
        weight * prefix + weight * (choices * tail);
      == { WeightedSum(0, weight, prefix, choices * tail); }
        weight * (prefix + choices * tail);
      == weight * VectorWeightRange(deck.counts, index, left, 0, count + 1);
      }
      openers := openers + group;
    }
    if limit < population {
      assert limit == left;
      VectorWeightRangeCompletePrefix(deck.counts, index, left, limit + 1);
    }
  }
}
