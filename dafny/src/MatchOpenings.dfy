include "MatchPlay.dfy"
include "OpeningHandSeeding.dfy"

module MatchOpenings {
  import opened MatchPlay
  import opened Decks
  import opened OpeningHandSeeding
  import opened OpeningHandWeights
  import opened Combinatorics
  import DrawFrontier
  import Utilities = TargetUtilities

  datatype WeightedPlayer = WeightedPlayer(player: Player, weight: nat)

  // Sum physical multiplicities over an opening list.
  function OpeningMass(openers: seq<WeightedPlayer>): nat
  {
    if |openers| == 0 then 0 else openers[0].weight + OpeningMass(openers[1..])
  }

  // Concatenating groups of openings adds their physical multiplicities.
  lemma OpeningMassConcat(left: seq<WeightedPlayer>, right: seq<WeightedPlayer>)
    ensures OpeningMass(left + right) == OpeningMass(left) + OpeningMass(right)
  {
    if |left| > 0 {
      assert (left + right)[0] == left[0];
      assert (left + right)[1..] == left[1..] + right;
      OpeningMassConcat(left[1..], right);
    } else {
      assert left + right == right;
    }
  }

  // Independent specification of all opening compositions, in catalog order.
  ghost function ReferenceOpenings(deck: Deck,draw: nat,life: nat,index: nat,left: nat,hand: seq<nat>,weight: nat): seq<WeightedPlayer>
    requires PartialHand(deck,draw,index,left,hand)
    ensures forall opener <- ReferenceOpenings(deck,draw,life,index,left,hand,weight) :: PlayerWidth(opener.player,|deck.counts|)
    decreases |deck.counts|-index, 1, 0
  {
    if index == |deck.counts| then
      if left == 0 then [WeightedPlayer(OpenPlayer(deck,Hand(hand),life),weight)] else []
    else ReferenceOpeningRange(deck,draw,life,index,left,hand,weight,Utilities.Min(deck.counts[index],left) as nat+1)
  }

  ghost function ReferenceOpeningRange(deck: Deck,draw: nat,life: nat,index: nat,left: nat,hand: seq<nat>,weight: nat,end: nat): seq<WeightedPlayer>
    requires PartialHand(deck,draw,index,left,hand) && index < |deck.counts|
    requires end <= deck.counts[index]+1 && end <= left+1
    ensures forall opener <- ReferenceOpeningRange(deck,draw,life,index,left,hand,weight,end) :: PlayerWidth(opener.player,|deck.counts|)
    decreases |deck.counts|-index, 0, end
  {
    if end == 0 then [] else
      var count := end-1;
      SumCountsUpdate(hand,0,index,count);
      ReferenceOpeningRange(deck,draw,life,index,left,hand,weight,count)+
      ReferenceOpenings(deck,draw,life,index+1,left-count,hand[index := count],weight*Binomial(deck.counts[index],count))
  }

  ghost function ReferencePlayers(deck: Deck,requested: nat,life: nat): (openers: seq<WeightedPlayer>)
    ensures forall opener <- openers :: PlayerWidth(opener.player,|deck.counts|)
  {
    var draw := OpeningDraw(deck,requested);
    ReferenceOpenings(deck,draw,life,0,draw,ZeroCounts(|deck.counts|),1)
  }

  // Produce one seat per opening composition, with its number of physical opening subsets.
  method OpeningPlayers(deck: Deck, requested: nat, life: nat) returns (openers: seq<WeightedPlayer>)
    ensures openers == ReferencePlayers(deck,requested,life)
    ensures OpeningMass(openers) == Binomial(DeckSize(deck), OpeningDraw(deck, requested))
    ensures forall opener <- openers :: (PlayerWidth(opener.player, |deck.counts|) &&
      DeckSize(opener.player.library) + OpeningDraw(deck, requested) == DeckSize(deck) &&
      opener.player.tapped == ZeroCounts(|deck.counts|) && opener.player.readySources == [])
  {
    var draw := OpeningDraw(deck, requested);
    var binomials := BuildBinomialTable(DeckSize(deck), draw);
    var hand := ZeroCounts(|deck.counts|);
    AllZeroSum(hand, 0);
    openers := CompleteOpenings(deck, draw, life, binomials, 0, draw, hand, 1);
    VectorWeightIsChoose(deck.counts, 0, draw);
  }

  // Visit each allowed count for the next card type and multiply its binomial weight.
  method {:isolate_assertions} CompleteOpenings(deck: Deck, draw: nat, life: nat,
      binomials: seq<seq<nat>>, index: nat, left: nat, hand: seq<nat>, weight: nat)
      returns (openers: seq<WeightedPlayer>)
    requires draw <= DeckSize(deck) < |binomials| && BinomialTableIsExact(binomials, draw)
    requires PartialHand(deck, draw, index, left, hand)
    ensures openers == ReferenceOpenings(deck,draw,life,index,left,hand,weight)
    ensures OpeningMass(openers) == weight * VectorWeight(deck.counts, index, left)
    ensures forall opener <- openers :: (PlayerWidth(opener.player, |deck.counts|) &&
      DeckSize(opener.player.library) + draw == DeckSize(deck) &&
      opener.player.tapped == ZeroCounts(|deck.counts|) && opener.player.readySources == [])
    decreases |deck.counts| - index
  {
    openers := [];
    if index == |deck.counts| {
      if left == 0 {
        var player := OpenPlayer(deck, Hand(hand), life);
        SumCountsPointwiseAdd(player.library.counts, hand, deck.counts, 0);
        openers := [WeightedPlayer(player, weight)];
      }
      return;
    }

    SumCountsDecompose(deck.counts, index);
    assert deck.counts[index] <= SumCounts(deck.counts, index);
    var population := deck.counts[index];
    assert population <= DeckSize(deck);
    var limit := Utilities.Min(population, left) as nat;
    for count: nat := 0 to limit + 1
      invariant openers == ReferenceOpeningRange(deck,draw,life,index,left,hand,weight,count)
      invariant OpeningMass(openers) == weight * VectorWeightRange(deck.counts, index, left, 0, count)
      invariant forall opener <- openers :: (PlayerWidth(opener.player, |deck.counts|) &&
        DeckSize(opener.player.library) + draw == DeckSize(deck) &&
      opener.player.tapped == ZeroCounts(|deck.counts|) && opener.player.readySources == [])
    {
      var nextHand := hand[index := count];
      SumCountsUpdate(hand, 0, index, count);
      assert hand[index] == 0;
      assert SumCounts(nextHand, 0) + (left - count) == draw;
      BinomialTableAt(binomials, draw, population, count);
      var nextWeight := weight * binomials[population][count];
      var group := CompleteOpenings(deck, draw, life, binomials, index + 1, left - count, nextHand, nextWeight);

      VectorWeightRangeSplit(deck.counts, index, left, 0, count, count + 1);
      VectorWeightRangeFirstSplit(deck.counts, index, left, count, count + 1);
      ghost var prefix := VectorWeightRange(deck.counts, index, left, 0, count);
      ghost var tail := VectorWeight(deck.counts, index + 1, left - count);
      ghost var choices := Binomial(population, count);
      calc {
        OpeningMass(openers + group);
      == { OpeningMassConcat(openers, group); }
        weight * prefix + weight * choices * tail;
      == { DrawFrontier.AssociateWeights(weight, choices, tail); }
        weight * prefix + weight * (choices * tail);
      == { DrawFrontier.WeightedSum(0, weight, prefix, choices * tail); }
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
