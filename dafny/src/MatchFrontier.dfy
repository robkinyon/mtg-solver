include "MatchOpenings.dfy"
include "MatchReference.dfy"
include "DrawFrontier.dfy"

module MatchFrontier {
  import opened MatchPlay
  import opened MatchOpenings
  import opened Decks
  import opened DrawFrontier
  import NativeMap
  import TurnEngine
  import opened MatchReference
  import WeightedMapProofs

  // All states in one layer have the same active seat and remaining library sizes.
  class Layer {
    const active: Side
    const skipDraw: bool
    const aRemaining: nat
    const bRemaining: nat
    const width: nat
    const untapped: seq<nat>
    const table: NativeMap.WeightMap<MatchKey>

    constructor(side: Side, skip: bool, a: nat, b: nat, cardCount: nat)
      ensures active == side && skipDraw == skip && aRemaining == a && bRemaining == b && width == cardCount
      ensures untapped == ZeroCounts(width)
      ensures fresh(table) && Valid() && Empty() && Total() == 0
    {
      active := side;
      skipDraw := skip;
      aRemaining := a;
      bRemaining := b;
      width := cardCount;
      untapped := ZeroCounts(cardCount);
      table := new NativeMap.WeightMap<MatchKey>();
      reveal Valid();
      reveal Total();
    }

    ghost predicate ValidKey(key: MatchState)
      reads this
    {
      key.active == active && key.skipDraw == skipDraw && CanonicalActive(key) &&
      PlayerWidth(key.a, width) && PlayerWidth(key.b, width) &&
      DeckSize(key.a.library) == aRemaining && DeckSize(key.b.library) == bRemaining
    }

    // Restore the active fields supplied by this layer before checking the state.
    opaque ghost predicate ValidCompactKey(key: MatchKey)
      reads this
    {
      ValidKey(RestoreMatchKey(key, active, skipDraw, untapped))
    }

    opaque ghost predicate Valid()
      reads this, table
    {
      untapped == ZeroCounts(width) &&
      forall key | key in table.entries :: ValidCompactKey(key) && table.entries[key] > 0
    }

    function Empty(): bool
      reads table
      ensures Empty() <==> table.entries == map[]
      ensures Empty() ==> Total() == 0
    {
      reveal Total();
      table.Empty()
    }

    function Count(): nat
      reads table
      ensures Count() == |table.entries|
    { table.Size() }

    opaque ghost function Total(): nat
      reads table
    { table.total }

    ghost function OutcomeValue(cards: seq<TurnEngine.CardBehavior>,lookahead: nat,winner: Side): nat
      reads table
      requires forall i | 0 <= i < |cards| :: cards[i].cardIndex()==i
    { WeightedMapProofs.Value(table.entries,MatchMeasure(active,skipDraw,width,cards,lookahead,winner)) }

    // Consume a pending state exactly once.
    method Take() returns (key: MatchKey, weight: nat)
      requires Valid() && !Empty()
      modifies table
      ensures Valid() && ValidCompactKey(key) && weight > 0
      ensures old(Total()) == Total() + weight && Count() + 1 == old(Count())
      ensures key in old(table.entries) && weight == old(table.entries)[key] && table.entries == old(table.entries)-{key}
    {
      reveal Valid();
      reveal Total();
      key, weight := table.TakeWeight();
    }

    // Encode an opening or successor before inserting it.
    method Add(state: MatchState, amount: nat)
      requires Valid() && ValidKey(state)
      modifies table
      ensures Valid() && Total() == old(Total()) + amount
      ensures amount==0 ==> table.entries==old(table.entries)
      ensures amount>0 ==> table.entries==old(table.entries)[MatchKeyOf(state) := (if MatchKeyOf(state) in old(table.entries) then old(table.entries)[MatchKeyOf(state)] else 0)+amount]
    {
      reveal Valid();
      if amount == 0 { return; }
      reveal ValidCompactKey();
      RestoreCanonical(state);
      assert untapped == ZeroCounts(|Seat(state, state.active).hand|);
      assert RestoreMatchKey(MatchKeyOf(state), active, skipDraw, untapped) == state;
      reveal Total();
      table.AddWeight(MatchKeyOf(state), amount);
    }
  }

  // Seed every combination of physical openings into the same layer.
  method {:isolate_assertions} Seed(a: seq<WeightedPlayer>, b: seq<WeightedPlayer>,
      first: Side, aRemaining: nat, bRemaining: nat, width: nat, ghost cards: seq<TurnEngine.CardBehavior>, ghost lookahead: nat) returns (layer: Layer)
    requires width==|cards| && forall i | 0 <= i < |cards| :: cards[i].cardIndex()==i
    requires forall opener <- a :: PlayerWidth(opener.player, width) && DeckSize(opener.player.library) == aRemaining && opener.player.tapped == ZeroCounts(width) && opener.player.readySources == []
    requires forall opener <- b :: PlayerWidth(opener.player, width) && DeckSize(opener.player.library) == bRemaining && opener.player.tapped == ZeroCounts(width) && opener.player.readySources == []
    ensures fresh(layer) && fresh(layer.table) && layer.Valid()
    ensures layer.active == first && layer.skipDraw && layer.aRemaining == aRemaining && layer.bRemaining == bRemaining && layer.width == width
    ensures layer.Total() == OpeningMass(a) * OpeningMass(b)
    ensures forall winner: Side :: layer.OutcomeValue(cards,lookahead,winner)==OpeningPairs(a,b,first,cards,lookahead,winner,|a|)
  {
    layer := new Layer(first, true, aRemaining, bRemaining, width);
    ghost var perA := OpeningMass(b);
    assert layer.table.entries==map[];
    forall winner: Side ensures layer.OutcomeValue(cards,lookahead,winner)==0
    { WeightedMapProofs.Empty(MatchMeasure(first,true,width,cards,lookahead,winner)); }
    var i: nat := 0;
    while i < |a|
      invariant i <= |a| && layer.Valid()
      invariant layer.Total() == OpeningMass(a[..i]) * perA
      invariant forall winner: Side :: layer.OutcomeValue(cards,lookahead,winner)==OpeningPairs(a,b,first,cards,lookahead,winner,i)
    {
      ghost var prior := OpeningMass(a[..i]);
      SeedAgainst(layer, a[i], b,cards,lookahead);
      OpeningMassConcat(a[..i], [a[i]]);
      assert a[..i] + [a[i]] == a[..i+1];
      calc {
        layer.Total();
      == prior * perA + a[i].weight * perA;
      == perA * prior + perA * a[i].weight;
      == { WeightedSum(0, perA, prior, a[i].weight); }
        perA * (prior + a[i].weight);
      == (prior + a[i].weight) * perA;
      == OpeningMass(a[..i+1]) * perA;
      }
      i := i+1;
    }
    assert a[..i] == a;
  }

  // Add the opening pairs for one fixed A hand.
  method {:isolate_assertions} SeedAgainst(layer: Layer, a: WeightedPlayer, b: seq<WeightedPlayer>, ghost cards: seq<TurnEngine.CardBehavior>, ghost lookahead: nat)
    requires layer.Valid() && layer.skipDraw
    requires layer.width==|cards| && forall i | 0 <= i < |cards| :: cards[i].cardIndex()==i
    requires PlayerWidth(a.player, layer.width) && DeckSize(a.player.library) == layer.aRemaining && a.player.tapped == ZeroCounts(layer.width) && a.player.readySources == []
    requires forall opener <- b :: PlayerWidth(opener.player, layer.width) && DeckSize(opener.player.library) == layer.bRemaining && opener.player.tapped == ZeroCounts(layer.width) && opener.player.readySources == []
    modifies layer.table
    ensures layer.Valid()
    ensures layer.Total() == old(layer.Total()) + a.weight * OpeningMass(b)
    ensures forall winner: Side :: layer.OutcomeValue(cards,lookahead,winner)==old(layer.OutcomeValue(cards,lookahead,winner))+OpeningAgainst(a,b,layer.active,cards,lookahead,winner,|b|)
  {
    ghost var initial := layer.Total();
    var j: nat := 0;
    while j < |b|
      invariant j <= |b| && layer.Valid()
      invariant layer.Total() == initial + a.weight * OpeningMass(b[..j])
      invariant forall winner: Side :: (layer.OutcomeValue(cards,lookahead,winner)==old(layer.OutcomeValue(cards,lookahead,winner))+OpeningAgainst(a,b,layer.active,cards,lookahead,winner,j))
    {
      ghost var prior := OpeningMass(b[..j]);
      var state := MatchState(a.player,b[j].player,layer.active,true);
      var amount := a.weight*b[j].weight;
      ghost var entries := layer.table.entries;
      layer.Add(state,amount);
      forall winner: Side
        ensures layer.OutcomeValue(cards,lookahead,winner)==old(layer.OutcomeValue(cards,lookahead,winner))+OpeningAgainst(a,b,layer.active,cards,lookahead,winner,j+1)
      {
        var measure := MatchMeasure(layer.active,true,layer.width,cards,lookahead,winner);
        RestoreCanonical(state);
        assert measure(MatchKeyOf(state))==MatchSuffixCount(state,cards,lookahead,winner);
        if amount>0 { WeightedMapProofs.Add(entries,MatchKeyOf(state),amount,measure); }
      }
      OpeningMassConcat(b[..j], [b[j]]);
      assert b[..j] + [b[j]] == b[..j+1];
      calc {
        layer.Total();
      == initial + a.weight * prior + a.weight * b[j].weight;
      == { WeightedSum(initial, a.weight, prior, b[j].weight); }
        initial + a.weight * (prior + b[j].weight);
      == initial + a.weight * OpeningMass(b[..j+1]);
      }
      j := j+1;
    }
    assert b[..j] == b;
  }
}
