include "MatchOpenings.dfy"
include "DrawFrontier.dfy"
include "SimpleMatch.dfy"

module MatchFrontier {
  import opened MatchPlay
  import opened MatchOpenings
  import opened Decks
  import opened DrawFrontier
  import NativeMap
  import opened SimpleMatch

  // All states in one layer have the same active seat and remaining library sizes.
  class Layer {
    const active: Side
    const skipDraw: bool
    const aRemaining: nat
    const bRemaining: nat
    const width: nat
    const rules: MatchRules
    const untapped: seq<nat>
    const table: NativeMap.MutableMap<LayerKey, nat>
    var keys: FrontierKeys<LayerKey>
    var count: nat

    constructor(side: Side, skip: bool, a: nat, b: nat, cardCount: nat, matchRules: MatchRules)
      ensures active == side && skipDraw == skip && aRemaining == a && bRemaining == b && width == cardCount
      ensures untapped == ZeroCounts(width) && rules == matchRules
      ensures fresh(table) && Complete() && keys.NoKeys? && Total() == 0 && count == 0
    {
      active := side;
      skipDraw := skip;
      aRemaining := a;
      bRemaining := b;
      width := cardCount;
      rules := matchRules;
      untapped := ZeroCounts(cardCount);
      table := new NativeMap.MutableMap<LayerKey, nat>();
      keys := NoKeys;
      count := 0;
      reveal Complete();
      reveal Valid();
      reveal Total();
    }

    ghost predicate ValidKey(key: MatchState)
      reads this
    {
      key.active == active && key.skipDraw == skipDraw &&
      PlayerWidth(key.a, width) && PlayerWidth(key.b, width) &&
      DeckSize(key.a.library) == aRemaining && DeckSize(key.b.library) == bRemaining &&
      (rules.OrdinaryRules? ==> Supports(key.a, rules) && Supports(key.b, rules))
    }

    function ActiveRemaining(): nat { if active == A then aRemaining else bRemaining }
    function DefendingRemaining(): nat { if active == A then bRemaining else aRemaining }

    // General keys restore full states. Ordinary keys retain the library's land
    // coordinate, so the other coordinate is determined by the layer.
    ghost predicate ValidCompactKey(key: LayerKey)
      reads this
    {
      if key.FullKey? then
        rules.GeneralRules? &&
        ValidKey(RestoreMatchKey(key.full, active, skipDraw, untapped))
      else
        rules.OrdinaryRules? &&
        OrdinaryBounds(key.ordinary.position, ActiveRemaining()) &&
        OrdinaryBounds(key.ordinary.defender, DefendingRemaining()) &&
        key.ordinary.tappedDefender <= key.ordinary.defender.creatures
    }

    function Encode(state: MatchState): LayerKey
      requires ValidKey(state)
      reads this
    {
      if rules.OrdinaryRules? then OrdinaryKey(OrdinaryKeyOf(state, rules)) else FullKey(MatchKeyOf(state))
    }

    lemma CompactKeyIsValid(state: MatchState)
      requires ValidKey(state) && untapped == ZeroCounts(width)
      ensures ValidCompactKey(Encode(state))
    {}

    opaque ghost predicate Valid()
      reads this, table
    {
      untapped == ZeroCounts(width) && DistinctKeys(keys) && KeysOf(keys) <= table.entries.Keys &&
      count == |KeysOf(keys)| &&
      forall key | key in table.entries :: ValidCompactKey(key) && table.entries[key] > 0
    }

    opaque ghost predicate Complete()
      reads this, table
    {
      Valid() && KeysOf(keys) == table.entries.Keys
    }

    opaque ghost function Total(): nat
      reads this, table
    {
      PendingWeight(keys, table.entries)
    }

    lemma CompleteIsValid()
      requires Complete()
      ensures Valid()
    {
      reveal Complete();
    }

    lemma ZeroWeightWhenEmpty()
      requires keys.NoKeys?
      ensures Total() == 0
    {
      reveal Total();
    }

    // Consume a pending state exactly once while retaining its table entry until the layer is dropped.
    method Take() returns (key: LayerKey, weight: nat)
      requires Valid() && !keys.NoKeys?
      modifies this
      ensures Valid() && ValidCompactKey(key) && weight > 0
      ensures key == old(keys.head) && keys == old(keys.tail)
      ensures old(Total()) == Total() + weight && count + 1 == old(count)
    {
      reveal Valid();
      reveal Total();
      key := keys.head;
      var found;
      found, weight := table.Get(key, 0);
      assert found;
      assert KeysOf(keys) == {key} + KeysOf(keys.tail);
      keys := keys.tail;
      count := count - 1;
    }

    // Encode an opening or general successor before inserting it.
    method Add(state: MatchState, amount: nat)
      requires Complete() && ValidKey(state)
      modifies this, table
      ensures Complete() && Total() == old(Total()) + amount
    {
      reveal Complete();
      reveal Valid();
      CompactKeyIsValid(state);
      AddKey(Encode(state), amount);
    }

    // Merge each weighted prefix into the exact resulting key.
    method {:isolate_assertions} AddKey(key: LayerKey, amount: nat)
      requires Complete() && ValidCompactKey(key)
      modifies this, table
      ensures Complete() && Total() == old(Total()) + amount
    {
      if amount == 0 { return; }
      reveal Complete();
      reveal Valid();
      reveal Total();
      var found, previous := table.Get(key, 0);
      ghost var before := table.entries;
      ghost var priorKeys := keys;
      assert previous == StoredWeight(before, key);
      IncreasePendingWeight(priorKeys, before, key, amount);
      table.Put(key, previous + amount);
      if !found {
        keys := KeyNode(key, keys);
        count := count + 1;
      }
      assert KeysOf(keys) == table.entries.Keys;
    }
  }

  // Seed every combination of physical openings into the same layer.
  method {:isolate_assertions} Seed(a: seq<WeightedPlayer>, b: seq<WeightedPlayer>,
      first: Side, aRemaining: nat, bRemaining: nat, width: nat, rules: MatchRules) returns (layer: Layer)
    requires forall opener <- a :: PlayerWidth(opener.player, width) && DeckSize(opener.player.library) == aRemaining && (rules.OrdinaryRules? ==> Supports(opener.player, rules))
    requires forall opener <- b :: PlayerWidth(opener.player, width) && DeckSize(opener.player.library) == bRemaining && (rules.OrdinaryRules? ==> Supports(opener.player, rules))
    ensures fresh(layer) && fresh(layer.table) && layer.Complete()
    ensures layer.active == first && layer.skipDraw && layer.aRemaining == aRemaining && layer.bRemaining == bRemaining && layer.width == width && layer.rules == rules
    ensures layer.Total() == OpeningMass(a) * OpeningMass(b)
  {
    layer := new Layer(first, true, aRemaining, bRemaining, width, rules);
    var i: nat := 0;
    while i < |a|
      invariant i <= |a| && layer.Complete()
      invariant layer.Total() == OpeningMass(a[..i]) * OpeningMass(b)
    {
      ghost var prior := OpeningMass(a[..i]);
      SeedAgainst(layer, a[i], b);
      OpeningMassConcat(a[..i], [a[i]]);
      assert a[..i] + [a[i]] == a[..i+1];
      calc {
        layer.Total();
      == prior * OpeningMass(b) + a[i].weight * OpeningMass(b);
      == { WeightedSum(0, OpeningMass(b), prior, a[i].weight); }
        (prior + a[i].weight) * OpeningMass(b);
      == OpeningMass(a[..i+1]) * OpeningMass(b);
      }
      i := i+1;
    }
    assert a[..i] == a;
  }

  // Add the opening pairs for one fixed A hand.
  method {:isolate_assertions} SeedAgainst(layer: Layer, a: WeightedPlayer, b: seq<WeightedPlayer>)
    requires layer.Complete() && layer.skipDraw
    requires PlayerWidth(a.player, layer.width) && DeckSize(a.player.library) == layer.aRemaining && (layer.rules.OrdinaryRules? ==> Supports(a.player, layer.rules))
    requires forall opener <- b :: PlayerWidth(opener.player, layer.width) && DeckSize(opener.player.library) == layer.bRemaining && (layer.rules.OrdinaryRules? ==> Supports(opener.player, layer.rules))
    modifies layer, layer.table
    ensures layer.Complete()
    ensures layer.Total() == old(layer.Total()) + a.weight * OpeningMass(b)
  {
    layer.CompleteIsValid();
    ghost var initial := layer.Total();
    var j: nat := 0;
    while j < |b|
      invariant j <= |b| && layer.Complete()
      invariant layer.Total() == initial + a.weight * OpeningMass(b[..j])
    {
      ghost var prior := OpeningMass(b[..j]);
      layer.Add(MatchState(a.player, b[j].player, layer.active, true), a.weight * b[j].weight);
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
