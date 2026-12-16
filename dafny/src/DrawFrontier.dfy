include "Lookahead.dfy"
include "Combinatorics.dfy"
include "NativeMap.dfy"

module DrawFrontier {
  import opened Decks
  import opened Combinatorics
  import opened TurnEngine
  import opened Lookahead
  import Utilities = TargetUtilities
  import NativeMap

  datatype DrawState = DrawState(state: GameState, remaining: seq<nat>)
  datatype FrontierKeys = NoKeys | KeyNode(head: DrawState, tail: FrontierKeys)

  // View the pending linked list as a set so the proof can compare it with the table domain.
  ghost function KeysOf(keys: FrontierKeys): set<DrawState>
  {
    if keys.NoKeys? then {} else {keys.head} + KeysOf(keys.tail)
  }

  // Require each pending state to occur once, so draining the list processes each weight once.
  ghost predicate DistinctKeys(keys: FrontierKeys)
  {
    keys.NoKeys? || (keys.head !in KeysOf(keys.tail) && DistinctKeys(keys.tail))
  }

  // Treat an absent state as weight zero in the specification of an insertion.
  ghost function StoredWeight(weights: map<DrawState, nat>, key: DrawState): nat
  {
    if key in weights then weights[key] else 0
  }

  // Sum just the pending keys. Their weights can outlive the keys in the table as a layer drains.
  ghost function PendingWeight(keys: FrontierKeys, weights: map<DrawState, nat>): nat
  {
    if keys.NoKeys? then 0 else
      StoredWeight(weights, keys.head) + PendingWeight(keys.tail, weights)
  }

  // Show that updating one table slot changes the pending sum once if its key is present.
  lemma IncreasePendingWeight(keys: FrontierKeys, weights: map<DrawState, nat>,
                              key: DrawState, amount: nat)
    requires DistinctKeys(keys)
    ensures PendingWeight(keys, weights[key := StoredWeight(weights, key) + amount]) ==
      PendingWeight(keys, weights) + (if key in KeysOf(keys) then amount else 0)
  {
    if !keys.NoKeys? {
      IncreasePendingWeight(keys.tail, weights, key, amount);
    }
  }

  // The hash table merges weights. Dafny keeps the list of unique keys so
  // iterating a completed layer needs no additional native operations.
  class Frontier {
    const turn: nat
    const remaining: nat
    const cardCount: nat
    const table: NativeMap.MutableMap<DrawState, nat>
    var keys: FrontierKeys

    // Create an empty layer at a fixed turn and remaining-card count, with a fresh table.
    constructor(atTurn: nat, cardsRemaining: nat, width: nat)
      ensures turn == atTurn && remaining == cardsRemaining && cardCount == width
      ensures fresh(table) && Complete() && keys.NoKeys? && Total() == 0
    {
      turn := atTurn;
      remaining := cardsRemaining;
      cardCount := width;
      table := new NativeMap.MutableMap<DrawState, nat>();
      keys := NoKeys;
      reveal Valid();
      reveal Complete();
      reveal Total();
    }

    // Check that a key belongs to this layer and its count vectors match the card catalog width.
    ghost predicate ValidKey(key: DrawState)
      reads this
    {
      key.state.turn == turn &&
      |key.state.hand| == cardCount && |key.state.permanents| == cardCount &&
      |key.remaining| == cardCount && Decks.SumCounts(key.remaining, 0) == remaining
    }

    // Check that every pending key has a positive table weight. Drained keys may remain in the table.
    opaque ghost predicate Valid()
      reads this, table
    {
      DistinctKeys(keys) && KeysOf(keys) <= table.entries.Keys &&
      forall key | key in table.entries :: ValidKey(key) && table.entries[key] > 0
    }

    // Count weighted prefixes still pending in the layer. A factorial converts them to complete deals.
    opaque ghost function Total(): nat
      reads this, table
    {
      PendingWeight(keys, table.entries)
    }

    // Expose the zero case of the opaque pending sum when the layer has drained.
    lemma ZeroWeightWhenEmpty()
      requires keys.NoKeys?
      ensures Total() == 0
    {
      reveal Total();
    }

    // Read the next key and its weight, then unlink it from the pending list without changing the table.
    method Take() returns (key: DrawState, weight: nat)
      requires Valid() && !keys.NoKeys?
      modifies this
      ensures Valid() && ValidKey(key) && weight > 0
      ensures key == old(keys.head) && keys == old(keys.tail)
      ensures old(Total()) == Total() + weight
    {
      reveal Valid();
      reveal Total();
      key := keys.head;
      var found;
      found, weight := table.Get(key, 0);
      assert found;
      // Release each key node now; dropping an entire linked list in Rust
      // would recursively release the nodes and could overflow the stack.
      keys := keys.tail;
    }

    // Require the pending list to contain every table key while the layer accepts new weights.
    opaque ghost predicate Complete()
      reads this, table
    {
      Valid() && KeysOf(keys) == table.entries.Keys
    }

    // Expose the validity needed to consume a layer after all its weights have been inserted.
    lemma CompleteIsValid()
      requires Complete()
      ensures Valid()
    {
      reveal Complete();
    }

    // Accumulate a positive prefix weight for one state, linking a new key only on its first insertion.
    method Add(key: DrawState, amount: nat)
      requires Complete() && ValidKey(key) && amount > 0
      modifies this, table
      ensures Complete() && Total() == old(Total()) + amount
      ensures table.entries == old(table.entries)[key := StoredWeight(old(table.entries), key) + amount]
    {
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
      }
      assert KeysOf(keys) == table.entries.Keys;
    }
  }

  // Take one branch per available card type and run the following turn.
  // Multiply the prefix weight by the number of remaining physical copies before merging.
  method {:isolate_assertions} ExpandDraws(key: DrawState, weight: nat, cards: seq<CardBehavior>, next: Frontier, lookahead: nat)
    requires weight > 0
    requires |key.remaining| == |cards|
    requires |key.state.hand| == |cards| && |key.state.permanents| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires next.Complete() && next.cardCount == |cards|
    requires next.turn == key.state.turn + 1
    requires next.remaining + 1 == Decks.SumCounts(key.remaining, 0)
    modifies next, next.table
    ensures next.Complete()
    ensures next.Total() == old(next.Total()) + weight * Decks.SumCounts(key.remaining, 0)
  {
    ghost var initial := next.Total();
    for i: nat := 0 to |key.remaining|
      invariant next.Complete()
      invariant next.Total() == initial + weight * Decks.SumPrefix(key.remaining, i)
    {
      ghost var previous := next.Total();
      if key.remaining[i] > 0 {
        var afterDeck, drew := DrawCard(Deck(key.remaining), i);
        assert drew;
        var afterDraw := cards[i].addToHand(key.state);
        assert afterDraw.turn == key.state.turn;
        var afterTurn := RunPlannedTurn(afterDraw, cards, Utilities.Min(lookahead, next.remaining) as nat);
        var nextKey := DrawState(afterTurn, afterDeck.counts);
        var amount := weight * key.remaining[i];
        assert next.ValidKey(nextKey);
        assert amount > 0;
        next.Add(nextKey, amount);
      }
      calc {
        next.Total();
      == previous + weight * key.remaining[i];
      == initial + weight * Decks.SumPrefix(key.remaining, i) + weight * key.remaining[i];
      == initial + weight * (Decks.SumPrefix(key.remaining, i) + key.remaining[i]);
      == initial + weight * Decks.SumPrefix(key.remaining, i + 1);
      }
    }
    Decks.SumCountsDecompose(key.remaining, |key.remaining|);
    assert Decks.SumCounts(key.remaining, |key.remaining|) == 0;
  }

  // Show that one draw with n choices followed by any order of the remaining cards preserves the weight.
  lemma ScaleFactorialStep(n: nat, weight: nat)
    requires n > 0
    ensures weight * Factorial(n) == weight * n * Factorial(n - 1)
  {
    assert Factorial(n) == n * Factorial(n - 1);
    AssociateWeights(weight, n, Factorial(n - 1));
  }

  // Drain the current layer into finalized outcome weights and a new layer of continuing states.
  // A terminal win counts all orders of its unused cards, even though play has already ended.
  method {:isolate_assertions} AdvanceFrontier(current: Frontier, cards: seq<CardBehavior>, factorials: seq<nat>, lookahead: nat)
      returns (next: Frontier, wins: nat, exhausted: nat)
    requires current.Valid() && current.cardCount == |cards|
    requires current.remaining < |factorials| && FactorialTableIsExact(factorials)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    modifies current
    ensures current.Valid() && current.keys.NoKeys?
    ensures fresh(next) && fresh(next.table) && next.Valid()
    ensures next.cardCount == current.cardCount && next.turn == current.turn + 1
    ensures next.remaining == (if current.remaining > 0 then current.remaining - 1 else 0)
    ensures current.remaining == 0 ==> next.keys.NoKeys?
    ensures wins + exhausted + next.Total() * Factorial(next.remaining) ==
      old(current.Total()) * Factorial(current.remaining)
  {
    ghost var initial := current.Total();
    var n := current.remaining;
    var nextRemaining := if n > 0 then n - 1 else 0;
    next := new Frontier(current.turn + 1, nextRemaining, |cards|);
    FactorialTableAt(factorials, n);
    var suffixWeight := factorials[n];
    wins, exhausted := 0, 0;
    while !current.keys.NoKeys?
      decreases current.keys
      invariant current.Valid()
      invariant next.Complete()
      invariant n == 0 ==> next.keys.NoKeys?
      invariant wins + exhausted + next.Total() * Factorial(nextRemaining) +
        current.Total() * Factorial(n) == initial * Factorial(n)
    {
      ghost var before := current.Total();
      ghost var finalized := wins + exhausted;
      ghost var future := next.Total();
      var key, weight := current.Take();
      assert before == weight + current.Total();
      if key.state.life == 0 {
        wins := wins + weight * suffixWeight;
      } else if n == 0 {
        exhausted := exhausted + weight;
      } else {
        ExpandDraws(key, weight, cards, next, lookahead);
        assert next.Total() == future + weight * n;
        calc {
          next.Total() * Factorial(nextRemaining);
          == (future + weight * n) * Factorial(nextRemaining);
          == { WeightedSum(0, Factorial(nextRemaining), future, weight * n); }
             future * Factorial(nextRemaining) + weight * n * Factorial(nextRemaining);
          == { ScaleFactorialStep(n, weight); }
             future * Factorial(nextRemaining) + weight * Factorial(n);
        }
      }
      assert wins + exhausted + next.Total() * Factorial(nextRemaining) ==
        finalized + future * Factorial(nextRemaining) + weight * Factorial(n);
      calc {
        before * Factorial(n);
        == (weight + current.Total()) * Factorial(n);
        == { WeightedSum(0, Factorial(n), weight, current.Total()); }
           weight * Factorial(n) + current.Total() * Factorial(n);
      }
    }
    current.ZeroWeightWhenEmpty();
    next.CompleteIsValid();
  }

  // Reassociate the three factors when matching the enumerator contract with the sum specification.
  lemma AssociateWeights(scale: nat, first: nat, second: nat)
    ensures scale * first * second == scale * (first * second)
  {}

  // Combine two contributions under a common scale in conservation and enumeration proofs.
  lemma WeightedSum(initial: nat, weight: nat, first: nat, second: nat)
    ensures initial + weight * first + weight * second == initial + weight * (first + second)
  {}
}
