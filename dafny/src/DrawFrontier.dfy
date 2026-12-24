include "Lookahead.dfy"
include "Combinatorics.dfy"
include "NativeMap.dfy"
include "Progress.dfy"
include "ParallelTurns.dfy"
include "DealOutcomes.dfy"
include "WeightedMapProofs.dfy"

module DrawFrontier {
  import opened Decks
  import opened Combinatorics
  import opened TurnEngine
  import opened Lookahead
  import Utilities
  import NativeMap
  import opened Progress
  import ParallelTurns
  import opened DealOutcomes
  import WeightedMapProofs

  datatype DrawState = DrawState(state: GameState, remaining: seq<nat>)
  datatype WeightedDraw = WeightedDraw(key: DrawState, weight: nat)

  ghost predicate DrawWidth(key: DrawState, cards: seq<EngineCard>)
  { |key.state.hand| == |key.state.permanents| == |key.remaining| == |cards| }

  // Reference transition for one physical draw, with the same bounded forecast as play.
  opaque function DrawSuccessor(key: DrawState, cards: seq<EngineCard>, strategy: Strategy, lookahead: nat, i: nat): (next: DrawState)
    requires DrawWidth(key,cards) && i < |cards| && key.remaining[i] > 0
    ensures DrawWidth(next,cards) && Decks.SumCounts(next.remaining,0) + 1 == Decks.SumCounts(key.remaining,0)
    ensures next.state.turn == key.state.turn + 1
    ensures next.remaining == key.remaining[i := key.remaining[i]-1]
    ensures next.state == RunPlannedTurn(AddDrawnCardToHand(key.state,i),cards,strategy,Utilities.Min(lookahead,Decks.SumCounts(next.remaining,0)) as nat)
  {
    var left := RemoveAvailableCard(Deck(key.remaining),i).counts;
    var state := RunPlannedTurn(AddDrawnCardToHand(key.state,i), cards, strategy, Utilities.Min(lookahead,Decks.SumCounts(left,0)) as nat);
    DrawState(state,left)
  }

  // Count the physical suffixes leading to one outcome, independently of aggregation.
  opaque function SuffixCount(key: DrawState, cards: seq<EngineCard>, strategy: Strategy, lookahead: nat, outcome: Outcome): nat
    requires DrawWidth(key,cards)
    decreases Decks.SumCounts(key.remaining,0), 1, 0
  {
    var n := Decks.SumCounts(key.remaining,0);
    if key.state.life == 0 then (if outcome == Win(key.state.turn) then Factorial(n) else 0)
    else if n == 0 then (if outcome == Exhausted then 1 else 0)
    else SuffixBranches(key,cards,strategy,lookahead,outcome,0)
  }

  opaque function SuffixBranches(key: DrawState, cards: seq<EngineCard>, strategy: Strategy, lookahead: nat, outcome: Outcome, i: nat): nat
    requires DrawWidth(key,cards) && i <= |cards|
    decreases Decks.SumCounts(key.remaining,0), 0, |cards|-i
  {
    if i == |cards| then 0 else
      (if key.remaining[i] == 0 then 0 else key.remaining[i] * SuffixCount(DrawSuccessor(key,cards,strategy,lookahead,i),cards,strategy,lookahead,outcome)) +
      SuffixBranches(key,cards,strategy,lookahead,outcome,i+1)
  }

  ghost function OutcomeMeasure(cards: seq<EngineCard>, strategy: Strategy, lookahead: nat, outcome: Outcome): DrawState -> nat
  {
    key => if DrawWidth(key,cards) then SuffixCount(key,cards,strategy,lookahead,outcome) else 0
  }

  ghost function BatchValue(batch: seq<WeightedDraw>, measure: DrawState -> nat): nat
  { if |batch| == 0 then 0 else batch[0].weight * measure(batch[0].key) + BatchValue(batch[1..],measure) }

  ghost function TerminalCredit(turn: nat, wins: nat, exhausted: nat, outcome: Outcome): nat
  { if outcome == Win(turn) then wins else if outcome == Exhausted then exhausted else 0 }

  ghost function BatchWeight(batch: seq<WeightedDraw>): nat
  {
    BatchValue(batch, (_: DrawState) => 1)
  }

  // All pending states in a layer share the turn and remaining-card count.
  class Frontier {
    const turn: nat
    const remaining: nat
    const cardCount: nat
    const table: NativeMap.WeightMap<DrawState>

    constructor(atTurn: nat, cardsRemaining: nat, width: nat)
      ensures turn == atTurn && remaining == cardsRemaining && cardCount == width
      ensures fresh(table) && Valid() && Empty() && Total() == 0
    {
      turn := atTurn;
      remaining := cardsRemaining;
      cardCount := width;
      table := new NativeMap.WeightMap<DrawState>();
      reveal Valid();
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

    // Every stored weight is positive and its key belongs to the layer.
    opaque ghost predicate Valid()
      reads this, table
    {
      forall key | key in table.entries :: ValidKey(key) && table.entries[key] > 0
    }

    function Empty(): bool
      reads table
      ensures Empty() <==> table.entries == map[]
      ensures Empty() ==> Total() == 0
    {
      reveal Total();
      table.Empty()
    }

    // Count the distinct pending states in this turn layer.
    function Count(): nat
      reads table
      ensures Count() == |table.entries|
    { table.Size() }

    opaque ghost function Total(): nat
      reads table
    { table.Total() }

    // Remove one pending weighted state.
    method Take() returns (key: DrawState, weight: nat)
      requires Valid() && !Empty()
      modifies table
      ensures Valid() && ValidKey(key) && weight > 0
      ensures |table.entries| + 1 == |old(table.entries)|
      ensures old(Total()) == Total() + weight
      ensures key in old(table.entries) && weight == old(table.entries)[key] && table.entries == old(table.entries)-{key}
    {
      reveal Valid();
      reveal Total();
      key, weight := table.TakeWeight();
      WeightedMapProofs.Remove(old(table.entries), key, (_: DrawState) => 1);
    }

    // Merge a prefix into the pending weights.
    method Add(key: DrawState, amount: nat)
      requires Valid() && ValidKey(key) && amount > 0
      modifies table
      ensures Valid() && Total() == old(Total()) + amount
      ensures table.entries == old(table.entries)[key := (if key in old(table.entries) then old(table.entries)[key] else 0)+amount]
    {
      reveal Valid();
      reveal Total();
      table.AddWeight(key, amount);
      WeightedMapProofs.Add(old(table.entries), key, amount, (_: DrawState) => 1);
    }
  }

  // Remove a bounded batch before computing its independent transitions.
  method TakeBatch(current: Frontier, limit: nat) returns (batch: seq<WeightedDraw>)
    requires current.Valid() && !current.Empty() && limit > 0
    modifies current.table
    ensures current.Valid() && 0 < |batch| <= limit
    ensures forall item | item in batch :: current.ValidKey(item.key) && item.weight > 0
    ensures current.Total() + BatchWeight(batch) == old(current.Total())
    ensures forall measure: DrawState -> nat :: (WeightedMapProofs.Value(old(current.table.entries),measure) ==
      WeightedMapProofs.Value(current.table.entries,measure) + BatchValue(batch,measure))
    ensures current.Count() + |batch| == old(current.Count())
  {
    var count := Utilities.Min(limit, current.Count()) as nat;
    var firstKey, firstWeight := current.Take();
    var first := WeightedDraw(firstKey, firstWeight);
    var entries := new WeightedDraw[count](i => first);
    var index := count - 1;
    // Unfolds BatchValue over the one-entry suffix to establish the loop invariant.
    assert entries[index..] == [first];
    forall measure: DrawState -> nat
      ensures WeightedMapProofs.Value(old(current.table.entries),measure) ==
        WeightedMapProofs.Value(current.table.entries,measure)+BatchValue(entries[index..],measure)
    {
      WeightedMapProofs.Remove(old(current.table.entries),firstKey,measure);
    }
    while index > 0
      decreases index
      invariant current.Valid() && index <= count
      invariant forall item | item in entries[index..] :: current.ValidKey(item.key) && item.weight > 0
      invariant current.Count() + count - index == old(current.Count())
      invariant forall measure: DrawState -> nat :: (WeightedMapProofs.Value(old(current.table.entries),measure) ==
        WeightedMapProofs.Value(current.table.entries,measure)+BatchValue(entries[index..],measure))
    {
      ghost var suffix := entries[index..];
      ghost var before := current.table.entries;
      var key, weight := current.Take();
      index := index - 1;
      entries[index] := WeightedDraw(key, weight);
      assert entries[index..][1..] == suffix;
      forall measure: DrawState -> nat
        ensures WeightedMapProofs.Value(old(current.table.entries),measure) ==
          WeightedMapProofs.Value(current.table.entries,measure)+BatchValue(entries[index..],measure)
      {
        WeightedMapProofs.Remove(before,key,measure);
        assert entries[index..][0] == WeightedDraw(key,weight);
      }
    }
    batch := entries[..];
    reveal current.Total();
    assert WeightedMapProofs.Value(old(current.table.entries), (_: DrawState) => 1) ==
      WeightedMapProofs.Value(current.table.entries, (_: DrawState) => 1) + BatchWeight(batch);
  }

  // Take one branch per available card type and merge the simulated following turn.
  // Multiply the prefix weight by the number of remaining physical copies before merging.
  method {:isolate_assertions} MergeDrawResults(key: DrawState, weight: nat, next: Frontier, turns: seq<GameState>,
      ghost cards: seq<EngineCard>, strategy: Strategy, ghost lookahead: nat)
    requires weight > 0
    requires DrawWidth(key,cards) && key.state.life > 0
    requires |turns| == |key.remaining| == next.cardCount
    requires forall i | 0 <= i < |cards| && key.remaining[i] > 0 :: turns[i] == DrawSuccessor(key,cards,strategy,lookahead,i).state
    requires next.Valid()
    requires next.turn == key.state.turn + 1
    requires next.remaining + 1 == Decks.SumCounts(key.remaining, 0)
    modifies next.table
    ensures next.Valid()
    ensures next.Total() == old(next.Total()) + weight * Decks.SumCounts(key.remaining, 0)
    ensures forall outcome: Outcome :: (WeightedMapProofs.Value(next.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) ==
      WeightedMapProofs.Value(old(next.table.entries),OutcomeMeasure(cards,strategy,lookahead,outcome)) + weight*SuffixCount(key,cards,strategy,lookahead,outcome))
  {
    ghost var initial := next.Total();
    assert forall i | 0 <= i < |turns| && key.remaining[i] > 0 ::
      turns[i].turn == key.state.turn + 1 && |turns[i].hand| == |turns[i].permanents| == next.cardCount by {
      forall i | 0 <= i < |turns| && key.remaining[i] > 0
        ensures turns[i].turn == key.state.turn + 1 && |turns[i].hand| == |turns[i].permanents| == next.cardCount
      {
        assert turns[i] == DrawSuccessor(key, cards, strategy, lookahead, i).state;
      }
    }
    forall outcome: Outcome
      ensures SuffixCount(key,cards,strategy,lookahead,outcome)==SuffixBranches(key,cards,strategy,lookahead,outcome,0)
    { reveal SuffixCount(); }
    for i: nat := 0 to |key.remaining|
      invariant next.Valid()
      invariant next.Total() == initial + weight * Decks.SumPrefix(key.remaining, i)
      invariant forall outcome: Outcome :: (WeightedMapProofs.Value(next.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) + weight*SuffixBranches(key,cards,strategy,lookahead,outcome,i) ==
        WeightedMapProofs.Value(old(next.table.entries),OutcomeMeasure(cards,strategy,lookahead,outcome)) + weight*SuffixCount(key,cards,strategy,lookahead,outcome))
    {
      ghost var previous := next.Total();
      ghost var priorEntries := next.table.entries;
      forall outcome: Outcome
        ensures SuffixBranches(key,cards,strategy,lookahead,outcome,i) ==
          (if key.remaining[i] == 0 then 0 else key.remaining[i]*SuffixCount(DrawSuccessor(key,cards,strategy,lookahead,i),cards,strategy,lookahead,outcome))+SuffixBranches(key,cards,strategy,lookahead,outcome,i+1)
      { reveal SuffixBranches(); }
      if key.remaining[i] > 0 {
        var afterDeck := RemoveAvailableCard(Deck(key.remaining), i);
        var nextKey := DrawState(turns[i], afterDeck.counts);
        var amount := weight * key.remaining[i];
        assert nextKey == DrawSuccessor(key,cards,strategy,lookahead,i);
        assert next.ValidKey(nextKey);
        next.Add(nextKey, amount);
        assert next.Total() == previous + amount;
        forall outcome: Outcome
          ensures WeightedMapProofs.Value(next.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) + weight*SuffixBranches(key,cards,strategy,lookahead,outcome,i+1) ==
            WeightedMapProofs.Value(old(next.table.entries),OutcomeMeasure(cards,strategy,lookahead,outcome)) + weight*SuffixCount(key,cards,strategy,lookahead,outcome)
        {
          var measure := OutcomeMeasure(cards,strategy,lookahead,outcome);
          WeightedMapProofs.Add(priorEntries,nextKey,amount,measure);
          assert measure(nextKey) == SuffixCount(nextKey,cards,strategy,lookahead,outcome);
          PreserveBranch(WeightedMapProofs.Value(priorEntries, measure), WeightedMapProofs.Value(next.table.entries, measure),
            weight, key.remaining[i], measure(nextKey), SuffixBranches(key,cards,strategy,lookahead,outcome,i+1),
            SuffixBranches(key,cards,strategy,lookahead,outcome,i),
            WeightedMapProofs.Value(old(next.table.entries), measure) + weight * SuffixCount(key,cards,strategy,lookahead,outcome));
        }
      }
      assert next.Total() == previous + weight * key.remaining[i];
      WeightedSum(initial, weight, Decks.SumPrefix(key.remaining, i), key.remaining[i]);
    }
    forall outcome: Outcome
      ensures SuffixBranches(key,cards,strategy,lookahead,outcome,|cards|)==0
    { reveal SuffixBranches(); }
    Decks.SumCountsDecompose(key.remaining, |key.remaining|);
    assert Decks.SumCounts(key.remaining, |key.remaining|) == 0;
    assert Decks.SumCounts(key.remaining, 0) == Decks.SumPrefix(key.remaining, |key.remaining|);
    assert next.Total() == initial + weight * Decks.SumCounts(key.remaining, 0);
  }

  // Advancing one draw preserves the complete-deal mass of its parent.
  lemma ExpandMass(previous: nat, weight: nat, n: nat)
    requires n > 0
    ensures (previous + weight * n) * Factorial(n - 1) == previous * Factorial(n - 1) + weight * Factorial(n)
  {
    WeightedSum(0, Factorial(n - 1), previous, weight * n);
    assert Factorial(n) == n * Factorial(n - 1);
    AssociateWeights(weight, n, Factorial(n - 1));
  }

  // Compute a batch in parallel, then merge its results into the shared next layer.
  method {:isolate_assertions} ProcessBatch(current: Frontier, batch: seq<WeightedDraw>,
      cards: seq<EngineCard>, strategy: Strategy, next: Frontier, factorials: seq<nat>, lookahead: nat)
      returns (wins: nat, exhausted: nat)
    requires current.cardCount == |cards|
    requires forall item | item in batch :: current.ValidKey(item.key) && item.weight > 0
    requires next.Valid() && next.cardCount == |cards| && next.turn == current.turn + 1
    requires next.remaining == (if current.remaining > 0 then current.remaining - 1 else 0)
    requires current.remaining < |factorials| && FactorialTableIsExact(factorials)
    requires current.remaining == 0 ==> next.Empty()
    modifies next.table
    ensures next.Valid() && (current.remaining == 0 ==> next.Empty())
    ensures wins + exhausted + next.Total() * Factorial(next.remaining) ==
      old(next.Total()) * Factorial(next.remaining) + BatchWeight(batch) * Factorial(current.remaining)
    ensures forall outcome: Outcome :: (TerminalCredit(current.turn,wins,exhausted,outcome) + WeightedMapProofs.Value(next.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) ==
      WeightedMapProofs.Value(old(next.table.entries),OutcomeMeasure(cards,strategy,lookahead,outcome))+BatchValue(batch,OutcomeMeasure(cards,strategy,lookahead,outcome)))
  {
    var n := current.remaining;
    var nextRemaining := next.remaining;
    FactorialTableAt(factorials, n);
    var suffixWeight := factorials[n];
    ghost var initial := next.Total() * Factorial(nextRemaining) + BatchWeight(batch) * Factorial(n);
    var inputs: seq<(GameState, seq<nat>)> := seq(|batch|, i requires 0 <= i < |batch| =>
      (batch[i].key.state, batch[i].key.remaining));
    var turns: seq<seq<GameState>> := ParallelTurns.RunBatch(inputs, cards, strategy, Utilities.Min(lookahead, nextRemaining) as nat);
    wins, exhausted := 0, 0;
    for index: nat := 0 to |batch|
      invariant next.Valid()
      invariant n == 0 ==> next.Empty()
      invariant forall outcome: Outcome :: (TerminalCredit(current.turn,wins,exhausted,outcome) + WeightedMapProofs.Value(next.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) + BatchValue(batch[index..],OutcomeMeasure(cards,strategy,lookahead,outcome)) ==
        WeightedMapProofs.Value(old(next.table.entries),OutcomeMeasure(cards,strategy,lookahead,outcome))+BatchValue(batch,OutcomeMeasure(cards,strategy,lookahead,outcome)))
      invariant wins + exhausted + next.Total() * Factorial(nextRemaining) +
        BatchWeight(batch[index..]) * Factorial(n) == initial
    {
      ghost var before := BatchWeight(batch[index..]);
      ghost var finalized := wins + exhausted;
      ghost var future := next.Total();
      var key, weight := batch[index].key, batch[index].weight;
      ghost var previousWins, previousExhausted := wins, exhausted;
      assert batch[index..][0] == batch[index];
      assert batch[index..][1..] == batch[index+1..];
      assert before == weight + BatchWeight(batch[index+1..]);
      if key.state.life == 0 {
        wins := wins + weight * suffixWeight;
      } else if n == 0 {
        exhausted := exhausted + weight;
      } else {
        assert forall i | 0 <= i < |cards| && key.remaining[i] > 0 :: turns[index][i] == DrawSuccessor(key,cards,strategy,lookahead,i).state by {
          forall i | 0 <= i < |cards| && key.remaining[i] > 0
            ensures turns[index][i] == DrawSuccessor(key,cards,strategy,lookahead,i).state
          {
            assert Decks.SumCounts(DrawSuccessor(key,cards,strategy,lookahead,i).remaining,0) == nextRemaining;
          }
        }
        MergeDrawResults(key, weight, next, turns[index],cards, strategy,lookahead);
        assert next.Total() == future + weight * n;
        ExpandMass(future, weight, n);
      }
      forall outcome: Outcome
        ensures TerminalCredit(current.turn,wins,exhausted,outcome) + WeightedMapProofs.Value(next.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) + BatchValue(batch[index+1..],OutcomeMeasure(cards,strategy,lookahead,outcome)) ==
          WeightedMapProofs.Value(old(next.table.entries),OutcomeMeasure(cards,strategy,lookahead,outcome))+BatchValue(batch,OutcomeMeasure(cards,strategy,lookahead,outcome))
      {
        var measure := OutcomeMeasure(cards,strategy,lookahead,outcome);
        assert measure(key) == SuffixCount(key,cards,strategy,lookahead,outcome);
        reveal SuffixCount();
        assert BatchValue(batch[index..],measure) == weight*measure(key)+BatchValue(batch[index+1..],measure);
      }
      assert wins + exhausted + next.Total() * Factorial(nextRemaining) ==
        finalized + future * Factorial(nextRemaining) + weight * Factorial(n);
      PreserveMass(finalized + future * Factorial(nextRemaining),
        wins + exhausted + next.Total() * Factorial(nextRemaining),
        Factorial(n), before, weight, BatchWeight(batch[index+1..]), initial);
    }
  }

  // Drain the current layer into finalized outcome weights and a new layer of continuing states.
  // A terminal win counts all orders of its unused cards, even though play has already ended.
  method {:isolate_assertions} AdvanceFrontier(current: Frontier, cards: seq<EngineCard>, strategy: Strategy, factorials: seq<nat>, lookahead: nat,
      progress: AnalysisProgress?)
      returns (next: Frontier, wins: nat, exhausted: nat)
    requires current.Valid() && current.cardCount == |cards|
    requires current.remaining < |factorials| && FactorialTableIsExact(factorials)
    modifies current.table
    ensures current.Valid() && current.Empty()
    ensures fresh(next) && fresh(next.table) && next.Valid()
    ensures next.cardCount == current.cardCount && next.turn == current.turn + 1
    ensures next.remaining == (if current.remaining > 0 then current.remaining - 1 else 0)
    ensures current.remaining == 0 ==> next.Empty()
    ensures wins + exhausted + next.Total() * Factorial(next.remaining) ==
      old(current.Total()) * Factorial(current.remaining)
    ensures forall outcome: Outcome :: (TerminalCredit(current.turn,wins,exhausted,outcome) + WeightedMapProofs.Value(next.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) ==
      WeightedMapProofs.Value(old(current.table.entries),OutcomeMeasure(cards,strategy,lookahead,outcome)))
  {
    ghost var initial := current.Total();
    var n := current.remaining;
    var nextRemaining := if n > 0 then n - 1 else 0;
    ghost var weight := Factorial(n);
    ghost var futureWeight := Factorial(nextRemaining);
    next := new Frontier(current.turn + 1, nextRemaining, |cards|);
    var total := current.Count();
    assert next.table.entries == map[];
    forall outcome: Outcome
      ensures WeightedMapProofs.Value(next.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) == 0
    { WeightedMapProofs.Empty(OutcomeMeasure(cards,strategy,lookahead,outcome)); }
    var batchSize := ParallelTurns.BatchSize();
    wins, exhausted := 0, 0;
    if progress != null {
      progress.Report(SingleDeck, current.turn, 0, total);
    }
    while !current.Empty()
      decreases current.Count()
      invariant current.Valid() && next.Valid() && current.table != next.table
      invariant current.Count() <= total
      invariant n == 0 ==> next.Empty()
      invariant forall outcome: Outcome :: (TerminalCredit(current.turn,wins,exhausted,outcome) + WeightedMapProofs.Value(next.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) + WeightedMapProofs.Value(current.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) ==
        WeightedMapProofs.Value(old(current.table.entries),OutcomeMeasure(cards,strategy,lookahead,outcome)))
      invariant wins + exhausted + next.Total() * futureWeight +
        current.Total() * weight == initial * weight
    {
      ghost var previousMass := current.Total();
      ghost var priorWins, priorExhausted, priorCurrent := wins, exhausted, current.table.entries;
      ghost var previousFuture := next.Total();
      ghost var previousFinalized := wins + exhausted;
      assert previousFinalized + previousFuture * futureWeight + previousMass * weight == initial * weight;
      var batch := TakeBatch(current, batchSize);
      assert BatchWeight(batch) + current.Total() == previousMass;
      var batchWins, batchExhausted := ProcessBatch(current, batch, cards, strategy, next, factorials, lookahead);
      assert batchWins + batchExhausted + next.Total() * futureWeight == previousFuture * futureWeight + BatchWeight(batch) * weight;
      wins, exhausted := wins + batchWins, exhausted + batchExhausted;
      forall outcome: Outcome
        ensures TerminalCredit(current.turn,wins,exhausted,outcome) + WeightedMapProofs.Value(next.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) + WeightedMapProofs.Value(current.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) ==
          WeightedMapProofs.Value(old(current.table.entries),OutcomeMeasure(cards,strategy,lookahead,outcome))
      {
        var measure := OutcomeMeasure(cards,strategy,lookahead,outcome);
        assert WeightedMapProofs.Value(priorCurrent,measure) == WeightedMapProofs.Value(current.table.entries,measure)+BatchValue(batch,measure);
        assert TerminalCredit(current.turn,wins,exhausted,outcome) == TerminalCredit(current.turn,priorWins,priorExhausted,outcome)+TerminalCredit(current.turn,batchWins,batchExhausted,outcome);
      }
      PreserveMass(previousFinalized + previousFuture * futureWeight,
        wins + exhausted + next.Total() * futureWeight,
        weight, previousMass, BatchWeight(batch), current.Total(), initial * weight);
      if progress != null {
        if batchWins + batchExhausted > 0 {
          progress.Credit(batchWins + batchExhausted);
        }
        progress.Report(SingleDeck, current.turn, total - current.Count(), total);
      }
    }
    assert current.table.entries == map[];
    forall outcome: Outcome
      ensures WeightedMapProofs.Value(current.table.entries,OutcomeMeasure(cards,strategy,lookahead,outcome)) == 0
    { WeightedMapProofs.Empty(OutcomeMeasure(cards,strategy,lookahead,outcome)); }
  }

}
