include "MatchOpenings.dfy"
include "Combinatorics.dfy"

// Depth-first winner-specific recurrence, independent of native tables or frontier merging.
module MatchReference {
  import opened MatchPlay
  import opened MatchOpenings
  import opened Decks
  import opened Combinatorics
  import TurnEngine

  ghost predicate MatchWidth(state: MatchState,cards: seq<TurnEngine.EngineCard>)
  { PlayerWidth(state.a,|cards|) && PlayerWidth(state.b,|cards|) }

  function LibrarySize(state: MatchState): nat
  { DeckSize(state.a.library)+DeckSize(state.b.library) }

  function BranchMass(state: MatchState): nat
  {
    var n := DeckSize(Seat(state,state.active).library);
    var other := DeckSize(Seat(state,Opponent(state.active)).library);
    Factorial(if state.skipDraw || n==0 then n else n-1)*Factorial(other)
  }

  opaque function MatchSuffixCount(state: MatchState,cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy,lookahead: nat,winner: Side): nat
    requires MatchWidth(state,cards)
    decreases LibrarySize(state),state.skipDraw,2,0
  {
    if state.skipDraw || DeckSize(Seat(state,state.active).library)==0 then MatchBranchCount(state,cards,strategy,lookahead,winner,0)
    else MatchSuffixBranches(state,cards,strategy,lookahead,winner,0)
  }

  opaque function MatchSuffixBranches(state: MatchState,cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy,lookahead: nat,winner: Side,i: nat): nat
    requires MatchWidth(state,cards) && i <= |cards|
    decreases LibrarySize(state),state.skipDraw,1,|cards|-i
  {
    if i==|cards| then 0 else
    var copies := Seat(state,state.active).library.counts[i];
    (if copies==0 then 0 else copies*MatchBranchCount(state,cards,strategy,lookahead,winner,i))+
      MatchSuffixBranches(state,cards,strategy,lookahead,winner,i+1)
  }

  opaque function MatchBranchCount(state: MatchState,cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy,lookahead: nat,winner: Side,draw: nat): nat
    requires MatchWidth(state,cards)
    requires state.skipDraw || DeckSize(Seat(state,state.active).library)==0 || (draw<|cards| && Seat(state,state.active).library.counts[draw]>0)
    decreases LibrarySize(state),state.skipDraw,0,0
  {
    var step := TakeMatchTurn(state,cards,strategy,draw,lookahead);
    if step.Won? then (if step.winner==winner then BranchMass(state) else 0)
    else MatchSuffixCount(step.state,cards,strategy,lookahead,winner)
  }

  // The active player's factor may come second; the product is unchanged.
  lemma OrderProduct(inOrder: bool, first: nat, second: nat, active: nat, other: nat)
    requires active == (if inOrder then first else second) && other == (if inOrder then second else first)
    ensures active * other == first * second
  {}

  // The winner-specific recurrence partitions all physical library orders.
  lemma {:isolate_assertions} SuffixNormalized(state: MatchState, cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy, lookahead: nat)
    requires MatchWidth(state, cards)
    ensures MatchSuffixCount(state, cards, strategy, lookahead, A) + MatchSuffixCount(state, cards, strategy, lookahead, B) ==
      Factorial(DeckSize(state.a.library)) * Factorial(DeckSize(state.b.library))
    decreases LibrarySize(state), state.skipDraw, 2, 0
  {
    var n := DeckSize(Seat(state, state.active).library);
    var other := Factorial(DeckSize(Seat(state, Opponent(state.active)).library));
    // Name both products once; the solver otherwise searches for them in every branch.
    OrderProduct(state.active == A, Factorial(DeckSize(state.a.library)), Factorial(DeckSize(state.b.library)), Factorial(n), other);
    if state.skipDraw || n == 0 {
      BranchNormalized(state, cards, strategy, lookahead, 0);
      assert MatchSuffixCount(state, cards, strategy, lookahead, A) + MatchSuffixCount(state, cards, strategy, lookahead, B) == BranchMass(state)
        by { reveal MatchSuffixCount(); }
      assert BranchMass(state) == Factorial(n) * other;
    } else {
      BranchesNormalized(state, cards, strategy, lookahead, 0);
      assert MatchSuffixCount(state, cards, strategy, lookahead, A) + MatchSuffixCount(state, cards, strategy, lookahead, B) == n * BranchMass(state)
        by { reveal MatchSuffixCount(); }
      assert BranchMass(state) == Factorial(n - 1) * other;
      assert Factorial(n) == n * Factorial(n - 1);
      AssociateWeights(n, Factorial(n - 1), other);
    }
  }

  lemma {:isolate_assertions} BranchesNormalized(state: MatchState, cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy, lookahead: nat, i: nat)
    requires MatchWidth(state, cards) && i <= |cards|
    ensures MatchSuffixBranches(state, cards, strategy, lookahead, A, i) + MatchSuffixBranches(state, cards, strategy, lookahead, B, i) ==
      SumCounts(Seat(state, state.active).library.counts, i) * BranchMass(state)
    decreases LibrarySize(state), state.skipDraw, 1, |cards| - i
  {
    var counts := Seat(state, state.active).library.counts;
    if i == |cards| {
      reveal MatchSuffixBranches();
    } else {
      BranchesNormalized(state, cards, strategy, lookahead, i + 1);
      var tail := SumCounts(counts, i + 1) * BranchMass(state);
      if counts[i] > 0 {
        BranchNormalized(state, cards, strategy, lookahead, i);
        assert MatchSuffixBranches(state, cards, strategy, lookahead, A, i) ==
          counts[i] * MatchBranchCount(state, cards, strategy, lookahead, A, i) + MatchSuffixBranches(state, cards, strategy, lookahead, A, i + 1)
          by { reveal MatchSuffixBranches(); }
        assert MatchSuffixBranches(state, cards, strategy, lookahead, B, i) ==
          counts[i] * MatchBranchCount(state, cards, strategy, lookahead, B, i) + MatchSuffixBranches(state, cards, strategy, lookahead, B, i + 1)
          by { reveal MatchSuffixBranches(); }
        WeightedSum(0, counts[i], MatchBranchCount(state, cards, strategy, lookahead, A, i), MatchBranchCount(state, cards, strategy, lookahead, B, i));
        assert MatchSuffixBranches(state, cards, strategy, lookahead, A, i) + MatchSuffixBranches(state, cards, strategy, lookahead, B, i) ==
          counts[i] * BranchMass(state) + tail;
      } else {
        assert MatchSuffixBranches(state, cards, strategy, lookahead, A, i) + MatchSuffixBranches(state, cards, strategy, lookahead, B, i) == tail
          by { reveal MatchSuffixBranches(); }
      }
      var remaining := SumCounts(counts, i + 1);
      var mass := BranchMass(state);
      assert SumCounts(counts, i) == counts[i] + remaining;
      PreserveMass(0, counts[i] * mass, mass, SumCounts(counts, i), counts[i], remaining, SumCounts(counts, i) * mass);
    }
  }

  lemma {:isolate_assertions} BranchNormalized(state: MatchState, cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy, lookahead: nat, draw: nat)
    requires MatchWidth(state, cards)
    requires state.skipDraw || DeckSize(Seat(state, state.active).library) == 0 ||
      (draw < |cards| && Seat(state, state.active).library.counts[draw] > 0)
    ensures MatchBranchCount(state, cards, strategy, lookahead, A, draw) + MatchBranchCount(state, cards, strategy, lookahead, B, draw) == BranchMass(state)
    decreases LibrarySize(state), state.skipDraw, 0, 0
  {
    reveal MatchBranchCount();
    var step := TakeMatchTurn(state, cards, strategy, draw, lookahead);
    if step.Continues? {
      var next := step.state;
      SuffixNormalized(next, cards, strategy, lookahead);
      var active := DeckSize(Seat(next, state.active).library);
      var other := DeckSize(Seat(state, Opponent(state.active)).library);
      var n := DeckSize(Seat(state, state.active).library);
      assert active == (if state.skipDraw || n == 0 then n else n - 1);
      assert DeckSize(Seat(next, Opponent(state.active)).library) == other;
      OrderProduct(state.active == A, Factorial(DeckSize(next.a.library)), Factorial(DeckSize(next.b.library)),
        Factorial(active), Factorial(other));
    }
  }

  ghost function MatchMeasure(active: Side,skip: bool,width: nat,cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy,lookahead: nat,winner: Side): MatchKey -> nat
  {
    key => var state := RestoreMatchKey(key,active,skip,ZeroCounts(width));
      if MatchWidth(state,cards) then MatchSuffixCount(state,cards,strategy,lookahead,winner) else 0
  }

  function OpeningAgainst(a: WeightedPlayer,b: seq<WeightedPlayer>,first: Side,cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy,lookahead: nat,winner: Side,j: nat): nat
    requires PlayerWidth(a.player,|cards|) && j<=|b|
    requires forall opener <- b :: PlayerWidth(opener.player,|cards|)
    decreases j
  {
    if j==0 then 0 else
    OpeningAgainst(a,b,first,cards,strategy,lookahead,winner,j-1)+a.weight*b[j-1].weight*MatchSuffixCount(MatchState(a.player,b[j-1].player,first,true),cards,strategy,lookahead,winner)
  }

  function OpeningPairs(a: seq<WeightedPlayer>,b: seq<WeightedPlayer>,first: Side,cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy,lookahead: nat,winner: Side,i: nat): nat
    requires i<=|a|
    requires forall opener <- a :: PlayerWidth(opener.player,|cards|)
    requires forall opener <- b :: PlayerWidth(opener.player,|cards|)
    decreases i
  {
    if i==0 then 0 else OpeningPairs(a,b,first,cards,strategy,lookahead,winner,i-1)+OpeningAgainst(a[i-1],b,first,cards,strategy,lookahead,winner,|b|)
  }

  // Every pair of independent opening compositions partitions the same remaining library sizes.
  lemma {:isolate_assertions} OpeningPairsNormalized(a: seq<WeightedPlayer>, b: seq<WeightedPlayer>, first: Side,
      cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy, lookahead: nat, aRemaining: nat, bRemaining: nat, i: nat)
    requires i <= |a|
    requires forall opener <- a :: PlayerWidth(opener.player, |cards|) && DeckSize(opener.player.library) == aRemaining
    requires forall opener <- b :: PlayerWidth(opener.player, |cards|) && DeckSize(opener.player.library) == bRemaining
    ensures OpeningPairs(a,b,first,cards,strategy,lookahead,A,i) + OpeningPairs(a,b,first,cards,strategy,lookahead,B,i) ==
      OpeningMass(a[..i]) * OpeningMass(b) * (Factorial(aRemaining) * Factorial(bRemaining))
    decreases i
  {
    if i > 0 {
      OpeningPairsNormalized(a,b,first,cards,strategy,lookahead,aRemaining,bRemaining,i-1);
      // Splitting the prefix lets OpeningMassConcat apply.
      assert a[..i] == a[..i-1] + [a[i-1]];
      assert a[i-1] in a;
      OpeningMassConcat(a[..i-1],[a[i-1]]);
      var mass := Factorial(aRemaining) * Factorial(bRemaining);
      var prefix := OpeningMass(a[..i-1]);
      var previousA := OpeningPairs(a,b,first,cards,strategy,lookahead,A,i-1);
      var previousB := OpeningPairs(a,b,first,cards,strategy,lookahead,B,i-1);
      var addedA := OpeningAgainst(a[i-1],b,first,cards,strategy,lookahead,A,|b|);
      var addedB := OpeningAgainst(a[i-1],b,first,cards,strategy,lookahead,B,|b|);
      var previousMass := prefix * OpeningMass(b) * mass;
      var addedMass := a[i-1].weight * OpeningMass(b) * mass;
      assert previousA + previousB == previousMass;
      assert addedA + addedB == addedMass by {
        assert DeckSize(a[i-1].player.library) == aRemaining;
        OpeningAgainstNormalized(a[i-1],b,first,cards,strategy,lookahead,bRemaining,|b|);
        // The full slice turns the lemma's OpeningMass(b[..|b|]) into OpeningMass(b).
        assert b[..|b|] == b;
      }
      assert OpeningPairs(a,b,first,cards,strategy,lookahead,A,i) == previousA + addedA;
      assert OpeningPairs(a,b,first,cards,strategy,lookahead,B,i) == previousB + addedB;
      SumPartitions(previousA, previousB, addedA, addedB, previousMass, addedMass);
      ProductSum(prefix, a[i-1].weight, OpeningMass(b), mass);
    }
  }

  // Extend a normalized prefix by one opening, keeping the nonlinear step on plain numbers.
  lemma ExtendPartition(previous: nat, added: nat, scale: nat, prefix: nat, weight: nat, mass: nat)
    requires previous == scale * prefix * mass
    requires added == scale * weight * mass
    ensures previous + added == scale * (prefix + weight) * mass
  {
    WeightedSum(0, scale, prefix, weight);
    WeightedSum(0, mass, scale * prefix, scale * weight);
  }

  lemma {:isolate_assertions} OpeningAgainstNormalized(a: WeightedPlayer, b: seq<WeightedPlayer>, first: Side,
      cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy, lookahead: nat, bRemaining: nat, j: nat)
    requires PlayerWidth(a.player, |cards|) && j <= |b|
    requires forall opener <- b :: PlayerWidth(opener.player, |cards|) && DeckSize(opener.player.library) == bRemaining
    ensures OpeningAgainst(a,b,first,cards,strategy,lookahead,A,j) + OpeningAgainst(a,b,first,cards,strategy,lookahead,B,j) ==
      a.weight * OpeningMass(b[..j]) * (Factorial(DeckSize(a.player.library)) * Factorial(bRemaining))
    decreases j
  {
    if j > 0 {
      OpeningAgainstNormalized(a,b,first,cards,strategy,lookahead,bRemaining,j-1);
      var state := MatchState(a.player,b[j-1].player,first,true);
      SuffixNormalized(state,cards,strategy,lookahead);
      // Splitting the prefix lets OpeningMassConcat apply.
      assert b[..j] == b[..j-1] + [b[j-1]];
      OpeningMassConcat(b[..j-1],[b[j-1]]);
      var mass := Factorial(DeckSize(a.player.library)) * Factorial(bRemaining);
      var added := a.weight * b[j-1].weight;
      var countA := MatchSuffixCount(state,cards,strategy,lookahead,A);
      var countB := MatchSuffixCount(state,cards,strategy,lookahead,B);
      WeightedSum(0,added,countA,countB);
      ExtendPartition(
        OpeningAgainst(a,b,first,cards,strategy,lookahead,A,j-1) + OpeningAgainst(a,b,first,cards,strategy,lookahead,B,j-1),
        added * countA + added * countB,
        a.weight, OpeningMass(b[..j-1]), b[j-1].weight, mass);
    }
  }
}
