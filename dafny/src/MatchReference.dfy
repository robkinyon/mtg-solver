include "MatchOpenings.dfy"
include "Combinatorics.dfy"

// Depth-first winner-specific recurrence, independent of native tables or frontier merging.
module MatchReference {
  import opened MatchPlay
  import opened MatchOpenings
  import opened Decks
  import opened Combinatorics
  import TurnEngine

  ghost predicate MatchWidth(state: MatchState,cards: seq<TurnEngine.CardBehavior>)
  { PlayerWidth(state.a,|cards|) && PlayerWidth(state.b,|cards|) }

  function LibrarySize(state: MatchState): nat
  { DeckSize(state.a.library)+DeckSize(state.b.library) }

  function BranchMass(state: MatchState): nat
  {
    var n := DeckSize(Seat(state,state.active).library);
    var other := DeckSize(Seat(state,Opponent(state.active)).library);
    Factorial(if state.skipDraw || n==0 then n else n-1)*Factorial(other)
  }

  opaque function MatchSuffixCount(state: MatchState,cards: seq<TurnEngine.CardBehavior>,lookahead: nat,winner: Side): nat
    requires MatchWidth(state,cards)
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex() == j
    decreases LibrarySize(state),state.skipDraw,2,0
  {
    if state.skipDraw || DeckSize(Seat(state,state.active).library)==0 then MatchBranchCount(state,cards,lookahead,winner,0)
    else MatchSuffixBranches(state,cards,lookahead,winner,0)
  }

  opaque function MatchSuffixBranches(state: MatchState,cards: seq<TurnEngine.CardBehavior>,lookahead: nat,winner: Side,i: nat): nat
    requires MatchWidth(state,cards) && i <= |cards|
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex() == j
    decreases LibrarySize(state),state.skipDraw,1,|cards|-i
  {
    if i==|cards| then 0 else
    var copies := Seat(state,state.active).library.counts[i];
    (if copies==0 then 0 else copies*MatchBranchCount(state,cards,lookahead,winner,i))+
      MatchSuffixBranches(state,cards,lookahead,winner,i+1)
  }

  opaque function MatchBranchCount(state: MatchState,cards: seq<TurnEngine.CardBehavior>,lookahead: nat,winner: Side,draw: nat): nat
    requires MatchWidth(state,cards)
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex() == j
    requires state.skipDraw || DeckSize(Seat(state,state.active).library)==0 || (draw<|cards| && Seat(state,state.active).library.counts[draw]>0)
    decreases LibrarySize(state),state.skipDraw,0,0
  {
    var step := TakeMatchTurn(state,cards,draw,lookahead);
    if step.Won? then (if step.winner==winner then BranchMass(state) else 0)
    else MatchSuffixCount(step.state,cards,lookahead,winner)
  }

  lemma SuffixDefinition(state: MatchState,cards: seq<TurnEngine.CardBehavior>,lookahead: nat,winner: Side)
    requires MatchWidth(state,cards)
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex() == j
    ensures MatchSuffixCount(state,cards,lookahead,winner)==
      (if state.skipDraw || DeckSize(Seat(state,state.active).library)==0 then MatchBranchCount(state,cards,lookahead,winner,0)
      else MatchSuffixBranches(state,cards,lookahead,winner,0))
  { reveal MatchSuffixCount(); }

  lemma BranchesDefinition(state: MatchState,cards: seq<TurnEngine.CardBehavior>,lookahead: nat,winner: Side,i: nat)
    requires MatchWidth(state,cards) && i<=|cards|
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex() == j
    ensures MatchSuffixBranches(state,cards,lookahead,winner,i)==
      (if i==|cards| then 0 else
      (if Seat(state,state.active).library.counts[i]==0 then 0 else Seat(state,state.active).library.counts[i]*MatchBranchCount(state,cards,lookahead,winner,i))+
      MatchSuffixBranches(state,cards,lookahead,winner,i+1))
  { reveal MatchSuffixBranches(); }

  lemma BranchDefinition(state: MatchState,cards: seq<TurnEngine.CardBehavior>,lookahead: nat,winner: Side,draw: nat)
    requires MatchWidth(state,cards)
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex() == j
    requires state.skipDraw || DeckSize(Seat(state,state.active).library)==0 || (draw<|cards| && Seat(state,state.active).library.counts[draw]>0)
    ensures MatchBranchCount(state,cards,lookahead,winner,draw)==
      (var step := TakeMatchTurn(state,cards,draw,lookahead);
       if step.Won? then (if step.winner==winner then BranchMass(state) else 0)
       else MatchSuffixCount(step.state,cards,lookahead,winner))
  { reveal MatchBranchCount(); }

  ghost function MatchMeasure(active: Side,skip: bool,width: nat,cards: seq<TurnEngine.CardBehavior>,lookahead: nat,winner: Side): MatchKey -> nat
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex()==i
  {
    key => var state := RestoreMatchKey(key,active,skip,ZeroCounts(width));
      if MatchWidth(state,cards) then MatchSuffixCount(state,cards,lookahead,winner) else 0
  }

  function OpeningAgainst(a: WeightedPlayer,b: seq<WeightedPlayer>,first: Side,cards: seq<TurnEngine.CardBehavior>,lookahead: nat,winner: Side,j: nat): nat
    requires PlayerWidth(a.player,|cards|) && j<=|b|
    requires forall opener <- b :: PlayerWidth(opener.player,|cards|)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex()==i
    decreases j
  {
    if j==0 then 0 else
    OpeningAgainst(a,b,first,cards,lookahead,winner,j-1)+a.weight*b[j-1].weight*MatchSuffixCount(MatchState(a.player,b[j-1].player,first,true),cards,lookahead,winner)
  }

  function OpeningPairs(a: seq<WeightedPlayer>,b: seq<WeightedPlayer>,first: Side,cards: seq<TurnEngine.CardBehavior>,lookahead: nat,winner: Side,i: nat): nat
    requires i<=|a|
    requires forall opener <- a :: PlayerWidth(opener.player,|cards|)
    requires forall opener <- b :: PlayerWidth(opener.player,|cards|)
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex()==j
    decreases i
  {
    if i==0 then 0 else OpeningPairs(a,b,first,cards,lookahead,winner,i-1)+OpeningAgainst(a[i-1],b,first,cards,lookahead,winner,|b|)
  }
}
