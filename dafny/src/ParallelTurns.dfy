include "Lookahead.dfy"

// The native scheduler calls Lookahead.RunDrawTurns once per input, preserving order.
module {:extern "ParallelTurns"} ParallelTurns {
  import opened TurnEngine
  import Lookahead

  // Bound the number of pending simulations while keeping all workers occupied.
  method {:extern} {:axiom} BatchSize() returns (size: nat)
    ensures size > 0

  method {:extern} {:axiom} RunBatch(inputs: seq<(GameState, seq<nat>)>, cards: seq<CardBehavior>, horizon: nat)
      returns (results: seq<seq<GameState>>)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires forall p | p in inputs :: |p.0.hand| == |p.0.permanents| == |p.1| == |cards|
    ensures |results| == |inputs|
    ensures forall j | 0 <= j < |inputs| :: results[j] == Lookahead.RunDrawTurns(inputs[j].0, inputs[j].1, cards, horizon)
    ensures forall j | 0 <= j < |inputs| :: |results[j]| == |cards|
    ensures forall j, i | 0 <= j < |inputs| && 0 <= i < |cards| && inputs[j].0.life > 0 && inputs[j].1[i] > 0 ::
      results[j][i].turn == inputs[j].0.turn + 1 && |results[j][i].hand| == |results[j][i].permanents| == |cards|
}
