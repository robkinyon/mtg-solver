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
    requires IndexedCatalog(cards)
    requires forall p | p in inputs :: |p.0.hand| == |p.0.permanents| == |p.1| == |cards|
    ensures |results| == |inputs|
    ensures forall j | 0 <= j < |inputs| :: results[j] == Lookahead.RunDrawTurns(inputs[j].0, inputs[j].1, cards, horizon)
}
