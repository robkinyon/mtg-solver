// The sampling clauses of spec/goals.md, as statements without proofs. People
// review this file; SamplingGuarantees.dfy refines it and may not add
// preconditions.
include "MatchSample.dfy"

abstract module SamplingStatements {
  import opened Decks
  import opened MatchPlay
  import TurnEngine
  import MatchAnalysis
  import MatchSample

  method SAMPLE_1_1(a: Deck, b: Deck, opening: nat, life: nat, cards: seq<TurnEngine.EngineCard>, seats: Seats,
      seed: nat, from: nat, count: nat) returns (winners: seq<nat>)
    requires |a.counts| == |cards| == |b.counts|
    requires seed < 0x1_0000_0000_0000_0000 && from + count <= 0x1_0000_0000
    ensures |winners| == count
    ensures forall i | 0 <= i < count :: (winners[i] == MatchSample.SampledWinner(
      MatchAnalysis.MatchRules(a, b, opening, cards, seats), a, b, opening, life, seed, from + i))
}
