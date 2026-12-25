// The proofs of the statements in SamplingStatements.dfy.
include "SamplingStatements.dfy"

module SamplingGuarantees refines SamplingStatements {
  // Spec: SAMPLE-1.1, "in a run of any length, entry n is the winner of game n".
  // Why: asking for more games must not change the games already sampled.
  method SAMPLE_1_1...
  {
    winners := MatchSample.PlayGames(a, b, opening, life, cards, seats, seed, from, count);
  }
}
