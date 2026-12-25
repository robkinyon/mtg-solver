// The proofs of the statements in Statements.dfy.
include "Statements.dfy"

module GameGuarantees refines GameStatements {
  lemma DECK_1_1... {}
  lemma DECK_1_2... {}
  lemma GAME_1_1... {}
  lemma GAME_1_2... {}
  lemma GAME_1_3... {}
  lemma GAME_1_4... {}
  lemma GAME_2_1... {}

  method SAMPLE_1_1...
  {
    winners := MatchSample.PlayGames(a, b, opening, life, cards, seats, seed, from, count);
  }
}
