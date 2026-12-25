// The proofs of the statements in Statements.dfy.
include "Statements.dfy"

module GameGuarantees refines GameStatements {
  // Spec: DECK-1.1, "a draw takes one copy of the card drawn; every other card keeps its count".
  // Why: a draw that lost or copied a card would change every later draw.
  lemma DECK_1_1... {}

  // Spec: DECK-1.2, "the card drawn joins the drawer's hand, and the draw changes nothing else".
  // Why: DECK-1.1 covers the library; this covers where the card goes.
  lemma DECK_1_2... {}

  // Spec: GAME-1.1, "after a turn that does not end the game, the other player moves".
  // Why: without it a player could take two turns running.
  lemma GAME_1_1... {}

  // Spec: GAME-1.2, "no turn after the first is a first turn".
  // Why: only a first turn skips the draw.
  lemma GAME_1_2... {}

  // Spec: GAME-1.3, "the first turn takes no card from a library".
  // Why: the player who opens must not gain a card.
  lemma GAME_1_3... {}

  // Spec: GAME-1.4, "every later turn takes one card from the mover's library".
  // Why: the library the next turn sees must be the smaller one.
  lemma GAME_1_4... {}

  // Spec: GAME-2.1, "a turn after the first, with an empty library, is won by the opponent".
  // Why: it is how a game with no damage still ends.
  lemma GAME_2_1... {}

  // Spec: SAMPLE-1.1, "in a run of any length, entry n is the winner of game n".
  // Why: asking for more games must not change the games already sampled.
  method SAMPLE_1_1...
  {
    winners := MatchSample.PlayGames(a, b, opening, life, cards, seats, seed, from, count);
  }
}
