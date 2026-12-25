// The clauses of spec/goals.md, as statements without proofs. People review this
// file; Guarantees.dfy refines it and may not add preconditions.
include "MatchSample.dfy"

abstract module GameStatements {
  import opened Decks
  import opened MatchPlay
  import TurnEngine
  import MatchAnalysis
  import MatchSample

  // A state and the card it draws, as a turn accepts them.
  ghost predicate Takes(state: MatchState, cards: seq<TurnEngine.EngineCard>, draw: nat)
  {
    PlayerWidth(state.a, |cards|) && PlayerWidth(state.b, |cards|) &&
    (state.skipDraw || DeckSize(Seat(state, state.active).library) == 0 ||
      (draw < |cards| && Seat(state, state.active).library.counts[draw] > 0))
  }

  lemma DECK_1_1(library: Deck, card: nat)
    requires card < |library.counts| && library.counts[card] > 0
    ensures RemoveAvailableCard(library, card).counts == library.counts[card := library.counts[card] - 1]

  lemma DECK_1_2(state: TurnEngine.GameState, card: nat)
    requires card < |state.hand|
    ensures TurnEngine.AddDrawnCardToHand(state, card) == state.(hand := state.hand[card := state.hand[card] + 1])

  lemma GAME_1_1(state: MatchState, cards: seq<TurnEngine.EngineCard>, seats: Seats, draw: nat)
    requires Takes(state, cards, draw)
    ensures var step := TakeMatchTurn(state, cards, seats, draw);
      step.Continues? ==> step.state.active == Opponent(state.active)

  lemma GAME_1_2(state: MatchState, cards: seq<TurnEngine.EngineCard>, seats: Seats, draw: nat)
    requires Takes(state, cards, draw)
    ensures var step := TakeMatchTurn(state, cards, seats, draw);
      step.Continues? ==> !step.state.skipDraw

  lemma GAME_1_3(state: MatchState, cards: seq<TurnEngine.EngineCard>, seats: Seats, draw: nat)
    requires Takes(state, cards, draw) && state.skipDraw
    ensures var step := TakeMatchTurn(state, cards, seats, draw);
      step.Continues? ==> Seat(step.state, state.active).library == Seat(state, state.active).library

  lemma GAME_1_4(state: MatchState, cards: seq<TurnEngine.EngineCard>, seats: Seats, draw: nat)
    requires Takes(state, cards, draw) && !state.skipDraw
    ensures var step := TakeMatchTurn(state, cards, seats, draw);
      step.Continues? ==> (draw < |cards| && Seat(state, state.active).library.counts[draw] > 0 &&
        Seat(step.state, state.active).library == RemoveAvailableCard(Seat(state, state.active).library, draw))

  lemma GAME_2_1(state: MatchState, cards: seq<TurnEngine.EngineCard>, seats: Seats, draw: nat)
    requires Takes(state, cards, draw) && !state.skipDraw
    requires DeckSize(Seat(state, state.active).library) == 0
    ensures TakeMatchTurn(state, cards, seats, draw) == Won(Opponent(state.active))

  method SAMPLE_1_1(a: Deck, b: Deck, opening: nat, life: nat, cards: seq<TurnEngine.EngineCard>, seats: Seats,
      seed: nat, from: nat, count: nat) returns (winners: seq<nat>)
    requires |a.counts| == |cards| == |b.counts|
    requires seed < 0x1_0000_0000_0000_0000 && from + count <= 0x1_0000_0000
    ensures |winners| == count
    ensures forall i | 0 <= i < count :: (winners[i] == MatchSample.SampledWinner(
      MatchAnalysis.MatchRules(a, b, opening, cards, seats), a, b, opening, life, seed, from + i))
}
