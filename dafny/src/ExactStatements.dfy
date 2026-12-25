// The exact-solving clauses of spec/goals.md, as statements without proofs.
// People review this file; ExactGuarantees.dfy refines it and may not add
// preconditions. A different solver is held to these by refining it too.
include "MatchAnalysis.dfy"

abstract module ExactStatements {
  import opened Decks
  import opened MatchPlay
  import opened Combinatorics
  import opened MatchAnalysis
  import MatchGame
  import Deal
  import TurnEngine

  // The number of orders of what is left of both libraries that `winner` wins
  // from s. EXACT-1.1 to 1.5 say what it is in every case, each in terms of
  // states nearer the end, so only one function satisfies them.
  ghost function Wins(r: MatchGame.Rules, s: MatchKey, winner: Side): nat
    requires MatchGame.Valid(r, s)

  // The orders `winner` wins after one step: from the state it leads to, or
  // every order left if the step ends the game in their favour.
  ghost function After(r: MatchGame.Rules, step: MatchGame.Step, winner: Side): nat
    requires step.Pending? ==> MatchGame.Valid(r, step.state)
  {
    match step
    case Pending(state) => Wins(r, state, winner)
    case Done(outcome, completions) => if outcome == (if winner == A then 0 else 1) then completions else 0
  }

  // The sum over card types of the copies counted times the value of that type.
  ghost function Each(counts: seq<nat>, value: nat -> nat): nat
  {
    if |counts| == 0 then 0 else
      Each(counts[..|counts| - 1], value) + counts[|counts| - 1] * value(|counts| - 1)
  }

  // The mover owes the opponent's library a milled card.
  ghost predicate Milling(r: MatchGame.Rules, s: MatchKey)
  {
    s.milling > 0 && DeckSize(s.defender.library) > 0
  }

  // With nothing to mill or search for, the mover owes themself a card.
  ghost predicate Owing(r: MatchGame.Rules, s: MatchKey)
  {
    s.owed > 0 && DeckSize(s.position.library) > 0
  }

  lemma EXACT_1_1(r: MatchGame.Rules, s: MatchKey, winner: Side)
    requires MatchGame.Valid(r, s) && Milling(r, s)
    ensures Wins(r, s, winner) == Each(s.defender.library.counts, (i: nat) =>
      if i < |r.cards| && i < |s.defender.library.counts| && s.defender.library.counts[i] > 0
      then After(r, MatchGame.Milled(r, s, i), winner) else 0)

  lemma EXACT_1_2(r: MatchGame.Rules, s: MatchKey, winner: Side)
    requires MatchGame.Valid(r, s) && !Milling(r, s) && MatchGame.Searching(r, s)
    ensures Wins(r, s, winner) == DeckSize(s.position.library) * After(r, MatchGame.Searched(r, s), winner)

  lemma EXACT_1_3(r: MatchGame.Rules, s: MatchKey, winner: Side)
    requires MatchGame.Valid(r, s) && !Milling(r, s) && !MatchGame.Searching(r, s) && Owing(r, s)
    ensures Wins(r, s, winner) == Each(s.position.library.counts, (i: nat) =>
      if i < |r.cards| && i < |s.position.library.counts| && s.position.library.counts[i] > 0
      then After(r, MatchGame.Owed(r, s, i), winner) else 0)

  lemma EXACT_1_4(r: MatchGame.Rules, s: MatchKey, winner: Side)
    requires MatchGame.Valid(r, s) && !Milling(r, s) && !MatchGame.Searching(r, s) && !Owing(r, s)
    requires !s.skipDraw && DeckSize(s.position.library) > 0
    ensures Wins(r, s, winner) == Each(s.position.library.counts, (i: nat) =>
      if i < |r.cards| && i < |s.position.library.counts| && s.position.library.counts[i] > 0
      then After(r, MatchGame.Turn(r, s, i), winner) else 0)

  lemma EXACT_1_5(r: MatchGame.Rules, s: MatchKey, winner: Side)
    requires MatchGame.Valid(r, s) && !Milling(r, s) && !MatchGame.Searching(r, s) && !Owing(r, s)
    requires s.skipDraw || DeckSize(s.position.library) == 0
    ensures Wins(r, s, winner) == After(r, MatchGame.Turn(r, s, 0), winner)

  lemma EXACT_1_6(r: MatchGame.Rules, s: MatchKey)
    requires MatchGame.Valid(r, s)
    ensures Wins(r, s, A) + Wins(r, s, B) ==
      Factorial(DeckSize(s.position.library)) * Factorial(DeckSize(s.defender.library))

  // The wins over every pair of opening hands, each counted once for every
  // order of draws that deals it, with `first` on the play.
  ghost function OpeningWins(a: Deck, b: Deck, opening: nat, life: nat, cards: seq<TurnEngine.EngineCard>,
      seats: Seats, first: Side, winner: Side): nat
  {
    var r := MatchRules(a, b, opening, cards, seats);
    Deal.DealValue(Deal.Undealt(a), OpeningDraw(a, opening), (x: Deal.Opening) =>
      Deal.DealValue(Deal.Undealt(b), OpeningDraw(b, opening), (y: Deal.Opening) =>
        var key := OpeningKey(r.untapped, x, y, first, life);
        if MatchGame.Valid(r, key) then Wins(r, key, winner) else 0))
  }

  // Counts leave out the orders in which each opening hand was drawn.
  method EXACT_2_1(a: Deck, b: Deck, opening: nat, life: nat, cards: seq<TurnEngine.EngineCard>, seats: Seats)
      returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    ensures var orders := OpeningOrders(a, b, opening);
      result.aStarts.a * orders == OpeningWins(a, b, opening, life, cards, seats, A, A) &&
      result.aStarts.b * orders == OpeningWins(a, b, opening, life, cards, seats, A, B) &&
      result.bStarts.a * orders == OpeningWins(a, b, opening, life, cards, seats, B, A) &&
      result.bStarts.b * orders == OpeningWins(a, b, opening, life, cards, seats, B, B)

  // One starting player's counts and remainder bound the true wins.
  ghost predicate Bounds(a: Deck, b: Deck, opening: nat, life: nat, cards: seq<TurnEngine.EngineCard>,
      seats: Seats, first: Side, wins: MatchWins, unknown: nat)
  {
    var orders := OpeningOrders(a, b, opening);
    (wins.a + wins.b + unknown) * orders == Factorial(DeckSize(a)) * Factorial(DeckSize(b)) &&
    wins.a * orders <= OpeningWins(a, b, opening, life, cards, seats, first, A) <= (wins.a + unknown) * orders &&
    wins.b * orders <= OpeningWins(a, b, opening, life, cards, seats, first, B) <= (wins.b + unknown) * orders
  }

  // A budget of zero is no limit.
  method EXACT_2_2(a: Deck, b: Deck, opening: nat, life: nat, cards: seq<TurnEngine.EngineCard>, seats: Seats,
      budget: nat) returns (result: Matchup, aUnknown: nat, bUnknown: nat)
    requires |a.counts| == |cards| == |b.counts|
    ensures Bounds(a, b, opening, life, cards, seats, A, result.aStarts, aUnknown)
    ensures Bounds(a, b, opening, life, cards, seats, B, result.bStarts, bUnknown)
    ensures budget == 0 ==> aUnknown == 0 && bUnknown == 0
}
