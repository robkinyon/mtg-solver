include "WeightedGame.dfy"
include "Deal.dfy"
include "Lookahead.dfy"
include "Combinatorics.dfy"

// One deck played against a passive opponent, counted by winning turn.
module GoldfishGame refines Game {
  import opened Decks
  import opened Combinatorics
  import opened TurnEngine
  import opened Lookahead
  import Utilities
  import Deal

  // Outcome indexes are the winning turns through lastTurn, then exhaustion.
  datatype Rules = Rules(cards: seq<EngineCard>, strategy: Strategy, lookahead: nat,
    lastTurn: nat, factorials: seq<nat>,
    // The decklist, empty where no card reads the graveyard.
    deck: seq<nat> := [])

  // The end of a turn and the cards left in the library.
  datatype State = State(game: GameState, remaining: seq<nat>)

  function Left(s: State): nat { DeckSize(Deck(s.remaining)) }

  ghost predicate Valid(r: Rules, s: State)
  {
    |s.game.hand| == |s.game.permanents| == |s.remaining| == |r.cards| &&
    Left(s) < |r.factorials| && r.factorials == Factorials(|r.factorials| - 1) &&
    s.game.turn + Left(s) <= r.lastTurn
  }

  ghost function Rank(r: Rules, s: State): nat { Left(s) }

  ghost function Completions(r: Rules, s: State): nat { Factorial(Left(s)) }

  function CountCompletions(r: Rules, s: State): (completions: nat) { r.factorials[Left(s)] }

  function Outcomes(r: Rules): nat { r.lastTurn + 2 }

  function Unshared(r: Rules): (copy: Rules) { r.(cards := CopyCards(r.cards)) }

  predicate Finished(s: State) { s.game.life == 0 || Left(s) == 0 }

  // A finished game keeps every order of its undrawn cards.
  function Settle(r: Rules, s: State): (step: Step)
    requires Valid(r, s)
    ensures step == if !Finished(s) then Pending(s)
      else Done(if s.game.life == 0 then s.game.turn else r.lastTurn + 1, Completions(r, s))
  {
    if s.game.life == 0 then Done(s.game.turn, r.factorials[Left(s)])
    else if Left(s) == 0 then Done(r.lastTurn + 1, 1)
    else Pending(s)
  }

  // Draw one copy of a card and play the following turn.
  function Successor(r: Rules, s: State, card: nat): (next: State)
    requires Valid(r, s) && card < |r.cards| && s.remaining[card] > 0
    ensures Valid(r, next) && Left(next) + 1 == Left(s)
  {
    var library := RemoveAvailableCard(Deck(s.remaining), card);
    var horizon := Utilities.Min(r.lookahead, DeckSize(library)) as nat;
    var seen := Seen(r.deck, library.counts);
    var drawn := AddDrawnCardToHand(s.game, card).(seen := seen, regrowths := TurnEngine.SumCounts(seen));
    State(RunPlannedTurn(drawn, r.cards, r.strategy, horizon), library.counts)
  }

  // Draw one copy of an owed card without taking a turn.
  function Owed(r: Rules, s: State, card: nat): (next: State)
    requires Valid(r, s) && card < |r.cards| && s.remaining[card] > 0 && s.game.owed > 0
    ensures Valid(r, next) && Left(next) + 1 == Left(s)
  {
    var library := RemoveAvailableCard(Deck(s.remaining), card);
    State(AddDrawnCardToHand(s.game, card).(owed := s.game.owed - 1), library.counts)
  }

  // Put one copy of a card into the graveyard without taking a turn.
  function Milled(r: Rules, s: State, card: nat): (next: State)
    requires Valid(r, s) && card < |r.cards| && s.remaining[card] > 0 && s.game.milling > 0
    ensures Valid(r, next) && Left(next) + 1 == Left(s)
  {
    var library := RemoveAvailableCard(Deck(s.remaining), card);
    State(s.game.(milling := s.game.milling - 1), library.counts)
  }

  // Take the searched basic land out of the library. This is no choice of chance.
  function Searched(r: Rules, s: State): (next: State)
    requires Valid(r, s) && Searches(s.game, r.cards, s.remaining)
    ensures Valid(r, next) && Left(next) + 1 == Left(s)
  {
    var found := WantedBasic(s.game, r.cards, s.remaining, 0, |r.cards|);
    var library := RemoveAvailableCard(Deck(s.remaining), found);
    State(Search(s.game, r.cards, found), library.counts)
  }

  function Expand(r: Rules, s: State): (steps: seq<(nat, Step)>)
  {
    if Finished(s) then
      [(1, Settle(r, s))]
    else if s.game.milling > 0 then
      seq(|r.cards|, i requires 0 <= i < |r.cards| =>
        if s.remaining[i] == 0 then (0, Done(0, 0)) else (s.remaining[i], Settle(r, Milled(r, s, i))))
    else if Searches(s.game, r.cards, s.remaining) then
      // The search stands for every card the removed one could have been.
      [(Left(s), Settle(r, Searched(r, s)))]
    else if s.game.owed > 0 then
      seq(|r.cards|, i requires 0 <= i < |r.cards| =>
        if s.remaining[i] == 0 then (0, Done(0, 0)) else (s.remaining[i], Settle(r, Owed(r, s, i))))
    else
      seq(|r.cards|, i requires 0 <= i < |r.cards| =>
        if s.remaining[i] == 0 then (0, Done(0, 0)) else (s.remaining[i], Settle(r, Successor(r, s, i))))
  }

  lemma Conserves(r: Rules, s: State)
  {
    // What a turn or a search does to the cards does not matter, and is costly
    // to reason with.
    hide *;
    reveal Expand, Valid, Left, Finished, Settle, Successor, StepCompletions, Completions, Searched, DeckSize,
      Sum, Factorial;
    var steps: seq<(nat, Step)> := Expand(r, s);
    var n := Left(s);
    if Finished(s) {
      assert steps == [(1, Settle(r, s))];
      assert Sum(steps, StepCompletions(r)) == StepCompletions(r)(Settle(r, s));
    } else if s.game.milling > 0 {
      Deal.DrawEach(steps, StepCompletions(r), s.remaining, Factorial(n - 1));
      assert Factorial(n) == n * Factorial(n - 1);
    } else if Searches(s.game, r.cards, s.remaining) {
      var next := Searched(r, s);
      assert steps == [(n, Settle(r, next))];
      assert StepCompletions(r)(Settle(r, next)) == Factorial(n - 1);
      assert Sum(steps, StepCompletions(r)) == n * Factorial(n - 1);
      assert Factorial(n) == n * Factorial(n - 1);
    } else {
      Deal.DrawEach(steps, StepCompletions(r), s.remaining, Factorial(n - 1));
      assert Factorial(n) == n * Factorial(n - 1);
    }
  }
}

module GoldfishSolver refines WeightedGame {
  import G = GoldfishGame
}
