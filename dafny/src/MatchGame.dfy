include "WeightedGame.dfy"
include "Deal.dfy"
include "MatchPlay.dfy"
include "Combinatorics.dfy"

// Two decks racing, counted by winner.
module MatchGame refines Game {
  import opened Decks
  import opened Combinatorics
  import opened MatchPlay
  import TurnEngine
  import opened Mana
  import Deal

  // `untapped` is one shared zero vector for every restored active seat.
  datatype Rules = Rules(cards: seq<TurnEngine.EngineCard>, seats: Seats,
    untapped: seq<nat>, factorials: seq<nat>)

  type State = MatchKey

  ghost predicate Setup(r: Rules)
  {
    r.untapped == ZeroCounts(|r.cards|) &&
    |r.factorials| > 0 && r.factorials == Factorials(|r.factorials| - 1)
  }

  ghost predicate Valid(r: Rules, s: State)
  {
    var width := |r.cards|;
    Setup(r) &&
    |s.position.hand| == |s.position.permanents| == |s.position.library.counts| == width &&
    PlayerWidth(s.defender, width) &&
    DeckSize(s.position.library) < |r.factorials| && DeckSize(s.defender.library) < |r.factorials|
  }

  // A skipped draw is one step of progress, and a card drawn is two.
  ghost function Rank(r: Rules, s: State): nat
  {
    2 * (DeckSize(s.position.library) + DeckSize(s.defender.library)) + (if s.skipDraw then 1 else 0)
  }

  ghost function Completions(r: Rules, s: State): nat
  {
    Factorial(DeckSize(s.position.library)) * Factorial(DeckSize(s.defender.library))
  }

  function CountCompletions(r: Rules, s: State): (completions: nat)
  {
    r.factorials[DeckSize(s.position.library)] * r.factorials[DeckSize(s.defender.library)]
  }

  // Outcome 0 is a win for A and outcome 1 a win for B.
  function Outcomes(r: Rules): nat { 2 }

  function Unshared(r: Rules): (copy: Rules) { r.(cards := TurnEngine.CopyCards(r.cards)) }

  // Play the turn that follows one draw. A win keeps every order of both libraries.
  function {:isolate_assertions} Turn(r: Rules, s: State, draw: nat): (step: Step)
    requires Valid(r, s)
    requires s.skipDraw || DeckSize(s.position.library) == 0 || (draw < |r.cards| && s.position.library.counts[draw] > 0)
    ensures Follows(r, s, step)
    ensures var n := DeckSize(s.position.library);
      StepCompletions(r)(step) == Factorial(if s.skipDraw || n == 0 then n else n - 1) * Factorial(DeckSize(s.defender.library))
  {
    var state := RestoreMatchKey(s, r.untapped);
    match TakeMatchTurn(state, r.cards, r.seats, draw)
    case Continues(next) =>
      RestoreCanonical(next);
      // The seats trade places, and only the library drawn from shrinks.
      assert DeckSize(MatchKeyOf(next).position.library) == DeckSize(s.defender.library);
      assert DeckSize(MatchKeyOf(next).defender.library) ==
        DeckSize(s.position.library) - (if s.skipDraw then 0 else 1);
      assert Completions(r, MatchKeyOf(next)) ==
        Factorial(DeckSize(s.position.library) - (if s.skipDraw then 0 else 1)) * Factorial(DeckSize(s.defender.library));
      Pending(MatchKeyOf(next))
    case Won(winner) =>
      var n := DeckSize(s.position.library);
      var left := if s.skipDraw || n == 0 then n else n - 1;
      Done(if winner == A then 0 else 1, r.factorials[left] * r.factorials[DeckSize(s.defender.library)])
  }

  // Draw one copy of an owed card before the turn.
  function Owed(r: Rules, s: State, card: nat): (step: Step)
    requires Valid(r, s) && card < |r.cards| && s.position.library.counts[card] > 0 && s.owed > 0 && DeckSize(s.position.library) > 0
    ensures step.Pending? && Follows(r, s, step)
    ensures StepCompletions(r)(step) ==
      Factorial(DeckSize(s.position.library) - 1) * Factorial(DeckSize(s.defender.library))
  {
    var library := RemoveAvailableCard(s.position.library, card);
    var position := s.position.(hand := s.position.hand[card := s.position.hand[card] + 1], library := library);
    Pending(s.(position := position, owed := s.owed - 1))
  }

  // Put one copy of a card of the defender's library into the graveyard.
  function Milled(r: Rules, s: State, card: nat): (step: Step)
    requires Valid(r, s) && card < |r.cards| && s.defender.library.counts[card] > 0 && s.milling > 0
    requires DeckSize(s.defender.library) > 0
    ensures step.Pending? && Follows(r, s, step)
    ensures StepCompletions(r)(step) ==
      Factorial(DeckSize(s.position.library)) * Factorial(DeckSize(s.defender.library) - 1)
  {
    var library := RemoveAvailableCard(s.defender.library, card);
    Pending(s.(defender := s.defender.(library := library), milling := s.milling - 1))
  }

  // What a search reads of the active player.
  function Searcher(s: State): TurnEngine.GameState
  {
    TurnEngine.GameState(s.position.hand, s.position.permanents, EmptyMana, s.position.life, s.position.turn, 0,
      TurnEngine.SpellPhase)
  }

  // The active player's searching land finds its basic before anything is drawn.
  predicate Searching(r: Rules, s: State)
  {
    TurnEngine.Searches(Searcher(s), r.cards, s.position.library.counts)
  }

  function Searched(r: Rules, s: State): (step: Step)
    requires Valid(r, s) && Searching(r, s)
    ensures step.Pending? && Follows(r, s, step)
    ensures StepCompletions(r)(step) ==
      Factorial(DeckSize(s.position.library) - 1) * Factorial(DeckSize(s.defender.library))
    ensures DeckSize(step.state.position.library) + 1 == DeckSize(s.position.library)
  {
    var game := Searcher(s);
    var found := TurnEngine.WantedBasic(game, r.cards, s.position.library.counts, 0, |r.cards|);
    var library := RemoveAvailableCard(s.position.library, found);
    var position := s.position.(permanents := TurnEngine.Search(game, r.cards, found).permanents, library := library);
    Pending(s.(position := position))
  }

  function Expand(r: Rules, s: State): (steps: seq<(nat, Step)>)
  {
    var library := s.position.library;
    if s.milling > 0 && DeckSize(s.defender.library) > 0 then
      seq(|r.cards|, i requires 0 <= i < |r.cards| =>
        var other := s.defender.library;
        if other.counts[i] == 0 then (0, Done(0, 0)) else (other.counts[i], Milled(r, s, i)))
    else if Searching(r, s) then
      // The search stands for every card the removed one could have been.
      [(DeckSize(library), Searched(r, s))]
    else if s.owed > 0 && DeckSize(library) > 0 then
      seq(|r.cards|, i requires 0 <= i < |r.cards| =>
        if library.counts[i] == 0 then (0, Done(0, 0)) else (library.counts[i], Owed(r, s, i)))
    else if s.skipDraw || DeckSize(library) == 0 then
      [(1, Turn(r, s, 0))]
    else
      seq(|r.cards|, i requires 0 <= i < |r.cards| =>
        if library.counts[i] == 0 then (0, Done(0, 0)) else (library.counts[i], Turn(r, s, i)))
  }

  // Each of the steps that only move a card out of a library keeps the count.
  lemma MillConserves(r: Rules, s: State)
    requires Valid(r, s) && s.milling > 0 && DeckSize(s.defender.library) > 0
    ensures Sum(Expand(r, s), StepCompletions(r)) == Completions(r, s)
  {
    var n := DeckSize(s.position.library);
    var m := DeckSize(s.defender.library);
    var counts := s.defender.library.counts;
    var steps := Expand(r, s);
    forall i | 0 <= i < |counts|
      ensures steps[i].0 == counts[i]
      ensures counts[i] > 0 ==> StepCompletions(r)(steps[i].1) == Factorial(n) * Factorial(m - 1)
    {
      if counts[i] > 0 {
        assert steps[i] == (counts[i], Milled(r, s, i));
      }
    }
    Deal.DrawEach(steps, StepCompletions(r), counts, Factorial(n) * Factorial(m - 1));
    SwapFactor(m, Factorial(n), Factorial(m - 1));
    assert Factorial(m) == m * Factorial(m - 1);
  }

  lemma SwapFactor(a: nat, b: nat, c: nat)
    ensures a * (b * c) == b * (a * c)
  {}

  lemma SearchConserves(r: Rules, s: State)
    requires Valid(r, s) && !(s.milling > 0 && DeckSize(s.defender.library) > 0) && Searching(r, s)
    ensures Sum(Expand(r, s), StepCompletions(r)) == Completions(r, s)
  {
    var n := DeckSize(s.position.library);
    var other := Factorial(DeckSize(s.defender.library));
    assert Expand(r, s) == [(n, Searched(r, s))];
    assert Sum(Expand(r, s), StepCompletions(r)) == n * (Factorial(n - 1) * other);
    assert Factorial(n) == n * Factorial(n - 1);
    AssociateWeights(n, Factorial(n - 1), other);
  }

  lemma DrawConserves(r: Rules, s: State)
    requires Valid(r, s) && !(s.milling > 0 && DeckSize(s.defender.library) > 0) && !Searching(r, s)
    requires !((s.owed == 0 || DeckSize(s.position.library) == 0) && (s.skipDraw || DeckSize(s.position.library) == 0))
    ensures Sum(Expand(r, s), StepCompletions(r)) == Completions(r, s)
  {
    var n := DeckSize(s.position.library);
    var other := Factorial(DeckSize(s.defender.library));
    Deal.DrawEach(Expand(r, s), StepCompletions(r), s.position.library.counts, Factorial(n - 1) * other);
    assert Factorial(n) == n * Factorial(n - 1);
    AssociateWeights(n, Factorial(n - 1), other);
  }

  lemma Conserves(r: Rules, s: State)
  {
    var n := DeckSize(s.position.library);
    if s.milling > 0 && DeckSize(s.defender.library) > 0 {
      MillConserves(r, s);
    } else if Searching(r, s) {
      SearchConserves(r, s);
    } else if (s.owed == 0 || n == 0) && (s.skipDraw || n == 0) {
      var steps: seq<(nat, Step)> := Expand(r, s);
      assert steps == [(1, Turn(r, s, 0))];
      assert Sum(steps, StepCompletions(r)) == StepCompletions(r)(Turn(r, s, 0));
    } else {
      DrawConserves(r, s);
    }
  }
}

module MatchSolver refines WeightedGame {
  import G = MatchGame
}
