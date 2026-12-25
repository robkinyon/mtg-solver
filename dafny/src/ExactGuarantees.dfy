// The proofs of the statements in ExactStatements.dfy, by the solver that
// merges equal states.
include "ExactStatements.dfy"

module ExactGuarantees refines ExactStatements {
  import opened Weighted
  import MatchSolver

  // Spec: EXACT-1, "a count of the deck orders each player wins".
  // Why: the solver's reference recurrence is that count, with a win valued one.
  ghost function Wins... {
    MatchSolver.Value(r, s, Only(winner))
  }

  // Spec: EXACT-1.1 to 1.5, each case of one step.
  // Why: the recurrence sums over the game's steps; the cases name those steps.
  lemma Stepped(r: MatchGame.Rules, s: MatchKey, winner: Side)
    requires MatchGame.Valid(r, s)
    ensures Wins(r, s, winner) == Sum(MatchGame.Expand(r, s), MatchSolver.Worth(r, Only(winner)))
  {
    MatchSolver.StepsAreSum(r, s, MatchGame.Expand(r, s), Only(winner));
  }

  // Spec: EXACT-1.1 to 1.6, "the orders a player wins after one step".
  // Why: a step is worth to the solver what the statements say follows it.
  lemma WorthIsAfter(r: MatchGame.Rules, step: MatchGame.Step, winner: Side)
    requires step.Pending? ==> MatchGame.Valid(r, step.state)
    ensures MatchSolver.Worth(r, Only(winner))(step) == After(r, step, winner)
  {}

  // Spec: EXACT-1.1, 1.3 and 1.4, "each card type weighted by its copies".
  // Why: the solver lists one weighted step per card type.
  lemma SumEach(steps: seq<(nat, MatchGame.Step)>, measure: MatchGame.Step -> nat, counts: seq<nat>,
      value: nat -> nat)
    requires |steps| == |counts|
    requires forall i | 0 <= i < |counts| :: (steps[i].0 == counts[i] &&
      (counts[i] > 0 ==> measure(steps[i].1) == value(i)))
    ensures Sum(steps, measure) == Each(counts, value)
  {
    if |steps| > 0 {
      var n := |steps| - 1;
      SumEach(steps[..n], measure, counts[..n], value);
    }
  }

  // Spec: EXACT-1.1, "while a card is to be milled".
  // Why: proves that case.
  lemma EXACT_1_1... {
    var counts := s.defender.library.counts;
    var value := (i: nat) =>
      if i < |r.cards| && i < |counts| && counts[i] > 0 then After(r, MatchGame.Milled(r, s, i), winner) else 0;
    var steps := MatchGame.Expand(r, s);
    forall i | 0 <= i < |counts|
      ensures steps[i].0 == counts[i]
      ensures counts[i] > 0 ==> MatchSolver.Worth(r, Only(winner))(steps[i].1) == value(i)
    {
      if counts[i] > 0 {
        assert steps[i] == (counts[i], MatchGame.Milled(r, s, i));
        WorthIsAfter(r, steps[i].1, winner);
      }
    }
    SumEach(steps, MatchSolver.Worth(r, Only(winner)), counts, value);
    Stepped(r, s, winner);
  }

  // Spec: EXACT-1.2, "while a land searches".
  // Why: proves that case.
  lemma EXACT_1_2... {
    var step := MatchGame.Searched(r, s);
    var steps := MatchGame.Expand(r, s);
    assert steps == [(DeckSize(s.position.library), step)];
    assert Sum(steps, MatchSolver.Worth(r, Only(winner))) ==
      DeckSize(s.position.library) * MatchSolver.Worth(r, Only(winner))(step);
    WorthIsAfter(r, step, winner);
    Stepped(r, s, winner);
  }

  // Spec: EXACT-1.3, "while the mover is owed a card".
  // Why: proves that case.
  lemma EXACT_1_3... {
    var counts := s.position.library.counts;
    var value := (i: nat) =>
      if i < |r.cards| && i < |counts| && counts[i] > 0 then After(r, MatchGame.Owed(r, s, i), winner) else 0;
    var steps := MatchGame.Expand(r, s);
    forall i | 0 <= i < |counts|
      ensures steps[i].0 == counts[i]
      ensures counts[i] > 0 ==> MatchSolver.Worth(r, Only(winner))(steps[i].1) == value(i)
    {
      if counts[i] > 0 {
        assert steps[i] == (counts[i], MatchGame.Owed(r, s, i));
        WorthIsAfter(r, steps[i].1, winner);
      }
    }
    SumEach(steps, MatchSolver.Worth(r, Only(winner)), counts, value);
    Stepped(r, s, winner);
  }

  // Spec: EXACT-1.4, "a turn that begins with a draw".
  // Why: proves that case.
  lemma EXACT_1_4... {
    var counts := s.position.library.counts;
    var value := (i: nat) =>
      if i < |r.cards| && i < |counts| && counts[i] > 0 then After(r, MatchGame.Turn(r, s, i), winner) else 0;
    var steps := MatchGame.Expand(r, s);
    forall i | 0 <= i < |counts|
      ensures steps[i].0 == counts[i]
      ensures counts[i] > 0 ==> MatchSolver.Worth(r, Only(winner))(steps[i].1) == value(i)
    {
      if counts[i] > 0 {
        assert steps[i] == (counts[i], MatchGame.Turn(r, s, i));
        WorthIsAfter(r, steps[i].1, winner);
      }
    }
    SumEach(steps, MatchSolver.Worth(r, Only(winner)), counts, value);
    Stepped(r, s, winner);
  }

  // Spec: EXACT-1.5, "a turn with nothing to draw".
  // Why: proves that case.
  lemma EXACT_1_5... {
    var step := MatchGame.Turn(r, s, 0);
    var steps := MatchGame.Expand(r, s);
    assert steps == [(1, step)];
    assert Sum(steps, MatchSolver.Worth(r, Only(winner))) == MatchSolver.Worth(r, Only(winner))(step);
    WorthIsAfter(r, step, winner);
    Stepped(r, s, winner);
  }

  // Spec: EXACT-1.6, "the two players' wins are every order left".
  // Why: valuing every outcome as one counts the orders, and each has one winner.
  lemma EXACT_1_6... {
    Split(r, s);
    MatchSolver.Normalized(r, s);
  }

  // Spec: EXACT-1.6, "each order has one winner".
  // Why: the two valuations add to the valuation that counts every outcome.
  lemma Split(r: MatchGame.Rules, s: MatchKey)
    requires MatchGame.Valid(r, s)
    ensures MatchSolver.Value(r, s, Only(A)) + MatchSolver.Value(r, s, Only(B)) == MatchSolver.Value(r, s, _ => 1)
    decreases MatchGame.Rank(r, s)
  {
    var steps: seq<(nat, MatchGame.Step)> := MatchGame.Expand(r, s);
    var one: nat -> nat := _ => 1;
    forall p <- steps
      ensures MatchSolver.Worth(r, Only(A))(p.1) + MatchSolver.Worth(r, Only(B))(p.1) ==
        MatchSolver.Worth(r, one)(p.1)
    {
      assert MatchSolver.G.Follows(r, s, p.1);
      if p.1.Pending? {
        Split(r, p.1.state);
      }
    }
    SumAdds(steps, MatchSolver.Worth(r, Only(A)), MatchSolver.Worth(r, Only(B)), MatchSolver.Worth(r, one));
    MatchSolver.StepsAreSum(r, s, steps, Only(A));
    MatchSolver.StepsAreSum(r, s, steps, Only(B));
    MatchSolver.StepsAreSum(r, s, steps, one);
  }

  // Spec: EXACT-1.6, "each order has one winner".
  // Why: values that add on every step add in the total.
  lemma SumAdds<T>(items: seq<(nat, T)>, first: T -> nat, second: T -> nat, both: T -> nat)
    requires forall p <- items :: first(p.1) + second(p.1) == both(p.1)
    ensures Sum(items, first) + Sum(items, second) == Sum(items, both)
  {
    if |items| > 0 {
      var n := |items| - 1;
      var last := items[n];
      assert last in items;
      SumAdds(items[..n], first, second, both);
      assert last.0 * first(last.1) + last.0 * second(last.1) == last.0 * both(last.1);
    }
  }

  // Spec: EXACT-2, "the wins over every pair of opening hands".
  // Why: values that agree on every hand deal to the same total.
  lemma DealSame(dealt: Deal.Opening, k: nat, f: Deal.Opening -> nat, g: Deal.Opening -> nat)
    requires forall x: Deal.Opening :: f(x) == g(x)
    ensures Deal.DealValue(dealt, k, f) == Deal.DealValue(dealt, k, g)
    decreases k
  {
    if k > 0 {
      forall x: Deal.Opening {:trigger Deal.Drawn(k - 1, f)(x)}
        ensures Deal.Drawn(k - 1, f)(x) == Deal.Drawn(k - 1, g)(x)
      {
        DealSame(x, k - 1, f, g);
      }
      SumSame(Deal.Draws(dealt), Deal.Drawn(k - 1, f), Deal.Drawn(k - 1, g));
    }
  }

  // Spec: EXACT-2, "the wins over every pair of opening hands".
  // Why: the solver states its counts against its own name for that sum.
  lemma SameReference(a: Deck, b: Deck, opening: nat, life: nat, cards: seq<TurnEngine.EngineCard>,
      seats: Seats, first: Side, winner: Side)
    ensures ReferenceWin(a, b, opening, life, first, cards, seats, winner) ==
      OpeningWins(a, b, opening, life, cards, seats, first, winner)
  {
    var r := MatchRules(a, b, opening, cards, seats);
    var inner := (x: Deal.Opening) =>
      Deal.DealValue(Deal.Undealt(b), OpeningDraw(b, opening), (y: Deal.Opening) =>
        var key := OpeningKey(r.untapped, x, y, first, life);
        if MatchGame.Valid(r, key) then Wins(r, key, winner) else 0);
    var against := Against(b, OpeningDraw(b, opening), Join(r, first, life), MatchSolver.Measure(r, Only(winner)));
    forall x: Deal.Opening {:trigger against(x)}
      ensures against(x) == inner(x)
    {
      DealSame(Deal.Undealt(b), OpeningDraw(b, opening),
        MatchSolver.Partner(Join(r, first, life), MatchSolver.Measure(r, Only(winner)), x),
        (y: Deal.Opening) =>
          var key := OpeningKey(r.untapped, x, y, first, life);
          if MatchGame.Valid(r, key) then Wins(r, key, winner) else 0);
    }
    DealSame(Deal.Undealt(a), OpeningDraw(a, opening), against, inner);
  }

  // Spec: EXACT-2.1, "with no limit, each count is the wins".
  // Why: the answer a solver exists to give.
  method EXACT_2_1... {
    result := AnalyzeDeckMatch(a, b, opening, life, cards, seats);
    SameReference(a, b, opening, life, cards, seats, A, A);
    SameReference(a, b, opening, life, cards, seats, A, B);
    SameReference(a, b, opening, life, cards, seats, B, A);
    SameReference(a, b, opening, life, cards, seats, B, B);
    assert WinnerCount(result.aStarts, A) == result.aStarts.a && WinnerCount(result.aStarts, B) == result.aStarts.b;
    assert WinnerCount(result.bStarts, A) == result.bStarts.a && WinnerCount(result.bStarts, B) == result.bStarts.b;
  }

  // Spec: EXACT-2.2, "with a limit, the counts bound the wins".
  // Why: a solver that runs out of room must still say what it knows, truly.
  method EXACT_2_2... {
    result, aUnknown, bUnknown := AnalyzeDeckMatchWithProgress(a, b, opening, life, cards, seats, budget, null);
    SameReference(a, b, opening, life, cards, seats, A, A);
    SameReference(a, b, opening, life, cards, seats, A, B);
    SameReference(a, b, opening, life, cards, seats, B, A);
    SameReference(a, b, opening, life, cards, seats, B, B);
    assert WinnerCount(result.aStarts, A) == result.aStarts.a && WinnerCount(result.aStarts, B) == result.aStarts.b;
    assert WinnerCount(result.bStarts, A) == result.bStarts.a && WinnerCount(result.bStarts, B) == result.bStarts.b;
  }
}
