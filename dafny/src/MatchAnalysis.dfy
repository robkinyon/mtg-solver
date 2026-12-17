include "MatchOpenings.dfy"
include "DrawFrontier.dfy"

module MatchAnalysis {
  import opened MatchPlay
  import opened MatchOpenings
  import opened Decks
  import opened Combinatorics
  import opened Lookahead
  import TurnEngine
  import DrawFrontier
  import NativeMap

  datatype MatchWins = MatchWins(a: nat, b: nat)

  datatype Matchup = Matchup(aStarts: MatchWins, bStarts: MatchWins)

  // All entries count the full suffix weight of the state they represent.
  // Each analysis owns its table so the catalog and lookahead stay fixed for every entry.
  opaque ghost predicate MemoIsNormalized(memo: NativeMap.MutableMap<MatchState, MatchWins>)
    reads memo
  {
    forall state | state in memo.entries ::
      memo.entries[state].a + memo.entries[state].b == CompletionMass(state)
  }

  // Store a completed state's counts without changing the other entries.
  method Remember(memo: NativeMap.MutableMap<MatchState, MatchWins>, state: MatchState, wins: MatchWins)
    requires MemoIsNormalized(memo)
    requires wins.a + wins.b == CompletionMass(state)
    modifies memo
    ensures MemoIsNormalized(memo)
  {
    reveal MemoIsNormalized();
    memo.Put(state, wins);
  }

  // Total physical deals for both opening hands and both ordered libraries.
  ghost function DeckMatchMass(a: Deck, b: Deck, requestedOpening: nat): nat
  {
    var drawA := OpeningDraw(a, requestedOpening);
    var drawB := OpeningDraw(b, requestedOpening);
    Binomial(DeckSize(a), drawA) * Binomial(DeckSize(b), drawB) *
      (Factorial(DeckSize(a) - drawA) * Factorial(DeckSize(b) - drawB))
  }

  // Observe weighted deals as they are accounted for without changing solver state.
  trait MatchProgress {
    method Start(totalDeals: nat)
    method Credit(deals: nat)
    method Report(aStarts: bool, completed: nat, total: nat)
  }

  // Evaluate both starting-player assignments over the same weighted opening compositions.
  method AnalyzeDeckMatch(a: Deck, b: Deck, requestedOpening: nat, life: nat,
      cards: seq<TurnEngine.CardBehavior>, lookahead: nat := DefaultHorizon) returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures result.aStarts.a + result.aStarts.b == DeckMatchMass(a, b, requestedOpening)
    ensures result.bStarts.a + result.bStarts.b == DeckMatchMass(a, b, requestedOpening)
  {
    result := AnalyzeDeckMatchWithProgress(a, b, requestedOpening, life, cards, lookahead, null);
  }

  // Evaluate the same weighted deals with an optional progress observer.
  method {:isolate_assertions} AnalyzeDeckMatchWithProgress(a: Deck, b: Deck, requestedOpening: nat,
      life: nat, cards: seq<TurnEngine.CardBehavior>, lookahead: nat, progress: MatchProgress?)
      returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures result.aStarts.a + result.aStarts.b == DeckMatchMass(a, b, requestedOpening)
    ensures result.bStarts.a + result.bStarts.b == DeckMatchMass(a, b, requestedOpening)
  {
    var aOpeners := OpeningPlayers(a, requestedOpening, life);
    var bOpeners := OpeningPlayers(b, requestedOpening, life);
    var aRemaining := DeckSize(a) - OpeningDraw(a, requestedOpening);
    var bRemaining := DeckSize(b) - OpeningDraw(b, requestedOpening);
    var factorials := BuildFactorialTable(aRemaining + bRemaining);
    if progress != null {
      progress.Start(2 * OpeningMass(aOpeners) * OpeningMass(bOpeners) *
        (factorials[aRemaining] * factorials[bRemaining]));
    }
    var memo := new NativeMap.MutableMap<MatchState, MatchWins>();
    reveal MemoIsNormalized();
    var aStarts := CountOpeningPairs(aOpeners, bOpeners, A, cards, aRemaining, bRemaining, factorials, lookahead, memo, progress);
    var bStarts := CountOpeningPairs(aOpeners, bOpeners, B, cards, aRemaining, bRemaining, factorials, lookahead, memo, progress);
    result := Matchup(aStarts, bStarts);
  }

  // Add wins multiplied by the number of deals represented by the branch.
  function AddWins(total: MatchWins, branch: MatchWins, weight: nat): (wins: MatchWins)
    ensures wins.a + wins.b == total.a + total.b + weight * (branch.a + branch.b)
  {
    DrawFrontier.WeightedSum(total.a + total.b, weight, branch.a, branch.b);
    MatchWins(total.a + weight * branch.a, total.b + weight * branch.b)
  }

  // Weight and add the result of each A opener against the full list of B openers.
  method {:isolate_assertions} CountOpeningPairs(a: seq<WeightedPlayer>, b: seq<WeightedPlayer>,
      first: Side, cards: seq<TurnEngine.CardBehavior>, aRemaining: nat, bRemaining: nat,
      factorials: seq<nat>, lookahead: nat, memo: NativeMap.MutableMap<MatchState, MatchWins>,
      progress: MatchProgress?) returns (wins: MatchWins)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires forall opener <- a :: (PlayerWidth(opener.player, |cards|) &&
      DeckSize(opener.player.library) == aRemaining)
    requires forall opener <- b :: (PlayerWidth(opener.player, |cards|) &&
      DeckSize(opener.player.library) == bRemaining)
    requires aRemaining + bRemaining < |factorials| && FactorialTableIsExact(factorials)
    requires MemoIsNormalized(memo)
    modifies memo
    ensures MemoIsNormalized(memo)
    ensures wins.a + wins.b == OpeningMass(a) * OpeningMass(b) *
      (Factorial(aRemaining) * Factorial(bRemaining))
  {
    ghost var suffixMass := Factorial(aRemaining) * Factorial(bRemaining);
    ghost var perA := OpeningMass(b) * suffixMass;
    var total := |a| * |b|;
    if progress != null {
      progress.Report(first == A, 0, total);
    }
    wins := MatchWins(0, 0);
    var i: nat := 0;
    while i < |a|
      invariant i <= |a|
      invariant MemoIsNormalized(memo)
      invariant wins.a + wins.b == OpeningMass(a[..i]) * perA
    {
      var branch := CountAgainstOpeners(a[i], b, first, cards, bRemaining,
        factorials, lookahead, memo, progress, i * |b|, total);
      ghost var prior := OpeningMass(a[..i]);
      wins := AddWins(wins, branch, a[i].weight);
      OpeningMassConcat(a[..i], [a[i]]);
      assert a[..i] + [a[i]] == a[..i + 1];
      DrawFrontier.WeightedSum(0, perA, prior, a[i].weight);
      i := i + 1;
    }
    assert a[..i] == a;
    DrawFrontier.AssociateWeights(OpeningMass(a), OpeningMass(b), suffixMass);
  }

  // For a fixed A opener, count every B opener and both libraries' subsequent draw orders.
  method {:isolate_assertions} CountAgainstOpeners(a: WeightedPlayer, b: seq<WeightedPlayer>,
      first: Side, cards: seq<TurnEngine.CardBehavior>, bRemaining: nat,
      factorials: seq<nat>, lookahead: nat, memo: NativeMap.MutableMap<MatchState, MatchWins>,
      progress: MatchProgress?, completed: nat, total: nat) returns (wins: MatchWins)
    requires PlayerWidth(a.player, |cards|)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires forall opener <- b :: (PlayerWidth(opener.player, |cards|) &&
      DeckSize(opener.player.library) == bRemaining)
    requires DeckSize(a.player.library) + bRemaining < |factorials| && FactorialTableIsExact(factorials)
    requires MemoIsNormalized(memo)
    modifies memo
    ensures MemoIsNormalized(memo)
    ensures wins.a + wins.b == OpeningMass(b) * (Factorial(DeckSize(a.player.library)) * Factorial(bRemaining))
  {
    ghost var suffixMass := Factorial(DeckSize(a.player.library)) * Factorial(bRemaining);
    wins := MatchWins(0, 0);
    var i: nat := 0;
    while i < |b|
      invariant i <= |b|
      invariant MemoIsNormalized(memo)
      invariant wins.a + wins.b == OpeningMass(b[..i]) * suffixMass
    {
      var start := MatchState(a.player, b[i].player, first, true);
      var openingWeight := if progress == null then 0 else a.weight * b[i].weight;
      var branch := CountSuffixes(start, cards, factorials, lookahead, memo, progress, openingWeight);
      CompletionMassBySeat(start, A);
      ghost var prior := OpeningMass(b[..i]);
      wins := AddWins(wins, branch, b[i].weight);
      OpeningMassConcat(b[..i], [b[i]]);
      assert b[..i] + [b[i]] == b[..i + 1];
      calc {
        wins.a + wins.b;
      == prior * suffixMass + b[i].weight * suffixMass;
      == { DrawFrontier.WeightedSum(0, suffixMass, prior, b[i].weight); }
        (prior + b[i].weight) * suffixMass;
      == OpeningMass(b[..i + 1]) * suffixMass;
      }
      i := i + 1;
      if progress != null {
        progress.Report(first == A, completed + i, total);
      }
    }
    assert b[..i] == b;
  }

  // Count all physical ways the two independent remaining libraries can be ordered.
  opaque ghost function CompletionMass(state: MatchState): nat
  {
    Factorial(DeckSize(state.a.library)) * Factorial(DeckSize(state.b.library))
  }

  // The completion weight is the same whichever seat is the active player.
  lemma CompletionMassBySeat(state: MatchState, side: Side)
    ensures CompletionMass(state) ==
      Factorial(DeckSize(Seat(state, side).library)) *
      Factorial(DeckSize(Seat(state, Opponent(side)).library))
  {
    reveal CompletionMass();
  }

  // Put all completions of a finished game in its winner's bucket.
  function WinnerWeight(side: Side, mass: nat): MatchWins
  {
    if side == A then MatchWins(mass, 0) else MatchWins(0, mass)
  }

  // Count the outcomes of all remaining draw orders from a selected pair of opening hands.
  method AnalyzeMatch(start: MatchState, cards: seq<TurnEngine.CardBehavior>,
      lookahead: nat := DefaultHorizon) returns (wins: MatchWins)
    requires PlayerWidth(start.a, |cards|) && PlayerWidth(start.b, |cards|)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures wins.a + wins.b == CompletionMass(start)
  {
    var factorials := BuildFactorialTable(DeckSize(start.a.library) + DeckSize(start.b.library));
    var memo := new NativeMap.MutableMap<MatchState, MatchWins>();
    reveal MemoIsNormalized();
    wins := CountSuffixes(start, cards, factorials, lookahead, memo, null, 0);
  }

  // Weight each draw by its remaining copies. Credit terminal and cached suffixes once,
  // multiplied by the physical openings and draw choices on the path to this state.
  method {:isolate_assertions} CountSuffixes(state: MatchState, cards: seq<TurnEngine.CardBehavior>,
      factorials: seq<nat>, lookahead: nat, memo: NativeMap.MutableMap<MatchState, MatchWins>,
      progress: MatchProgress?, prefixWeight: nat) returns (wins: MatchWins)
    requires PlayerWidth(state.a, |cards|) && PlayerWidth(state.b, |cards|)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires DeckSize(state.a.library) + DeckSize(state.b.library) < |factorials|
    requires FactorialTableIsExact(factorials)
    requires MemoIsNormalized(memo)
    modifies memo
    ensures MemoIsNormalized(memo)
    ensures wins.a + wins.b == CompletionMass(state)
    decreases DeckSize(state.a.library) + DeckSize(state.b.library), state.skipDraw
  {
    var found, cached := memo.Get(state, MatchWins(0, 0));
    if found {
      assert cached.a + cached.b == CompletionMass(state) by {
        reveal MemoIsNormalized();
      }
      if progress != null {
        progress.Credit(prefixWeight * (cached.a + cached.b));
      }
      return cached;
    }

    var library := Seat(state, state.active).library;
    var n := DeckSize(library);
    var other := DeckSize(Seat(state, Opponent(state.active)).library);
    assert n + other == DeckSize(state.a.library) + DeckSize(state.b.library);
    FactorialTableAt(factorials, n);
    FactorialTableAt(factorials, other);
    CompletionMassBySeat(state, state.active);
    assert CompletionMass(state) == Factorial(n) * Factorial(other);

    if state.skipDraw || n == 0 {
      var step := TakeMatchTurn(state, cards, 0, lookahead);
      if step.Won? {
        var mass := factorials[n] * factorials[other];
        wins := WinnerWeight(step.winner, mass);
        if progress != null {
          progress.Credit(prefixWeight * mass);
        }
      } else {
        assert state.skipDraw;
        assert DeckSize(step.state.a.library) + DeckSize(step.state.b.library) == n + other;
        CompletionMassBySeat(step.state, state.active);
        assert CompletionMass(step.state) == CompletionMass(state);
        wins := CountSuffixes(step.state, cards, factorials, lookahead, memo, progress, prefixWeight);
      }
      Remember(memo, state, wins);
      return;
    }

    FactorialTableAt(factorials, n - 1);
    var suffixMass := factorials[n - 1] * factorials[other];
    wins := MatchWins(0, 0);
    for i: nat := 0 to |cards|
      invariant MemoIsNormalized(memo)
      invariant wins.a + wins.b == SumPrefix(library.counts, i) * suffixMass
    {
      var copies := library.counts[i];
      ghost var prior := wins.a + wins.b;
      var branch := MatchWins(0, 0);
      if copies > 0 {
        var drawWeight := if progress == null then 0 else prefixWeight * copies;
        var step := TakeMatchTurn(state, cards, i, lookahead);
        if step.Won? {
          branch := WinnerWeight(step.winner, suffixMass);
          if progress != null {
            progress.Credit(drawWeight * suffixMass);
          }
        } else {
          assert DeckSize(step.state.a.library) + DeckSize(step.state.b.library) == n + other - 1;
          CompletionMassBySeat(step.state, state.active);
          assert DeckSize(Seat(step.state, state.active).library) == n - 1;
          assert DeckSize(Seat(step.state, Opponent(state.active)).library) == other;
          assert CompletionMass(step.state) == suffixMass;
          branch := CountSuffixes(step.state, cards, factorials, lookahead, memo, progress, drawWeight);
        }
        assert branch.a + branch.b == suffixMass;
      }
      wins := AddWins(wins, branch, copies);
      calc {
        wins.a + wins.b;
      == prior + copies * (branch.a + branch.b);
      == prior + copies * suffixMass;
      == (SumPrefix(library.counts, i) + copies) * suffixMass;
      == SumPrefix(library.counts, i + 1) * suffixMass;
      }
    }
    SumCountsDecompose(library.counts, |cards|);
    calc {
      wins.a + wins.b;
    == n * suffixMass;
    == { DrawFrontier.AssociateWeights(n, Factorial(n - 1), Factorial(other)); }
      (n * Factorial(n - 1)) * Factorial(other);
    == Factorial(n) * Factorial(other);
    == CompletionMass(state);
    }
    Remember(memo, state, wins);
  }
}
