include "MatchGame.dfy"
include "Openings.dfy"

module MatchAnalysis {
  import opened MatchPlay
  import opened Decks
  import opened Combinatorics
  import opened Openings
  import opened Weighted
  import opened Lookahead
  import TurnEngine
  import opened MatchGame
  import MatchSolver
  import NativeMap
  import opened Progress

  datatype MatchWins = MatchWins(a: nat, b: nat)

  datatype Matchup = Matchup(aStarts: MatchWins, bStarts: MatchWins)

  ghost function WinnerCount(wins: MatchWins,winner: Side): nat
  { if winner==A then wins.a else wins.b }

  // Value one winner's completions as one and the other's as zero.
  function Only(winner: Side): nat -> nat
  {
    (outcome: nat) => if outcome == (if winner == A then 0 else 1) then 1 else 0
  }

  // The turn-one state for a dealt pair of openings, with `first` on the play.
  function OpeningKey(untapped: seq<nat>, a: Opening, b: Opening, first: Side, life: nat): MatchKey
  {
    var own := if first == A then a else b;
    var other := if first == A then b else a;
    MatchKey(ActivePosition(own.hand, untapped, own.library, life, 0),
      Player(other.hand, untapped, other.library, life, 0, untapped, []), first, true)
  }

  function Join(r: Rules, first: Side, life: nat): (Opening, Opening) -> MatchKey
  {
    (a: Opening, b: Opening) => OpeningKey(r.untapped, a, b, first, life)
  }

  ghost function MatchRules(a: Deck, b: Deck, requestedOpening: nat,
      cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy, lookahead: nat): Rules
  {
    var remaining := DeckSize(a) - OpeningDraw(a, requestedOpening) + DeckSize(b) - OpeningDraw(b, requestedOpening);
    Rules(cards, strategy, lookahead, ZeroCounts(|cards|), Factorials(remaining))
  }

  // Every pair of openings, weighted, with the reference recurrence for each.
  ghost function ReferenceWin(a: Deck,b: Deck,requestedOpening: nat,life: nat,first: Side,
      cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy,lookahead: nat,winner: Side): nat
  {
    var r := MatchRules(a, b, requestedOpening, cards, strategy, lookahead);
    Sum(Openings.Reference(a, requestedOpening), MatchSolver.Pairs(Openings.Reference(b, requestedOpening),
      Join(r, first, life), MatchSolver.Measure(r, Only(winner))))
  }

  // Total physical deals for both opening hands and both ordered libraries.
  ghost function DeckMatchMass(a: Deck, b: Deck, requestedOpening: nat): nat
  {
    var drawA := OpeningDraw(a, requestedOpening);
    var drawB := OpeningDraw(b, requestedOpening);
    Binomial(DeckSize(a), drawA) * Binomial(DeckSize(b), drawB) *
      (Factorial(DeckSize(a) - drawA) * Factorial(DeckSize(b) - drawB))
  }

  // Evaluate both starting-player assignments over the same weighted opening compositions.
  method AnalyzeDeckMatch(a: Deck, b: Deck, requestedOpening: nat, life: nat,
      cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy, lookahead: nat := DefaultHorizon) returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    ensures result.aStarts.a + result.aStarts.b == DeckMatchMass(a, b, requestedOpening)
    ensures result.bStarts.a + result.bStarts.b == DeckMatchMass(a, b, requestedOpening)
    ensures forall winner: Side :: (WinnerCount(result.aStarts,winner)==ReferenceWin(a,b,requestedOpening,life,A,cards,strategy,lookahead,winner) &&
      WinnerCount(result.bStarts,winner)==ReferenceWin(a,b,requestedOpening,life,B,cards,strategy,lookahead,winner))
  {
    result := AnalyzeDeckMatchWithProgress(a, b, requestedOpening, life, cards, strategy, lookahead, null);
  }

  // Evaluate unmerged depth-first winner counts using the reference recurrence.
  method AnalyzeDeckMatchReference(a: Deck,b: Deck,requestedOpening: nat,life: nat,
      cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy,lookahead: nat) returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    ensures forall winner: Side :: (WinnerCount(result.aStarts,winner)==ReferenceWin(a,b,requestedOpening,life,A,cards,strategy,lookahead,winner) &&
      WinnerCount(result.bStarts,winner)==ReferenceWin(a,b,requestedOpening,life,B,cards,strategy,lookahead,winner))
  {
    var aOpeners, _ := Openings.Enumerate(a, requestedOpening);
    var bOpeners, _ := Openings.Enumerate(b, requestedOpening);
    var r := Rules(cards, strategy, lookahead, ZeroCounts(|cards|),
      Factorials(DeckSize(a) - OpeningDraw(a, requestedOpening) + DeckSize(b) - OpeningDraw(b, requestedOpening)));
    ValidOpenings(r, a, b, requestedOpening, aOpeners, bOpeners, A, life);
    ValidOpenings(r, a, b, requestedOpening, aOpeners, bOpeners, B, life);
    var aa := MatchSolver.UnmergedProduct(r, aOpeners, bOpeners, Join(r, A, life), Only(A));
    var ab := MatchSolver.UnmergedProduct(r, aOpeners, bOpeners, Join(r, A, life), Only(B));
    var ba := MatchSolver.UnmergedProduct(r, aOpeners, bOpeners, Join(r, B, life), Only(A));
    var bb := MatchSolver.UnmergedProduct(r, aOpeners, bOpeners, Join(r, B, life), Only(B));
    result := Matchup(MatchWins(aa, ab), MatchWins(ba, bb));
  }

  // Count both seatings by merging weighted prefixes at every turn.
  method AnalyzeDeckMatchWithProgress(a: Deck, b: Deck, requestedOpening: nat,
      life: nat, cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy, lookahead: nat, progress: AnalysisProgress?)
      returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    ensures result.aStarts.a + result.aStarts.b == DeckMatchMass(a, b, requestedOpening)
    ensures result.bStarts.a + result.bStarts.b == DeckMatchMass(a, b, requestedOpening)
    ensures forall winner: Side :: (WinnerCount(result.aStarts,winner)==ReferenceWin(a,b,requestedOpening,life,A,cards,strategy,lookahead,winner) &&
      WinnerCount(result.bStarts,winner)==ReferenceWin(a,b,requestedOpening,life,B,cards,strategy,lookahead,winner))
  {
    var aOpeners, aMass := Openings.Enumerate(a, requestedOpening);
    var bOpeners, bMass := Openings.Enumerate(b, requestedOpening);
    var aRemaining := DeckSize(a) - OpeningDraw(a, requestedOpening);
    var bRemaining := DeckSize(b) - OpeningDraw(b, requestedOpening);
    var r := Rules(cards, strategy, lookahead, ZeroCounts(|cards|), Factorials(aRemaining + bRemaining));
    if progress != null {
      progress.Start(2 * aMass * bMass * (r.factorials[aRemaining] * r.factorials[bRemaining]));
    }
    var aStarts := CountSeating(r, a, b, requestedOpening, aOpeners, bOpeners, A, life, progress);
    var bStarts := CountSeating(r, a, b, requestedOpening, aOpeners, bOpeners, B, life, progress);
    result := Matchup(aStarts, bStarts);
  }

  lemma ValidOpenings(r: Rules, a: Deck, b: Deck, requestedOpening: nat,
      aOpeners: seq<(nat, Opening)>, bOpeners: seq<(nat, Opening)>, first: Side, life: nat)
    requires |a.counts| == |r.cards| == |b.counts|
    requires r == MatchRules(a, b, requestedOpening, r.cards, r.strategy, r.lookahead)
    requires forall p <- aOpeners :: Fits(a, OpeningDraw(a, requestedOpening), p.1)
    requires forall p <- bOpeners :: Fits(b, OpeningDraw(b, requestedOpening), p.1)
    ensures forall x <- aOpeners, y <- bOpeners :: var key := Join(r, first, life)(x.1, y.1);
      Valid(r, key) &&
      Rank(r, key) < |r.factorials| * 2 &&
      Completions(r, key) == Factorial(DeckSize(a) - OpeningDraw(a, requestedOpening)) *
        Factorial(DeckSize(b) - OpeningDraw(b, requestedOpening))
  {}

  // Seed one seating with every pair of openings and solve it.
  method CountSeating(r: Rules, a: Deck, b: Deck, requestedOpening: nat,
      aOpeners: seq<(nat, Opening)>, bOpeners: seq<(nat, Opening)>, first: Side, life: nat,
      progress: AnalysisProgress?) returns (wins: MatchWins)
    requires |a.counts| == |r.cards| == |b.counts|
    requires r == MatchRules(a, b, requestedOpening, r.cards, r.strategy, r.lookahead)
    requires aOpeners == Openings.Reference(a, requestedOpening)
    requires bOpeners == Openings.Reference(b, requestedOpening)
    requires Sum(aOpeners, _ => 1) == Binomial(DeckSize(a), OpeningDraw(a, requestedOpening))
    requires Sum(bOpeners, _ => 1) == Binomial(DeckSize(b), OpeningDraw(b, requestedOpening))
    requires forall p <- aOpeners :: Fits(a, OpeningDraw(a, requestedOpening), p.1)
    requires forall p <- bOpeners :: Fits(b, OpeningDraw(b, requestedOpening), p.1)
    ensures wins.a + wins.b == DeckMatchMass(a, b, requestedOpening)
    ensures forall winner: Side :: (WinnerCount(wins,winner) ==
      ReferenceWin(a,b,requestedOpening,life,first,r.cards,r.strategy,r.lookahead,winner))
  {
    var bound := |r.factorials| * 2;
    var join := Join(r, first, life);
    ValidOpenings(r, a, b, requestedOpening, aOpeners, bOpeners, first, life);
    var table := new NativeMap.WeightMap<MatchKey>();
    MatchSolver.SeedProduct(r, table, aOpeners, bOpeners, join, bound);
    forall m: MatchKey -> nat
      ensures MapSum(table.entries, m) == Sum(aOpeners, MatchSolver.Pairs(bOpeners, join, m))
    {
      Empty(m);
    }
    var tally := MatchSolver.Solve(r, table, bound, progress, if first == A then AOnPlay else BOnPlay);
    wins := MatchWins(tally[0], tally[1]);
    forall winner: Side
      ensures WinnerCount(wins,winner) ==
        ReferenceWin(a,b,requestedOpening,life,first,r.cards,r.strategy,r.lookahead,winner)
    {
      TallyOnly(tally, if winner == A then 0 else 1, Only(winner));
    }
    PairMass(r, a, b, requestedOpening, aOpeners, bOpeners, first, life);
    assert Decks.SumCounts(tally, 0) == tally[0] + tally[1] by {
      assert Decks.SumCounts(tally, 2) == 0;
    }
  }

  // All pairs together hold every physical deal of both decks.
  lemma PairMass(r: Rules, a: Deck, b: Deck, requestedOpening: nat,
      aOpeners: seq<(nat, Opening)>, bOpeners: seq<(nat, Opening)>, first: Side, life: nat)
    requires |a.counts| == |r.cards| == |b.counts|
    requires r == MatchRules(a, b, requestedOpening, r.cards, r.strategy, r.lookahead)
    requires Sum(aOpeners, _ => 1) == Binomial(DeckSize(a), OpeningDraw(a, requestedOpening))
    requires Sum(bOpeners, _ => 1) == Binomial(DeckSize(b), OpeningDraw(b, requestedOpening))
    requires forall p <- aOpeners :: Fits(a, OpeningDraw(a, requestedOpening), p.1)
    requires forall p <- bOpeners :: Fits(b, OpeningDraw(b, requestedOpening), p.1)
    ensures Sum(aOpeners, MatchSolver.Pairs(bOpeners, Join(r, first, life), MatchSolver.Mass(r))) ==
      DeckMatchMass(a, b, requestedOpening)
  {
    var join := Join(r, first, life);
    var each := Factorial(DeckSize(a) - OpeningDraw(a, requestedOpening)) *
      Factorial(DeckSize(b) - OpeningDraw(b, requestedOpening));
    var aMass := Sum(aOpeners, _ => 1);
    var bMass := Sum(bOpeners, _ => 1);
    ValidOpenings(r, a, b, requestedOpening, aOpeners, bOpeners, first, life);
    forall x <- aOpeners
      ensures MatchSolver.Pairs(bOpeners, join, MatchSolver.Mass(r))(x.1) == bMass * each
    {
      SumConstant(bOpeners, MatchSolver.Partner(join, MatchSolver.Mass(r), x.1), each);
    }
    SumConstant(aOpeners, MatchSolver.Pairs(bOpeners, join, MatchSolver.Mass(r)), bMass * each);
    AssociateWeights(aMass, bMass, each);
  }

  // Reference counts for one specified turn-boundary state.
  function AnalyzeMatch(start: MatchState,cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy,lookahead: nat := DefaultHorizon): MatchWins
    requires PlayerWidth(start.a,|cards|) && PlayerWidth(start.b,|cards|) && CanonicalActive(start)
  {
    var r := Rules(cards, strategy, lookahead, ZeroCounts(|cards|), Factorials(DeckSize(start.a.library) + DeckSize(start.b.library)));
    var key := MatchKeyOf(start);
    assert Valid(r, key);
    MatchWins(MatchSolver.Value(r, key, Only(A)), MatchSolver.Value(r, key, Only(B)))
  }
}
