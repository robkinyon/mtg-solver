include "MatchGame.dfy"
include "Deal.dfy"
include "ExactFractions.dfy"

module MatchAnalysis {
  import opened MatchPlay
  import opened Decks
  import opened Combinatorics
  import opened Deal
  import opened ExactFractions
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

  // The value of B's ordered openings against one opening of A.
  ghost function Against(b: Deck, draw: nat, join: (Opening, Opening) -> MatchKey, m: MatchKey -> nat): Opening -> nat
  {
    x => DealValue(Undealt(b), draw, MatchSolver.Partner(join, m, x))
  }

  // Every pair of ordered openings, with the reference recurrence for each.
  ghost function ReferenceWin(a: Deck,b: Deck,requestedOpening: nat,life: nat,first: Side,
      cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy,lookahead: nat,winner: Side): nat
  {
    var r := MatchRules(a, b, requestedOpening, cards, strategy, lookahead);
    DealValue(Undealt(a), OpeningDraw(a, requestedOpening),
      Against(b, OpeningDraw(b, requestedOpening), Join(r, first, life), MatchSolver.Measure(r, Only(winner))))
  }

  // The orders of both opening hands' draws, which reported counts leave out.
  function OpeningOrders(a: Deck, b: Deck, requestedOpening: nat): PositiveNat
  {
    Factorial(OpeningDraw(a, requestedOpening)) * Factorial(OpeningDraw(b, requestedOpening))
  }

  // Every order of both decks.
  function DeckOrders(a: Deck, b: Deck): nat
  {
    Factorial(DeckSize(a)) * Factorial(DeckSize(b))
  }

  // Both seatings count every deal, with the reference value for each winner.
  ghost predicate Counted(a: Deck, b: Deck, requestedOpening: nat, life: nat,
      cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy, lookahead: nat, first: Side, wins: MatchWins)
  {
    var orders := OpeningOrders(a, b, requestedOpening);
    forall winner: Side :: WinnerCount(wins,winner) * orders ==
      ReferenceWin(a,b,requestedOpening,life,first,cards,strategy,lookahead,winner)
  }

  // Evaluate both starting-player assignments over the same weighted openings.
  method AnalyzeDeckMatch(a: Deck, b: Deck, requestedOpening: nat, life: nat,
      cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy, lookahead: nat := DefaultHorizon) returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    ensures (result.aStarts.a + result.aStarts.b) * OpeningOrders(a, b, requestedOpening) == DeckOrders(a, b)
    ensures (result.bStarts.a + result.bStarts.b) * OpeningOrders(a, b, requestedOpening) == DeckOrders(a, b)
    ensures Counted(a,b,requestedOpening,life,cards,strategy,lookahead,A,result.aStarts)
    ensures Counted(a,b,requestedOpening,life,cards,strategy,lookahead,B,result.bStarts)
  {
    result := AnalyzeDeckMatchWithProgress(a, b, requestedOpening, life, cards, strategy, lookahead, null);
  }

  // Count each winner with the depth-first reference recurrence, which shares
  // only the dealt openings with the solver.
  method AnalyzeDeckMatchReference(a: Deck,b: Deck,requestedOpening: nat,life: nat,
      cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy,lookahead: nat) returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    ensures Counted(a,b,requestedOpening,life,cards,strategy,lookahead,A,result.aStarts)
    ensures Counted(a,b,requestedOpening,life,cards,strategy,lookahead,B,result.bStarts)
  {
    var drawA, drawB := OpeningDraw(a, requestedOpening), OpeningDraw(b, requestedOpening);
    var aOpeners := Deal.Hands(a, drawA);
    var bOpeners := Deal.Hands(b, drawB);
    var r := Rules(cards, strategy, lookahead, ZeroCounts(|cards|),
      Factorials(DeckSize(a) - drawA + DeckSize(b) - drawB));
    ValidOpenings(r, a, b, requestedOpening, aOpeners, bOpeners, A, life);
    ValidOpenings(r, a, b, requestedOpening, aOpeners, bOpeners, B, life);
    var aa := MatchSolver.UnmergedProduct(r, aOpeners, bOpeners, Join(r, A, life), Only(A));
    var ab := MatchSolver.UnmergedProduct(r, aOpeners, bOpeners, Join(r, A, life), Only(B));
    var ba := MatchSolver.UnmergedProduct(r, aOpeners, bOpeners, Join(r, B, life), Only(A));
    var bb := MatchSolver.UnmergedProduct(r, aOpeners, bOpeners, Join(r, B, life), Only(B));
    PairsAreDeals(a, b, drawA, drawB, aOpeners, bOpeners, Join(r, A, life), MatchSolver.Measure(r, Only(A)));
    PairsAreDeals(a, b, drawA, drawB, aOpeners, bOpeners, Join(r, A, life), MatchSolver.Measure(r, Only(B)));
    PairsAreDeals(a, b, drawA, drawB, aOpeners, bOpeners, Join(r, B, life), MatchSolver.Measure(r, Only(A)));
    PairsAreDeals(a, b, drawA, drawB, aOpeners, bOpeners, Join(r, B, life), MatchSolver.Measure(r, Only(B)));
    var counts := ExactQuotients([aa, ab, ba, bb], OpeningOrders(a, b, requestedOpening));
    result := Matchup(MatchWins(counts[0], counts[1]), MatchWins(counts[2], counts[3]));
  }

  // Count both seatings by merging weighted prefixes at every turn, reporting
  // progress in ordered deals.
  method AnalyzeDeckMatchWithProgress(a: Deck, b: Deck, requestedOpening: nat,
      life: nat, cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy, lookahead: nat, progress: AnalysisProgress?)
      returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    ensures (result.aStarts.a + result.aStarts.b) * OpeningOrders(a, b, requestedOpening) == DeckOrders(a, b)
    ensures (result.bStarts.a + result.bStarts.b) * OpeningOrders(a, b, requestedOpening) == DeckOrders(a, b)
    ensures Counted(a,b,requestedOpening,life,cards,strategy,lookahead,A,result.aStarts)
    ensures Counted(a,b,requestedOpening,life,cards,strategy,lookahead,B,result.bStarts)
  {
    var drawA, drawB := OpeningDraw(a, requestedOpening), OpeningDraw(b, requestedOpening);
    var aOpeners := Deal.Hands(a, drawA);
    var bOpeners := Deal.Hands(b, drawB);
    var r := Rules(cards, strategy, lookahead, ZeroCounts(|cards|),
      Factorials(DeckSize(a) - drawA + DeckSize(b) - drawB));
    if progress != null {
      progress.Start(2 * DeckOrders(a, b));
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
      Completions(r, key) == LibraryOrders(x.1) * LibraryOrders(y.1)
  {}

  // The weighted pairs of openings are the two deals taken one after the other.
  lemma PairsAreDeals(a: Deck, b: Deck, drawA: nat, drawB: nat,
      aOpeners: seq<(nat, Opening)>, bOpeners: seq<(nat, Opening)>,
      join: (Opening, Opening) -> MatchKey, m: MatchKey -> nat)
    requires forall f: Opening -> nat :: Sum(aOpeners, f) == DealValue(Undealt(a), drawA, f)
    requires forall f: Opening -> nat :: Sum(bOpeners, f) == DealValue(Undealt(b), drawB, f)
    ensures Sum(aOpeners, MatchSolver.Pairs(bOpeners, join, m)) ==
      DealValue(Undealt(a), drawA, Against(b, drawB, join, m))
  {
    forall x <- aOpeners
      ensures MatchSolver.Pairs(bOpeners, join, m)(x.1) == Against(b, drawB, join, m)(x.1)
    {
      assert Sum(bOpeners, MatchSolver.Partner(join, m, x.1)) ==
        DealValue(Undealt(b), drawB, MatchSolver.Partner(join, m, x.1));
    }
    SumSame(aOpeners, MatchSolver.Pairs(bOpeners, join, m), Against(b, drawB, join, m));
  }

  // Seed one seating with every pair of openings and solve it.
  method CountSeating(r: Rules, a: Deck, b: Deck, requestedOpening: nat,
      aOpeners: seq<(nat, Opening)>, bOpeners: seq<(nat, Opening)>, first: Side, life: nat,
      progress: AnalysisProgress?) returns (wins: MatchWins)
    requires |a.counts| == |r.cards| == |b.counts|
    requires r == MatchRules(a, b, requestedOpening, r.cards, r.strategy, r.lookahead)
    requires forall f: Opening -> nat :: Sum(aOpeners, f) == DealValue(Undealt(a), OpeningDraw(a, requestedOpening), f)
    requires forall f: Opening -> nat :: Sum(bOpeners, f) == DealValue(Undealt(b), OpeningDraw(b, requestedOpening), f)
    requires Sum(aOpeners, LibraryOrders) == Factorial(DeckSize(a))
    requires Sum(bOpeners, LibraryOrders) == Factorial(DeckSize(b))
    requires forall p <- aOpeners :: Fits(a, OpeningDraw(a, requestedOpening), p.1)
    requires forall p <- bOpeners :: Fits(b, OpeningDraw(b, requestedOpening), p.1)
    ensures (wins.a + wins.b) * OpeningOrders(a, b, requestedOpening) == DeckOrders(a, b)
    ensures Counted(a,b,requestedOpening,life,r.cards,r.strategy,r.lookahead,first,wins)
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
    PairMass(r, a, b, requestedOpening, aOpeners, bOpeners, first, life);
    assert Decks.SumCounts(tally, 0) == tally[0] + tally[1] by {
      assert Decks.SumCounts(tally, 2) == 0;
    }
    var counts := ExactQuotients(tally, OpeningOrders(a, b, requestedOpening));
    assert Decks.SumCounts(counts, 0) == counts[0] + counts[1] by {
      assert Decks.SumCounts(counts, 2) == 0;
    }
    wins := MatchWins(counts[0], counts[1]);
    forall winner: Side
      ensures WinnerCount(wins,winner) * OpeningOrders(a, b, requestedOpening) ==
        ReferenceWin(a,b,requestedOpening,life,first,r.cards,r.strategy,r.lookahead,winner)
    {
      TallyOnly(tally, if winner == A then 0 else 1, Only(winner));
      PairsAreDeals(a, b, OpeningDraw(a, requestedOpening), OpeningDraw(b, requestedOpening),
        aOpeners, bOpeners, join, MatchSolver.Measure(r, Only(winner)));
    }
  }

  // All pairs together hold every order of both decks.
  lemma PairMass(r: Rules, a: Deck, b: Deck, requestedOpening: nat,
      aOpeners: seq<(nat, Opening)>, bOpeners: seq<(nat, Opening)>, first: Side, life: nat)
    requires |a.counts| == |r.cards| == |b.counts|
    requires r == MatchRules(a, b, requestedOpening, r.cards, r.strategy, r.lookahead)
    requires Sum(aOpeners, LibraryOrders) == Factorial(DeckSize(a))
    requires Sum(bOpeners, LibraryOrders) == Factorial(DeckSize(b))
    requires forall p <- aOpeners :: Fits(a, OpeningDraw(a, requestedOpening), p.1)
    requires forall p <- bOpeners :: Fits(b, OpeningDraw(b, requestedOpening), p.1)
    ensures Sum(aOpeners, MatchSolver.Pairs(bOpeners, Join(r, first, life), MatchSolver.Mass(r))) ==
      DeckOrders(a, b)
  {
    var join := Join(r, first, life);
    var eachA := Factorial(DeckSize(a) - OpeningDraw(a, requestedOpening));
    var eachB := Factorial(DeckSize(b) - OpeningDraw(b, requestedOpening));
    var aMass := Sum(aOpeners, _ => 1);
    var bMass := Sum(bOpeners, _ => 1);
    SumConstant(aOpeners, LibraryOrders, eachA);
    SumConstant(bOpeners, LibraryOrders, eachB);
    ValidOpenings(r, a, b, requestedOpening, aOpeners, bOpeners, first, life);
    forall x <- aOpeners
      ensures MatchSolver.Pairs(bOpeners, join, MatchSolver.Mass(r))(x.1) == bMass * (eachA * eachB)
    {
      SumConstant(bOpeners, MatchSolver.Partner(join, MatchSolver.Mass(r), x.1), eachA * eachB);
    }
    SumConstant(aOpeners, MatchSolver.Pairs(bOpeners, join, MatchSolver.Mass(r)), bMass * (eachA * eachB));
    Interchange(aMass, bMass, eachA, eachB);
  }

  lemma Interchange(x: nat, y: nat, u: nat, v: nat)
    ensures x * (y * (u * v)) == (x * u) * (y * v)
  {}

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
