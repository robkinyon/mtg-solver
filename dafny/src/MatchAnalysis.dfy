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
      cards: seq<TurnEngine.EngineCard>, seats: Seats): Rules
  {
    var remaining := DeckSize(a) - OpeningDraw(a, requestedOpening) + DeckSize(b) - OpeningDraw(b, requestedOpening);
    Rules(cards, seats.(aList := TurnEngine.Decklist(cards, a.counts), bList := TurnEngine.Decklist(cards, b.counts)), ZeroCounts(|cards|), Factorials(remaining))
  }

  // The value of B's ordered openings against one opening of A.
  ghost function Against(b: Deck, draw: nat, join: (Opening, Opening) -> MatchKey, m: MatchKey -> nat): Opening -> nat
  {
    x => DealValue(Undealt(b), draw, MatchSolver.Partner(join, m, x))
  }

  // Every pair of ordered openings, with the reference recurrence for each.
  ghost function ReferenceWin(a: Deck,b: Deck,requestedOpening: nat,life: nat,first: Side,
      cards: seq<TurnEngine.EngineCard>, seats: Seats,winner: Side): nat
  {
    var r := MatchRules(a, b, requestedOpening, cards, seats);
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
      cards: seq<TurnEngine.EngineCard>, seats: Seats, first: Side, wins: MatchWins)
  {
    var orders := OpeningOrders(a, b, requestedOpening);
    forall winner: Side :: WinnerCount(wins,winner) * orders ==
      ReferenceWin(a,b,requestedOpening,life,first,cards,seats,winner)
  }

  // Evaluate both starting-player assignments over the same weighted openings.
  method AnalyzeDeckMatch(a: Deck, b: Deck, requestedOpening: nat, life: nat,
      cards: seq<TurnEngine.EngineCard>, seats: Seats) returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    ensures (result.aStarts.a + result.aStarts.b) * OpeningOrders(a, b, requestedOpening) == DeckOrders(a, b)
    ensures (result.bStarts.a + result.bStarts.b) * OpeningOrders(a, b, requestedOpening) == DeckOrders(a, b)
    ensures Counted(a,b,requestedOpening,life,cards,seats,A,result.aStarts)
    ensures Counted(a,b,requestedOpening,life,cards,seats,B,result.bStarts)
  {
    // With nothing unknown, the bounds are the counts; what they bound is
    // costly to reason with and does not matter here.
    hide *;
    reveal Bounded, Counted, WinnerCount;
    var aUnknown, bUnknown;
    result, aUnknown, bUnknown :=
      AnalyzeDeckMatchWithProgress(a, b, requestedOpening, life, cards, seats, 0, null);
    var orders := OpeningOrders(a, b, requestedOpening);
    forall winner: Side
      ensures WinnerCount(result.aStarts,winner) * orders ==
          ReferenceWin(a,b,requestedOpening,life,A,cards,seats,winner)
      ensures WinnerCount(result.bStarts,winner) * orders ==
          ReferenceWin(a,b,requestedOpening,life,B,cards,seats,winner)
    {}
  }

  // Both winners' counts and the unknown remainder partition every deal, and
  // the reference value for each winner lies between its count and that plus
  // the remainder.
  ghost predicate Bounded(a: Deck, b: Deck, requestedOpening: nat, life: nat,
      cards: seq<TurnEngine.EngineCard>, seats: Seats, first: Side,
      wins: MatchWins, unknown: nat)
  {
    var orders := OpeningOrders(a, b, requestedOpening);
    (wins.a + wins.b + unknown) * orders == DeckOrders(a, b) &&
    forall winner: Side :: WinnerCount(wins,winner) * orders <=
      ReferenceWin(a,b,requestedOpening,life,first,cards,seats,winner) <=
      (WinnerCount(wins,winner) + unknown) * orders
  }

  // Count each winner with the depth-first reference recurrence, which shares
  // only the dealt openings with the solver.
  method AnalyzeDeckMatchReference(a: Deck,b: Deck,requestedOpening: nat,life: nat,
      cards: seq<TurnEngine.EngineCard>, seats: Seats) returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    ensures Counted(a,b,requestedOpening,life,cards,seats,A,result.aStarts)
    ensures Counted(a,b,requestedOpening,life,cards,seats,B,result.bStarts)
  {
    var drawA, drawB := OpeningDraw(a, requestedOpening), OpeningDraw(b, requestedOpening);
    var aOpeners := Deal.Hands(a, drawA);
    var bOpeners := Deal.Hands(b, drawB);
    var r := Rules(cards, seats.(aList := TurnEngine.Decklist(cards, a.counts), bList := TurnEngine.Decklist(cards, b.counts)), ZeroCounts(|cards|),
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
    var orders := OpeningOrders(a, b, requestedOpening);
    var counts := ExactQuotients([aa, ab, ba, bb], orders);
    result := Matchup(MatchWins(counts[0], counts[1]), MatchWins(counts[2], counts[3]));
    CountedSeating(a, b, requestedOpening, life, r, seats, A, result.aStarts, aa, ab);
    CountedSeating(a, b, requestedOpening, life, r, seats, B, result.bStarts, ba, bb);
  }

  // One seating's quotients are the reference counts, proved away from the
  // method's context, which makes this costly.
  lemma CountedSeating(a: Deck, b: Deck, requestedOpening: nat, life: nat, r: Rules, seats: Seats,
      first: Side, wins: MatchWins, aWins: nat, bWins: nat)
    requires r == MatchRules(a, b, requestedOpening, r.cards, seats)
    requires wins.a * OpeningOrders(a, b, requestedOpening) == aWins
    requires wins.b * OpeningOrders(a, b, requestedOpening) == bWins
    requires aWins == DealValue(Undealt(a), OpeningDraw(a, requestedOpening),
      Against(b, OpeningDraw(b, requestedOpening), Join(r, first, life), MatchSolver.Measure(r, Only(A))))
    requires bWins == DealValue(Undealt(a), OpeningDraw(a, requestedOpening),
      Against(b, OpeningDraw(b, requestedOpening), Join(r, first, life), MatchSolver.Measure(r, Only(B))))
    ensures Counted(a,b,requestedOpening,life,r.cards,seats,first,wins)
  {}

  // The decklists MatchRules adds to the seats do not change what it makes of them.
  lemma Relisted(a: Deck, b: Deck, requestedOpening: nat, life: nat, cards: seq<TurnEngine.EngineCard>,
      seats: Seats, listed: Seats, first: Side, wins: MatchWins, unknown: nat)
    requires listed == MatchRules(a, b, requestedOpening, cards, seats).seats
    requires Bounded(a,b,requestedOpening,life,cards,listed,first,wins,unknown)
    ensures Bounded(a,b,requestedOpening,life,cards,seats,first,wins,unknown)
  {
    assert MatchRules(a, b, requestedOpening, cards, listed) == MatchRules(a, b, requestedOpening, cards, seats);
  }

  // Count both seatings by merging weighted prefixes at every turn, reporting
  // progress in ordered deals. A nonzero budget limits the states a layer
  // stores, and each seating's deals set aside are returned as unknown.
  method AnalyzeDeckMatchWithProgress(a: Deck, b: Deck, requestedOpening: nat,
      life: nat, cards: seq<TurnEngine.EngineCard>, seats: Seats,
      budget: nat, progress: AnalysisProgress?)
      returns (result: Matchup, aUnknown: nat, bUnknown: nat)
    requires |a.counts| == |cards| == |b.counts|
    ensures Bounded(a,b,requestedOpening,life,cards,seats,A,result.aStarts,aUnknown)
    ensures Bounded(a,b,requestedOpening,life,cards,seats,B,result.bStarts,bUnknown)
    ensures budget == 0 ==> aUnknown == 0 && bUnknown == 0
  {
    var drawA, drawB := OpeningDraw(a, requestedOpening), OpeningDraw(b, requestedOpening);
    var aOpeners := Deal.Hands(a, drawA);
    var bOpeners := Deal.Hands(b, drawB);
    var r := Rules(cards, seats.(aList := TurnEngine.Decklist(cards, a.counts), bList := TurnEngine.Decklist(cards, b.counts)), ZeroCounts(|cards|),
      Factorials(DeckSize(a) - drawA + DeckSize(b) - drawB));
    if progress != null {
      progress.Start(2 * DeckOrders(a, b));
    }
    var aStarts, aRest := CountSeating(r, a, b, requestedOpening, aOpeners, bOpeners, A, life, budget, progress);
    var bStarts, bRest := CountSeating(r, a, b, requestedOpening, aOpeners, bOpeners, B, life, budget, progress);
    result, aUnknown, bUnknown := Matchup(aStarts, bStarts), aRest, bRest;
    Relisted(a, b, requestedOpening, life, cards, seats, r.seats, A, aStarts, aRest);
    Relisted(a, b, requestedOpening, life, cards, seats, r.seats, B, bStarts, bRest);
  }

  lemma ValidOpenings(r: Rules, a: Deck, b: Deck, requestedOpening: nat,
      aOpeners: seq<(nat, Opening)>, bOpeners: seq<(nat, Opening)>, first: Side, life: nat)
    requires |a.counts| == |r.cards| == |b.counts|
    requires r == MatchRules(a, b, requestedOpening, r.cards, r.seats)
    requires forall p <- aOpeners :: Fits(a, OpeningDraw(a, requestedOpening), p.1)
    requires forall p <- bOpeners :: Fits(b, OpeningDraw(b, requestedOpening), p.1)
    ensures forall x <- aOpeners, y <- bOpeners :: var key := Join(r, first, life)(x.1, y.1);
      Valid(r, key) &&
      Rank(r, key) < |r.factorials| * 2 &&
      Completions(r, key) == Factorial(DeckSize(a) - OpeningDraw(a, requestedOpening)) *
        Factorial(DeckSize(b) - OpeningDraw(b, requestedOpening))
  {
    // What the cards say does not matter, and is costly to reason with.
    hide *;
    reveal MatchRules, Join, OpeningKey, Fits, Valid, Setup, Rank, Completions, MatchPlay.PlayerWidth, DeckSize,
      ZeroCounts, OpeningDraw;
  }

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

  // Seed one seating with the pairs of openings the budget allows and solve it.
  // This is all in terms of the pairs; CountSeating relates them to the deals.
  method SolvePairs(r: Rules, aOpeners: seq<(nat, Opening)>, bOpeners: seq<(nat, Opening)>,
      join: (Opening, Opening) -> MatchKey, each: nat, ghost bound: nat,
      budget: nat, progress: AnalysisProgress?, seating: Seating) returns (tally: seq<nat>, missing: nat)
    requires forall x <- aOpeners, y <- bOpeners :: var key := join(x.1, y.1);
      Valid(r, key) && Rank(r, key) < bound && Completions(r, key) == each
    ensures |tally| == 2
    ensures tally[0] + tally[1] + missing == Sum(aOpeners, MatchSolver.Pairs(bOpeners, join, MatchSolver.Mass(r)))
    ensures forall f: nat -> nat | MatchSolver.Indicator(f) ::
      Tally(tally, f) <= Sum(aOpeners, MatchSolver.Pairs(bOpeners, join, MatchSolver.Measure(r, f))) <=
        Tally(tally, f) + missing
    ensures budget == 0 ==> missing == 0
  {
    var table := new NativeMap.WeightMap<MatchKey>();
    var seeded;
    ghost var lost;
    seeded, lost := MatchSolver.SeedProduct(r, table, aOpeners, bOpeners, join, each, budget, bound);
    if progress != null && seeded > 0 {
      progress.Credit(seeded);
    }
    ghost var entries := table.entries;
    var unsolved;
    tally, unsolved := MatchSolver.Solve(r, table, bound, budget, progress, seating);
    missing := seeded + unsolved;
    assert Decks.SumCounts(tally, 0) == tally[0] + tally[1] by {
      assert Decks.SumCounts(tally, 2) == 0;
    }
    forall f: nat -> nat | MatchSolver.Indicator(f)
      ensures Tally(tally, f) <= Sum(aOpeners, MatchSolver.Pairs(bOpeners, join, MatchSolver.Measure(r, f))) <=
        Tally(tally, f) + missing
    {
      MatchSolver.SetAsideAtMost(r, lost, seeded, f);
    }
  }

  // Divide the opening orders out of both winners and the unknown remainder.
  method LeaveOutOrders(tally: seq<nat>, missing: nat, orders: PositiveNat)
      returns (wins: MatchWins, unknown: nat)
    requires |tally| == 2
    ensures (wins.a + wins.b + unknown) * orders == tally[0] + tally[1] + missing
    ensures unknown * orders == missing
    ensures missing == 0 ==> unknown == 0
    ensures forall winner: Side :: WinnerCount(wins, winner) * orders == Tally(tally, Only(winner))
  {
    var counts := ExactQuotients(tally, orders);
    unknown := ExactQuotient(missing, orders);
    wins := MatchWins(counts[0], counts[1]);
    ScaledTotal(wins.a, wins.b, orders, tally[0], tally[1]);
    ScaledTotal(wins.a + wins.b, unknown, orders, tally[0] + tally[1], missing);
    forall winner: Side
      ensures WinnerCount(wins, winner) * orders == Tally(tally, Only(winner))
    {
      TallyOnly(tally, if winner == A then 0 else 1, Only(winner));
    }
  }

  // Count one seating, leaving out the orders of the opening hands.
  method {:isolate_assertions} CountSeating(r: Rules, a: Deck, b: Deck, requestedOpening: nat,
      aOpeners: seq<(nat, Opening)>, bOpeners: seq<(nat, Opening)>, first: Side, life: nat,
      budget: nat, progress: AnalysisProgress?) returns (wins: MatchWins, unknown: nat)
    requires |a.counts| == |r.cards| == |b.counts|
    requires r == MatchRules(a, b, requestedOpening, r.cards, r.seats)
    requires forall f: Opening -> nat :: Sum(aOpeners, f) == DealValue(Undealt(a), OpeningDraw(a, requestedOpening), f)
    requires forall f: Opening -> nat :: Sum(bOpeners, f) == DealValue(Undealt(b), OpeningDraw(b, requestedOpening), f)
    requires Sum(aOpeners, LibraryOrders) == Factorial(DeckSize(a))
    requires Sum(bOpeners, LibraryOrders) == Factorial(DeckSize(b))
    requires forall p <- aOpeners :: Fits(a, OpeningDraw(a, requestedOpening), p.1)
    requires forall p <- bOpeners :: Fits(b, OpeningDraw(b, requestedOpening), p.1)
    ensures Bounded(a,b,requestedOpening,life,r.cards,r.seats,first,wins,unknown)
    ensures budget == 0 ==> unknown == 0
  {
    var join := Join(r, first, life);
    ValidOpenings(r, a, b, requestedOpening, aOpeners, bOpeners, first, life);
    var each := Factorial(DeckSize(a) - OpeningDraw(a, requestedOpening)) *
      Factorial(DeckSize(b) - OpeningDraw(b, requestedOpening));
    var tally, missing := SolvePairs(r, aOpeners, bOpeners, join, each, |r.factorials| * 2,
      budget, progress, if first == A then AOnPlay else BOnPlay);
    PairMass(r, a, b, requestedOpening, aOpeners, bOpeners, first, life);
    var orders := OpeningOrders(a, b, requestedOpening);
    wins, unknown := LeaveOutOrders(tally, missing, orders);
    SeatingBounded(r, a, b, requestedOpening, aOpeners, bOpeners, first, life, wins, unknown, tally, missing);
  }

  // Bounds on the pair sums are bounds on the reference over all deals.
  lemma SeatingBounded(r: Rules, a: Deck, b: Deck, requestedOpening: nat,
      aOpeners: seq<(nat, Opening)>, bOpeners: seq<(nat, Opening)>, first: Side, life: nat,
      wins: MatchWins, unknown: nat, tally: seq<nat>, missing: nat)
    requires |a.counts| == |r.cards| == |b.counts|
    requires r == MatchRules(a, b, requestedOpening, r.cards, r.seats)
    requires forall f: Opening -> nat :: Sum(aOpeners, f) == DealValue(Undealt(a), OpeningDraw(a, requestedOpening), f)
    requires forall f: Opening -> nat :: Sum(bOpeners, f) == DealValue(Undealt(b), OpeningDraw(b, requestedOpening), f)
    requires forall x <- aOpeners, y <- bOpeners :: Valid(r, Join(r, first, life)(x.1, y.1))
    requires |tally| == 2 && tally[0] + tally[1] + missing == DeckOrders(a, b)
    requires forall f: nat -> nat | MatchSolver.Indicator(f) ::
      Tally(tally, f) <= Sum(aOpeners, MatchSolver.Pairs(bOpeners, Join(r, first, life), MatchSolver.Measure(r, f))) <=
        Tally(tally, f) + missing
    requires (wins.a + wins.b + unknown) * OpeningOrders(a, b, requestedOpening) == tally[0] + tally[1] + missing
    requires unknown * OpeningOrders(a, b, requestedOpening) == missing
    requires forall winner: Side ::
      WinnerCount(wins, winner) * OpeningOrders(a, b, requestedOpening) == Tally(tally, Only(winner))
    ensures Bounded(a,b,requestedOpening,life,r.cards,r.seats,first,wins,unknown)
  {
    var orders := OpeningOrders(a, b, requestedOpening);
    var join := Join(r, first, life);
    forall winner: Side
      ensures WinnerCount(wins,winner) * orders <=
        ReferenceWin(a,b,requestedOpening,life,first,r.cards,r.seats,winner) <=
        (WinnerCount(wins,winner) + unknown) * orders
    {
      var f := Only(winner);
      assert MatchSolver.Indicator(f);
      var m := MatchSolver.Measure(r, f);
      PairsAreDeals(a, b, OpeningDraw(a, requestedOpening), OpeningDraw(b, requestedOpening),
        aOpeners, bOpeners, join, m);
      var value := Sum(aOpeners, MatchSolver.Pairs(bOpeners, join, m));
      assert value == ReferenceWin(a,b,requestedOpening,life,first,r.cards,r.seats,winner);
      ScaledBounds(WinnerCount(wins,winner), unknown, orders, value, Tally(tally, f), missing);
    }
  }

  // All pairs together hold every order of both decks.
  lemma PairMass(r: Rules, a: Deck, b: Deck, requestedOpening: nat,
      aOpeners: seq<(nat, Opening)>, bOpeners: seq<(nat, Opening)>, first: Side, life: nat)
    requires |a.counts| == |r.cards| == |b.counts|
    requires r == MatchRules(a, b, requestedOpening, r.cards, r.seats)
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
  function AnalyzeMatch(start: MatchState,cards: seq<TurnEngine.EngineCard>, seats: Seats): MatchWins
    requires PlayerWidth(start.a,|cards|) && PlayerWidth(start.b,|cards|) && CanonicalActive(start)
  {
    var r := Rules(cards, seats, ZeroCounts(|cards|), Factorials(DeckSize(start.a.library) + DeckSize(start.b.library)));
    var key := MatchKeyOf(start);
    assert Valid(r, key);
    MatchWins(MatchSolver.Value(r, key, Only(A)), MatchSolver.Value(r, key, Only(B)))
  }
}
