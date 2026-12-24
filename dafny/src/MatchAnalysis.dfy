include "MatchOpenings.dfy"
include "MatchFrontier.dfy"
include "Progress.dfy"

module MatchAnalysis {
  import opened MatchPlay
  import opened MatchOpenings
  import opened Decks
  import opened Combinatorics
  import opened Lookahead
  import TurnEngine
  import opened MatchFrontier
  import opened Progress
  import opened MatchReference
  import WeightedMapProofs

  datatype MatchWins = MatchWins(a: nat, b: nat)

  datatype Matchup = Matchup(aStarts: MatchWins, bStarts: MatchWins)

  ghost function WinnerCount(wins: MatchWins,winner: Side): nat
  { if winner==A then wins.a else wins.b }

  ghost function ReferenceWin(a: Deck,b: Deck,requestedOpening: nat,life: nat,first: Side,
      cards: seq<TurnEngine.CardBehavior>,lookahead: nat,winner: Side): nat
    requires |a.counts|==|b.counts|==|cards|
    requires TurnEngine.IndexedCatalog(cards)
  {
    var ao := ReferencePlayers(a,requestedOpening,life);
    var bo := ReferencePlayers(b,requestedOpening,life);
    OpeningPairs(ao,bo,first,cards,lookahead,winner,|ao|)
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
      cards: seq<TurnEngine.CardBehavior>, lookahead: nat := DefaultHorizon) returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    requires TurnEngine.IndexedCatalog(cards)
    ensures result.aStarts.a + result.aStarts.b == DeckMatchMass(a, b, requestedOpening)
    ensures result.bStarts.a + result.bStarts.b == DeckMatchMass(a, b, requestedOpening)
    ensures forall winner: Side :: (WinnerCount(result.aStarts,winner)==ReferenceWin(a,b,requestedOpening,life,A,cards,lookahead,winner) &&
      WinnerCount(result.bStarts,winner)==ReferenceWin(a,b,requestedOpening,life,B,cards,lookahead,winner))
  {
    result := AnalyzeDeckMatchWithProgress(a, b, requestedOpening, life, cards, lookahead, null);
  }

  // Evaluate unmerged depth-first winner counts using the independent recurrence.
  method AnalyzeDeckMatchReference(a: Deck,b: Deck,requestedOpening: nat,life: nat,
      cards: seq<TurnEngine.CardBehavior>,lookahead: nat) returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    requires TurnEngine.IndexedCatalog(cards)
    ensures forall winner: Side :: (WinnerCount(result.aStarts,winner)==ReferenceWin(a,b,requestedOpening,life,A,cards,lookahead,winner) &&
      WinnerCount(result.bStarts,winner)==ReferenceWin(a,b,requestedOpening,life,B,cards,lookahead,winner))
  {
    var ao := OpeningPlayers(a,requestedOpening,life);
    var bo := OpeningPlayers(b,requestedOpening,life);
    result := Matchup(MatchWins(OpeningPairs(ao,bo,A,cards,lookahead,A,|ao|),OpeningPairs(ao,bo,A,cards,lookahead,B,|ao|)),
      MatchWins(OpeningPairs(ao,bo,B,cards,lookahead,A,|ao|),OpeningPairs(ao,bo,B,cards,lookahead,B,|ao|)));
  }

  // Count both seatings by merging weighted prefixes at every turn.
  method {:isolate_assertions} AnalyzeDeckMatchWithProgress(a: Deck, b: Deck, requestedOpening: nat,
      life: nat, cards: seq<TurnEngine.CardBehavior>, lookahead: nat, progress: AnalysisProgress?)
      returns (result: Matchup)
    requires |a.counts| == |cards| == |b.counts|
    requires TurnEngine.IndexedCatalog(cards)
    ensures result.aStarts.a + result.aStarts.b == DeckMatchMass(a, b, requestedOpening)
    ensures result.bStarts.a + result.bStarts.b == DeckMatchMass(a, b, requestedOpening)
    ensures forall winner: Side :: (WinnerCount(result.aStarts,winner)==ReferenceWin(a,b,requestedOpening,life,A,cards,lookahead,winner) &&
      WinnerCount(result.bStarts,winner)==ReferenceWin(a,b,requestedOpening,life,B,cards,lookahead,winner))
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
    var aStarts := CountForward(aOpeners, bOpeners, A, cards, aRemaining, bRemaining, factorials, lookahead, progress);
    var bStarts := CountForward(aOpeners, bOpeners, B, cards, aRemaining, bRemaining, factorials, lookahead, progress);
    // OpeningPairsNormalized(.., |aOpeners|) speaks of the full slice.
    assert aOpeners[..|aOpeners|] == aOpeners;
    OpeningPairsNormalized(aOpeners, bOpeners, A, cards, lookahead, aRemaining, bRemaining, |aOpeners|);
    OpeningPairsNormalized(aOpeners, bOpeners, B, cards, lookahead, aRemaining, bRemaining, |aOpeners|);
    result := Matchup(aStarts, bStarts);
  }

  opaque ghost function LayerMass(layer: Layer): nat
  {
    Factorial(layer.aRemaining) * Factorial(layer.bRemaining)
  }

  ghost predicate Follows(current: Layer, next: Layer)
    reads current, next
  {
    next.active == Opponent(current.active) && !next.skipDraw && next.width == current.width &&
    next.aRemaining == (if current.active == A && !current.skipDraw && current.aRemaining > 0 then current.aRemaining - 1 else current.aRemaining) &&
    next.bRemaining == (if current.active == B && !current.skipDraw && current.bRemaining > 0 then current.bRemaining - 1 else current.bRemaining)
  }

  // One draw shrinks the active library, so the branch and next layer share a mass.
  lemma DrawMass(activeIsA: bool, skip: bool, a: nat, b: nat, nextA: nat, nextB: nat)
    requires nextA == (if activeIsA && !skip && a > 0 then a - 1 else a)
    requires nextB == (if !activeIsA && !skip && b > 0 then b - 1 else b)
    ensures var n := if activeIsA then a else b;
      Factorial(if skip || n == 0 then n else n - 1) * Factorial(if activeIsA then b else a) == Factorial(nextA) * Factorial(nextB)
  {}

  // Advance a single draw branch; terminal counts here are prefix weights.
  method {:isolate_assertions} ExpandBranch(key: MatchState, weight: nat, draw: nat,
      current: Layer, next: Layer, cards: seq<TurnEngine.CardBehavior>, lookahead: nat)
      returns (wins: MatchWins)
    requires current.ValidKey(key) && Follows(current, next) && next.Valid()
    requires current.table != next.table
    requires current.width == |cards| && TurnEngine.IndexedCatalog(cards)
    requires key.skipDraw || DeckSize(Seat(key, key.active).library) == 0 ||
      (draw < |cards| && Seat(key, key.active).library.counts[draw] > 0)
    modifies next.table
    ensures next.Valid()
    ensures forall winner: Side :: (WinnerCount(wins,winner)*LayerMass(next)+next.OutcomeValue(cards,lookahead,winner)==
      old(next.OutcomeValue(cards,lookahead,winner))+weight*MatchBranchCount(key,cards,lookahead,winner,draw))
    ensures !key.skipDraw && DeckSize(Seat(key, key.active).library) == 0 ==> next.table.entries == old(next.table.entries)
  {
    var step := TakeMatchTurn(key, cards, draw, lookahead);
    reveal LayerMass();
    DrawMass(key.active==A, key.skipDraw, current.aRemaining, current.bRemaining, next.aRemaining, next.bRemaining);
    assert BranchMass(key)==LayerMass(next);
    assert next.untapped==ZeroCounts(next.width) by { reveal next.Valid(); }
    if step.Won? {
      wins := WinnerWeight(step.winner, weight);
    } else {
      assert next.ValidKey(step.state);
      next.Add(step.state, weight);
      wins := MatchWins(0, 0);
    }
    forall winner: Side
      ensures WinnerCount(wins,winner)*LayerMass(next)+next.OutcomeValue(cards,lookahead,winner)==
        old(next.OutcomeValue(cards,lookahead,winner))+weight*MatchBranchCount(key,cards,lookahead,winner,draw)
    {
      reveal MatchBranchCount();
      if step.Continues? {
        var measure := MatchMeasure(next.active,next.skipDraw,next.width,cards,lookahead,winner);
        RestoreCanonical(step.state);
        assert measure(MatchKeyOf(step.state))==MatchSuffixCount(step.state,cards,lookahead,winner);
        if weight>0 { WeightedMapProofs.Add(old(next.table.entries),MatchKeyOf(step.state),weight,measure); }
      }
    }
  }

  // Distribute a state's weight over the possible draws.
  method {:isolate_assertions} ExpandState(compact: MatchKey, weight: nat,
      current: Layer, next: Layer, cards: seq<TurnEngine.CardBehavior>, lookahead: nat)
      returns (wins: MatchWins)
    requires current.Valid() && current.ValidCompactKey(compact) && Follows(current, next) && next.Valid()
    requires current.table != next.table
    requires current.width == |cards| && TurnEngine.IndexedCatalog(cards)
    modifies next.table
    ensures next.Valid()
    ensures forall winner: Side :: (WinnerCount(wins,winner)*LayerMass(next)+next.OutcomeValue(cards,lookahead,winner)==
      old(next.OutcomeValue(cards,lookahead,winner))+weight*MatchMeasure(current.active,current.skipDraw,current.width,cards,lookahead,winner)(compact))
    ensures !current.skipDraw && (if current.active == A then current.aRemaining else current.bRemaining) == 0 ==> next.table.entries == old(next.table.entries)
  {
    reveal current.ValidCompactKey();
    var key := RestoreMatchKey(compact, current.active, current.skipDraw, current.untapped);
    assert current.untapped==ZeroCounts(current.width) by { reveal current.Valid(); }
    forall winner: Side
      ensures MatchMeasure(current.active,current.skipDraw,current.width,cards,lookahead,winner)(compact)==MatchSuffixCount(key,cards,lookahead,winner)
    { reveal MatchSuffixCount(); }
    var library := Seat(key, key.active).library;
    var n := if current.active == A then current.aRemaining else current.bRemaining;
    assert n == DeckSize(library);
    if current.skipDraw || n == 0 {
      wins := ExpandBranch(key, weight, 0, current, next, cards, lookahead);
      forall winner: Side ensures MatchSuffixCount(key,cards,lookahead,winner)==MatchBranchCount(key,cards,lookahead,winner,0)
      { reveal MatchSuffixCount(); }
      return;
    }
    forall winner: Side ensures MatchSuffixCount(key,cards,lookahead,winner)==MatchSuffixBranches(key,cards,lookahead,winner,0)
    { reveal MatchSuffixCount(); }
    wins := MatchWins(0, 0);
    for i: nat := 0 to |cards|
      invariant next.Valid()
      invariant forall winner: Side :: (WinnerCount(wins,winner)*LayerMass(next)+next.OutcomeValue(cards,lookahead,winner)+weight*MatchSuffixBranches(key,cards,lookahead,winner,i)==
        old(next.OutcomeValue(cards,lookahead,winner))+weight*MatchSuffixCount(key,cards,lookahead,winner))
    {
      var copies := library.counts[i];
      ghost var prior := wins;
      forall winner: Side
        ensures MatchSuffixBranches(key,cards,lookahead,winner,i)==(if copies==0 then 0 else copies*MatchBranchCount(key,cards,lookahead,winner,i))+MatchSuffixBranches(key,cards,lookahead,winner,i+1)
      { reveal MatchSuffixBranches(); }
      if copies > 0 {
        var branch := ExpandBranch(key, weight * copies, i, current, next, cards, lookahead);
        wins := AddWins(wins, branch, 1);
        forall winner: Side
          ensures WinnerCount(wins,winner)*LayerMass(next)+next.OutcomeValue(cards,lookahead,winner)+weight*MatchSuffixBranches(key,cards,lookahead,winner,i+1)==
            old(next.OutcomeValue(cards,lookahead,winner))+weight*MatchSuffixCount(key,cards,lookahead,winner)
        {
          WeightedSum(0,LayerMass(next),WinnerCount(prior,winner),WinnerCount(branch,winner));
          AssociateWeights(weight,copies,MatchBranchCount(key,cards,lookahead,winner,i));
          WeightedSum(0,weight,copies*MatchBranchCount(key,cards,lookahead,winner,i),MatchSuffixBranches(key,cards,lookahead,winner,i+1));
        }
      }
    }
    forall winner: Side ensures MatchSuffixBranches(key,cards,lookahead,winner,|cards|)==0
    { reveal MatchSuffixBranches(); }
  }

  // Drop terminal prefixes into the result and merge continuing ones in a fresh layer.
  method {:isolate_assertions} AdvanceMatch(current: Layer, cards: seq<TurnEngine.CardBehavior>,
      factorials: seq<nat>, lookahead: nat, progress: AnalysisProgress?, aStarts: bool, turn: nat)
      returns (next: Layer, wins: MatchWins)
    requires current.Valid() && current.width == |cards|
    requires current.aRemaining + current.bRemaining < |factorials| && FactorialTableIsExact(factorials)
    requires TurnEngine.IndexedCatalog(cards)
    modifies current.table
    ensures fresh(next) && fresh(next.table) && next.Valid() && Follows(current, next)
    ensures !current.skipDraw && (if current.active == A then current.aRemaining else current.bRemaining) == 0 ==> next.Empty()
    ensures forall winner: Side :: WinnerCount(wins,winner)+next.OutcomeValue(cards,lookahead,winner)==old(current.OutcomeValue(cards,lookahead,winner))
  {
    var n := if current.active == A then current.aRemaining else current.bRemaining;
    var aLeft := if current.active == A && !current.skipDraw && n > 0 then current.aRemaining - 1 else current.aRemaining;
    var bLeft := if current.active == B && !current.skipDraw && n > 0 then current.bRemaining - 1 else current.bRemaining;
    next := new Layer(Opponent(current.active), false, aLeft, bLeft, |cards|);
    assert Follows(current, next);
    assert next.table.entries==map[];
    forall winner: Side ensures next.OutcomeValue(cards,lookahead,winner)==0
    { WeightedMapProofs.Empty(MatchMeasure(next.active,next.skipDraw,next.width,cards,lookahead,winner)); }
    FactorialTableAt(factorials, aLeft);
    FactorialTableAt(factorials, bLeft);
    var suffixMass := factorials[aLeft] * factorials[bLeft];
    var raw := DrainLayer(current, next, cards, lookahead, progress, aStarts, turn, suffixMass);
    reveal LayerMass();
    assert suffixMass == LayerMass(next);
    wins := AddWins(MatchWins(0, 0), raw, suffixMass);

  }

  // Combine one finalized winner contribution with the remaining two layer potentials.
  lemma ConsumeState(entries: map<MatchKey, nat>, key: MatchKey, measure: MatchKey -> nat, mass: nat,
      rawBefore: nat, rawBranch: nat, beforeNext: nat, afterNext: nat, total: nat)
    requires key in entries
    requires rawBranch*mass+afterNext==beforeNext+entries[key]*measure(key)
    requires rawBefore*mass+beforeNext+WeightedMapProofs.Value(entries,measure)==total
    ensures (rawBefore+rawBranch)*mass+afterNext+WeightedMapProofs.Value(entries-{key},measure)==total
  {
    WeightedMapProofs.Remove(entries,key,measure);
    WeightedSum(0,mass,rawBefore,rawBranch);
  }

  // Consume a layer, counting raw prefix weights before multiplying by the common suffix mass.
  method {:isolate_assertions} DrainLayer(current: Layer, next: Layer, cards: seq<TurnEngine.CardBehavior>,
      lookahead: nat, progress: AnalysisProgress?, aStarts: bool, turn: nat, suffixMass: nat)
      returns (raw: MatchWins)
    requires current.Valid() && next.Valid() && Follows(current, next)
    requires current.table != next.table
    requires current.width == |cards| && TurnEngine.IndexedCatalog(cards)
    modifies current.table, next.table
    ensures current.Valid() && current.Empty() && next.Valid()
    ensures !current.skipDraw && (if current.active == A then current.aRemaining else current.bRemaining) == 0 ==> next.table.entries == old(next.table.entries)
    ensures forall winner: Side :: (WinnerCount(raw,winner)*LayerMass(next)+next.OutcomeValue(cards,lookahead,winner)==
      old(next.OutcomeValue(cards,lookahead,winner))+old(current.OutcomeValue(cards,lookahead,winner)))
  {
    var n := if current.active == A then current.aRemaining else current.bRemaining;
    ghost var initialKeys := next.table.entries;
    var total := current.Count();
    var pendingCredit: nat := 0;
    var reportCounter: bv8 := 0;
    raw := MatchWins(0, 0);
    if progress != null {
      progress.Report(if aStarts then AOnPlay else BOnPlay, turn, 0, total);
    }
    // One plain equation per winner keeps quantifiers out of the loop.
    ghost var mass := LayerMass(next);
    ghost var measureA := MatchMeasure(current.active,current.skipDraw,current.width,cards,lookahead,A);
    ghost var measureB := MatchMeasure(current.active,current.skipDraw,current.width,cards,lookahead,B);
    ghost var totalA := next.OutcomeValue(cards,lookahead,A)+current.OutcomeValue(cards,lookahead,A);
    ghost var totalB := next.OutcomeValue(cards,lookahead,B)+current.OutcomeValue(cards,lookahead,B);
    while !current.Empty()
      decreases |current.table.entries|
      invariant current.Valid() && next.Valid()
      invariant current.Count() <= total
      invariant !current.skipDraw && n == 0 ==> next.table.entries == initialKeys
      invariant raw.a*mass+next.OutcomeValue(cards,lookahead,A)+WeightedMapProofs.Value(current.table.entries,measureA)==totalA
      invariant raw.b*mass+next.OutcomeValue(cards,lookahead,B)+WeightedMapProofs.Value(current.table.entries,measureB)==totalB
    {
      ghost var priorEntries,priorRaw := current.table.entries,raw;
      ghost var beforeA,beforeB := next.OutcomeValue(cards,lookahead,A),next.OutcomeValue(cards,lookahead,B);
      var key, weight := current.Take();
      ghost var previousKeys := next.table.entries;
      var branch := ExpandState(key, weight, current, next, cards, lookahead);
      assert !current.skipDraw && n == 0 ==> next.table.entries == previousKeys;
      raw := AddWins(raw, branch, 1);
      ConsumeState(priorEntries,key,measureA,mass,priorRaw.a,branch.a,beforeA,next.OutcomeValue(cards,lookahead,A),totalA);
      ConsumeState(priorEntries,key,measureB,mass,priorRaw.b,branch.b,beforeB,next.OutcomeValue(cards,lookahead,B),totalB);
      assert raw.a == priorRaw.a+branch.a && raw.b == priorRaw.b+branch.b;
      assert current.table.entries == priorEntries-{key} && mass == LayerMass(next);
      if progress != null {
        // Batch terminal prefix credits and flush at the end of every layer.
        if branch.a > 0 || branch.b > 0 {
          pendingCredit := pendingCredit + branch.a + branch.b;
        }
        reportCounter := reportCounter + 1;
        if reportCounter == 0 || current.Empty() {
          if pendingCredit > 0 {
            progress.Credit(WeightedDeals(pendingCredit, suffixMass));
            pendingCredit := 0;
          }
          progress.Report(if aStarts then AOnPlay else BOnPlay, turn, total - current.Count(), total);
        }
      }
    }
    assert current.table.entries==map[];
    WeightedMapProofs.Empty(measureA);
    WeightedMapProofs.Empty(measureB);
    forall winner: Side ensures WinnerCount(raw,winner)*LayerMass(next)+next.OutcomeValue(cards,lookahead,winner)==
      old(next.OutcomeValue(cards,lookahead,winner))+old(current.OutcomeValue(cards,lookahead,winner))
    {
      if winner == A { assert totalA == old(next.OutcomeValue(cards,lookahead,A))+old(current.OutcomeValue(cards,lookahead,A)); }
      else { assert totalB == old(next.OutcomeValue(cards,lookahead,B))+old(current.OutcomeValue(cards,lookahead,B)); }
    }
  }

  // Iterate turn layers until all deals have reached a winner.
  method {:isolate_assertions} CountForward(a: seq<WeightedPlayer>, b: seq<WeightedPlayer>,
      first: Side, cards: seq<TurnEngine.CardBehavior>, aRemaining: nat, bRemaining: nat,
      factorials: seq<nat>, lookahead: nat, progress: AnalysisProgress?) returns (wins: MatchWins)
    requires TurnEngine.IndexedCatalog(cards)
    requires forall opener <- a :: PlayerWidth(opener.player, |cards|) && DeckSize(opener.player.library) == aRemaining && opener.player.tapped == ZeroCounts(|cards|) && opener.player.readySources == []
    requires forall opener <- b :: PlayerWidth(opener.player, |cards|) && DeckSize(opener.player.library) == bRemaining && opener.player.tapped == ZeroCounts(|cards|) && opener.player.readySources == []
    requires aRemaining + bRemaining < |factorials| && FactorialTableIsExact(factorials)
    ensures forall winner: Side :: WinnerCount(wins,winner)==OpeningPairs(a,b,first,cards,lookahead,winner,|a|)
  {
    var current := Seed(a, b, first, aRemaining, bRemaining, |cards|,cards,lookahead);
    var turn := 1;
    wins := MatchWins(0, 0);
    while !current.Empty()
      decreases !current.Empty(), current.aRemaining + current.bRemaining, current.skipDraw
      invariant fresh(current) && fresh(current.table) && current.Valid()
      invariant current.width == |cards| && current.aRemaining + current.bRemaining < |factorials|
      invariant forall winner: Side :: WinnerCount(wins,winner)+current.OutcomeValue(cards,lookahead,winner)==OpeningPairs(a,b,first,cards,lookahead,winner,|a|)
    {
      var next, branch := AdvanceMatch(current, cards, factorials, lookahead, progress, first == A, turn);
      wins := AddWins(wins, branch, 1);
      current := next;
      turn := turn + 1;
    }
    assert current.table.entries==map[];
    forall winner: Side ensures current.OutcomeValue(cards,lookahead,winner)==0
    { WeightedMapProofs.Empty(MatchMeasure(current.active,current.skipDraw,current.width,cards,lookahead,winner)); }
  }

  // Add wins multiplied by the number of deals represented by the branch.
  function AddWins(total: MatchWins, branch: MatchWins, weight: nat): (wins: MatchWins)
    ensures forall winner: Side :: WinnerCount(wins,winner)==WinnerCount(total,winner)+weight*WinnerCount(branch,winner)
  {
    if branch.a == 0 && branch.b == 0 then total
    else if weight == 1 then MatchWins(total.a + branch.a, total.b + branch.b)
    else MatchWins(total.a + weight * branch.a, total.b + weight * branch.b)
  }

  // Put all completions of a finished game in its winner's bucket.
  function WinnerWeight(side: Side,mass: nat): (wins: MatchWins)
    ensures forall winner: Side :: WinnerCount(wins,winner)==(if side==winner then mass else 0)
  { if side==A then MatchWins(mass,0) else MatchWins(0,mass) }

  // Independent reference for one specified initial state.
  function AnalyzeMatch(start: MatchState,cards: seq<TurnEngine.CardBehavior>,lookahead: nat := DefaultHorizon): MatchWins
    requires MatchWidth(start,cards)
    requires TurnEngine.IndexedCatalog(cards)
  { MatchWins(MatchSuffixCount(start,cards,lookahead,A),MatchSuffixCount(start,cards,lookahead,B)) }
}
