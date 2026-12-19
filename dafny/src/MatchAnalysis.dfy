include "MatchOpenings.dfy"
include "MatchFrontier.dfy"

module MatchAnalysis {
  import opened MatchPlay
  import opened MatchOpenings
  import opened Decks
  import opened Combinatorics
  import opened Lookahead
  import TurnEngine
  import opened MatchFrontier
  import opened SimpleMatch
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
    method Report(aStarts: bool, turn: nat, completed: nat, total: nat)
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

  // Evaluate the weighted deals using the depth-first reference counter.
  method {:isolate_assertions} AnalyzeDeckMatchReference(a: Deck, b: Deck, requestedOpening: nat,
      life: nat, cards: seq<TurnEngine.CardBehavior>, lookahead: nat)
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
    var memo := new NativeMap.MutableMap<MatchState, MatchWins>();
    reveal MemoIsNormalized();
    var aStarts := CountOpeningPairs(aOpeners, bOpeners, A, cards, aRemaining, bRemaining, factorials, lookahead, memo);
    var bStarts := CountOpeningPairs(aOpeners, bOpeners, B, cards, aRemaining, bRemaining, factorials, lookahead, memo);
    result := Matchup(aStarts, bStarts);
  }

  // Count both seatings by merging weighted prefixes at every turn.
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
    var aStarts := CountForward(aOpeners, bOpeners, A, cards, aRemaining, bRemaining, factorials, lookahead, progress);
    var bStarts := CountForward(aOpeners, bOpeners, B, cards, aRemaining, bRemaining, factorials, lookahead, progress);
    result := Matchup(aStarts, bStarts);
  }

  opaque ghost function LayerMass(layer: Layer): nat
  {
    Factorial(layer.aRemaining) * Factorial(layer.bRemaining)
  }

  lemma LayerMassDefinition(layer: Layer)
    ensures LayerMass(layer) == Factorial(layer.aRemaining) * Factorial(layer.bRemaining)
  {
    reveal LayerMass();
  }

  // The number of physical choices for a state in this layer.
  function Choices(layer: Layer): nat
    reads layer
  {
    var n := if layer.active == A then layer.aRemaining else layer.bRemaining;
    if layer.skipDraw || n == 0 then 1 else n
  }

  // Every continuing state in a layer has the sizes and seat of the following layer.
  ghost predicate Follows(current: Layer, next: Layer)
    reads current, next
  {
    next.active == Opponent(current.active) && !next.skipDraw && next.width == current.width && next.rules == current.rules &&
    next.aRemaining == (if current.active == A && !current.skipDraw && current.aRemaining > 0 then current.aRemaining - 1 else current.aRemaining) &&
    next.bRemaining == (if current.active == B && !current.skipDraw && current.bRemaining > 0 then current.bRemaining - 1 else current.bRemaining)
  }

  // Advance a single draw branch; terminal counts here are prefix weights.
  method {:isolate_assertions} ExpandBranch(key: MatchState, weight: nat, draw: nat,
      current: Layer, next: Layer, cards: seq<TurnEngine.CardBehavior>, lookahead: nat)
      returns (wins: MatchWins)
    requires current.ValidKey(key) && current.rules.GeneralRules? && Follows(current, next) && next.Complete()
    requires current.table != next.table
    requires current.width == |cards| && forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires key.skipDraw || DeckSize(Seat(key, key.active).library) == 0 ||
      (draw < |cards| && Seat(key, key.active).library.counts[draw] > 0)
    modifies next, next.table
    ensures next.Complete()
    ensures wins.a + wins.b + next.Total() == old(next.Total()) + weight
    ensures !key.skipDraw && DeckSize(Seat(key, key.active).library) == 0 ==> next.keys == old(next.keys)
  {
    var step := TakeMatchTurn(key, cards, draw, lookahead);
    if step.Won? {
      wins := WinnerWeight(step.winner, weight);
    } else {
      assert next.ValidKey(step.state);
      next.Add(step.state, weight);
      wins := MatchWins(0, 0);
    }
  }

  // Distribute a state's weight over the possible draws.
  method {:isolate_assertions} ExpandGeneralState(key: MatchState, weight: nat,
      current: Layer, next: Layer, cards: seq<TurnEngine.CardBehavior>, lookahead: nat)
      returns (wins: MatchWins)
    requires current.ValidKey(key) && current.rules.GeneralRules? && Follows(current, next) && next.Complete()
    requires current.table != next.table
    requires current.width == |cards| && forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    modifies next, next.table
    ensures next.Complete()
    ensures wins.a + wins.b + next.Total() == old(next.Total()) + weight * Choices(current)
    ensures !key.skipDraw && DeckSize(Seat(key, key.active).library) == 0 ==> next.keys == old(next.keys)
  {
    var library := Seat(key, key.active).library;
    var n := if current.active == A then current.aRemaining else current.bRemaining;
    assert n == DeckSize(library);
    if current.skipDraw || n == 0 {
      wins := ExpandBranch(key, weight, 0, current, next, cards, lookahead);
      return;
    }
    ghost var before := next.Total();
    wins := MatchWins(0, 0);
    for i: nat := 0 to |cards|
      invariant next.Complete()
      invariant wins.a + wins.b + next.Total() == before + weight * SumPrefix(library.counts, i)
    {
      var copies := library.counts[i];
      if copies > 0 {
        var branch := ExpandBranch(key, weight * copies, i, current, next, cards, lookahead);
        wins := AddWins(wins, branch, 1);
      }
      DrawFrontier.WeightedSum(before, weight, SumPrefix(library.counts, i), copies);
    }
    SumCountsDecompose(library.counts, |cards|);
  }

  // Advance a scalar branch and merge its prefix into the next layer.
  method {:isolate_assertions} ExpandOrdinaryBranch(key: LayerKey, weight: nat, drawLand: bool,
      current: Layer, next: Layer) returns (wins: MatchWins)
    requires key.OrdinaryKey? && current.ValidCompactKey(key) && Follows(current, next) && next.Complete()
    requires current.table != next.table
    requires weight == 0 || current.skipDraw || current.ActiveRemaining() == 0 ||
      (if drawLand then key.ordinary.position.libraryLands > 0 else key.ordinary.position.libraryLands as nat < current.ActiveRemaining())
    modifies next, next.table
    ensures next.Complete()
    ensures wins.a + wins.b + next.Total() == old(next.Total()) + weight
    ensures !current.skipDraw && current.ActiveRemaining() == 0 ==> next.keys == old(next.keys)
  {
    wins := MatchWins(0, 0);
    if weight == 0 { return; }
    var step := TakeOrdinaryTurn(key.ordinary, current.rules, current.active, current.skipDraw,
      current.ActiveRemaining(), current.DefendingRemaining(), drawLand);
    if step.OrdinaryWon? {
      wins := WinnerWeight(step.winner, weight);
    } else {
      next.AddKey(OrdinaryKey(step.key), weight);
    }
  }

  // The two possible draw types exhaust this layer's physical draw choices.
  method {:isolate_assertions} ExpandState(key: LayerKey, weight: nat,
      current: Layer, next: Layer, cards: seq<TurnEngine.CardBehavior>, lookahead: nat)
      returns (wins: MatchWins)
    requires current.ValidCompactKey(key) && Follows(current, next) && next.Complete()
    requires current.table != next.table
    requires current.width == |cards| && forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    modifies next, next.table
    ensures next.Complete()
    ensures wins.a + wins.b + next.Total() == old(next.Total()) + weight * Choices(current)
    ensures !current.skipDraw && current.ActiveRemaining() == 0 ==> next.keys == old(next.keys)
  {
    if key.FullKey? {
      var state := RestoreMatchKey(key.full, current.active, current.skipDraw, current.untapped);
      wins := ExpandGeneralState(state, weight, current, next, cards, lookahead);
      return;
    }
    var n := current.ActiveRemaining();
    if current.skipDraw || n == 0 {
      wins := ExpandOrdinaryBranch(key, weight, false, current, next);
      return;
    }
    var lands := key.ordinary.position.libraryLands as nat;
    var creatures := n - lands;
    ghost var initial := next.Total();
    var landWins := ExpandOrdinaryBranch(key, weight * lands, true, current, next);
    var creatureWins := ExpandOrdinaryBranch(key, weight * creatures, false, current, next);
    wins := AddWins(landWins, creatureWins, 1);
    DrawFrontier.WeightedSum(initial, weight, lands, creatures);
  }

  // One consumed prefix shifts its weighted choices from pending to finalized or next-layer weights.
  lemma PreservePrefixMass(prior: nat, before: nat, remaining: nat, weight: nat, draws: nat, total: nat)
    requires before == remaining + weight
    requires prior + before * draws == total
    ensures prior + weight * draws + remaining * draws == total
  {
    DrawFrontier.WeightedSum(prior, draws, remaining, weight);
  }

  // Drawing one physical card reduces the suffix factorial by its number of choices.
  lemma ScaleLayerMass(current: Layer, next: Layer)
    requires Follows(current, next)
    ensures LayerMass(current) == Choices(current) * LayerMass(next)
  {
    reveal LayerMass();
    var n := if current.active == A then current.aRemaining else current.bRemaining;
    if !current.skipDraw && n > 0 {
      assert Factorial(n) == n * Factorial(n-1);
      if current.active == A {
        DrawFrontier.AssociateWeights(n, Factorial(next.aRemaining), Factorial(next.bRemaining));
      } else {
        DrawFrontier.AssociateWeights(Factorial(next.aRemaining), n, Factorial(next.bRemaining));
        DrawFrontier.AssociateWeights(n, Factorial(next.aRemaining), Factorial(next.bRemaining));
      }
    }
  }

  // Drop terminal prefixes into the result and merge continuing ones in a fresh layer.
  method {:isolate_assertions} AdvanceMatch(current: Layer, cards: seq<TurnEngine.CardBehavior>,
      factorials: seq<nat>, lookahead: nat, progress: MatchProgress?, aStarts: bool, turn: nat)
      returns (next: Layer, wins: MatchWins)
    requires current.Valid() && current.width == |cards|
    requires current.aRemaining + current.bRemaining < |factorials| && FactorialTableIsExact(factorials)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    modifies current
    ensures fresh(next) && fresh(next.table) && next.Valid() && Follows(current, next)
    ensures !current.skipDraw && (if current.active == A then current.aRemaining else current.bRemaining) == 0 ==> next.keys.NoKeys?
    ensures wins.a + wins.b + next.Total() * LayerMass(next) == old(current.Total()) * LayerMass(current)
  {
    var n := if current.active == A then current.aRemaining else current.bRemaining;
    var draws := Choices(current);
    var aLeft := if current.active == A && !current.skipDraw && n > 0 then current.aRemaining - 1 else current.aRemaining;
    var bLeft := if current.active == B && !current.skipDraw && n > 0 then current.bRemaining - 1 else current.bRemaining;
    next := new Layer(Opponent(current.active), false, aLeft, bLeft, |cards|, current.rules);
    assert Follows(current, next);
    FactorialTableAt(factorials, aLeft);
    FactorialTableAt(factorials, bLeft);
    var suffixMass := factorials[aLeft] * factorials[bLeft];
    ghost var initial := current.Total();
    var raw := DrainLayer(current, next, cards, lookahead, progress, aStarts, turn, suffixMass);
    next.CompleteIsValid();
    LayerMassDefinition(next);
    assert suffixMass == LayerMass(next);
    ScaleLayerMass(current, next);
    wins := AddWins(MatchWins(0, 0), raw, suffixMass);
    calc {
      wins.a + wins.b + next.Total() * LayerMass(next);
      == (raw.a + raw.b) * LayerMass(next) + next.Total() * LayerMass(next);
      == { DrawFrontier.WeightedSum(0, LayerMass(next), raw.a + raw.b, next.Total()); }
        (raw.a + raw.b + next.Total()) * LayerMass(next);
      == initial * draws * LayerMass(next);
      == { DrawFrontier.AssociateWeights(initial, draws, LayerMass(next)); }
        initial * LayerMass(current);
    }
  }

  // Consume a layer, counting raw prefix weights before multiplying by the common suffix mass.
  method {:isolate_assertions} DrainLayer(current: Layer, next: Layer, cards: seq<TurnEngine.CardBehavior>,
      lookahead: nat, progress: MatchProgress?, aStarts: bool, turn: nat, suffixMass: nat)
      returns (raw: MatchWins)
    requires current.Valid() && next.Complete() && Follows(current, next)
    requires current.table != next.table
    requires current.width == |cards| && forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    modifies current, next, next.table
    ensures current.Valid() && current.keys.NoKeys? && next.Complete()
    ensures !current.skipDraw && (if current.active == A then current.aRemaining else current.bRemaining) == 0 ==> next.keys == old(next.keys)
    ensures raw.a + raw.b + next.Total() == old(next.Total()) + old(current.Total()) * Choices(current)
  {
    var n := if current.active == A then current.aRemaining else current.bRemaining;
    var draws := Choices(current);
    ghost var initial := current.Total();
    ghost var initialNext := next.Total();
    ghost var initialKeys := next.keys;
    var total := current.count;
    var pendingCredit: nat := 0;
    var reportCounter: bv8 := 0;
    raw := MatchWins(0, 0);
    if progress != null {
      progress.Report(aStarts, turn, 0, total);
    }
    while !current.keys.NoKeys?
      decreases current.keys
      invariant current.Valid() && next.Complete()
      invariant current.count <= total
      invariant !current.skipDraw && n == 0 ==> next.keys == initialKeys
      invariant raw.a + raw.b + next.Total() + current.Total() * draws == initialNext + initial * draws
    {
      ghost var before := current.Total();
      ghost var prior := raw.a + raw.b + next.Total();
      assert prior + before * draws == initialNext + initial * draws;
      var key, weight := current.Take();
      ghost var remaining := current.Total();
      assert before == remaining + weight;
      ghost var previousKeys := next.keys;
      var branch := ExpandState(key, weight, current, next, cards, lookahead);
      assert !current.skipDraw && n == 0 ==> next.keys == previousKeys;
      raw := AddWins(raw, branch, 1);
      assert current.Total() == remaining;
      assert raw.a + raw.b + next.Total() == prior + weight * draws;
      PreservePrefixMass(prior, before, remaining, weight, draws, initialNext + initial * draws);
      if progress != null {
        // Batch terminal prefix credits and flush at the end of every layer.
        if branch.a > 0 || branch.b > 0 {
          pendingCredit := pendingCredit + branch.a + branch.b;
        }
        reportCounter := reportCounter + 1;
        if reportCounter == 0 || current.keys.NoKeys? {
          if pendingCredit > 0 {
            progress.Credit(pendingCredit * suffixMass);
            pendingCredit := 0;
          }
          progress.Report(aStarts, turn, total - current.count, total);
        }
      }
    }
    current.ZeroWeightWhenEmpty();
  }

  // Iterate turn layers until all deals have reached a winner.
  method {:isolate_assertions} CountForward(a: seq<WeightedPlayer>, b: seq<WeightedPlayer>,
      first: Side, cards: seq<TurnEngine.CardBehavior>, aRemaining: nat, bRemaining: nat,
      factorials: seq<nat>, lookahead: nat, progress: MatchProgress?) returns (wins: MatchWins)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires forall opener <- a :: PlayerWidth(opener.player, |cards|) && DeckSize(opener.player.library) == aRemaining
    requires forall opener <- b :: PlayerWidth(opener.player, |cards|) && DeckSize(opener.player.library) == bRemaining
    requires aRemaining + bRemaining < |factorials| && FactorialTableIsExact(factorials)
    ensures wins.a + wins.b == OpeningMass(a) * OpeningMass(b) * (Factorial(aRemaining) * Factorial(bRemaining))
  {
    var rules := SelectRules(cards, lookahead);
    if rules.OrdinaryRules? && (!(forall opener <- a :: Supports(opener.player, rules)) ||
        !(forall opener <- b :: Supports(opener.player, rules))) {
      rules := GeneralRules;
    }
    var current := Seed(a, b, first, aRemaining, bRemaining, |cards|, rules);
    current.CompleteIsValid();
    LayerMassDefinition(current);
    var turn := 1;
    wins := MatchWins(0, 0);
    while !current.keys.NoKeys?
      decreases !current.keys.NoKeys?, current.aRemaining + current.bRemaining, current.skipDraw
      invariant fresh(current) && fresh(current.table) && current.Valid()
      invariant current.width == |cards| && current.aRemaining + current.bRemaining < |factorials|
      invariant wins.a + wins.b + current.Total() * LayerMass(current) ==
        OpeningMass(a) * OpeningMass(b) * (Factorial(aRemaining) * Factorial(bRemaining))
    {
      var next, branch := AdvanceMatch(current, cards, factorials, lookahead, progress, first == A, turn);
      wins := AddWins(wins, branch, 1);
      current := next;
      turn := turn + 1;
    }
    current.ZeroWeightWhenEmpty();
  }

  // Add wins multiplied by the number of deals represented by the branch.
  function AddWins(total: MatchWins, branch: MatchWins, weight: nat): (wins: MatchWins)
    ensures wins.a + wins.b == total.a + total.b + weight * (branch.a + branch.b)
  {
    DrawFrontier.WeightedSum(total.a + total.b, weight, branch.a, branch.b);
    if branch.a == 0 && branch.b == 0 then total
    else if weight == 1 then MatchWins(total.a + branch.a, total.b + branch.b)
    else MatchWins(total.a + weight * branch.a, total.b + weight * branch.b)
  }

  // Weight and add the result of each A opener against the full list of B openers.
  method {:isolate_assertions} CountOpeningPairs(a: seq<WeightedPlayer>, b: seq<WeightedPlayer>,
      first: Side, cards: seq<TurnEngine.CardBehavior>, aRemaining: nat, bRemaining: nat,
      factorials: seq<nat>, lookahead: nat, memo: NativeMap.MutableMap<MatchState, MatchWins>) returns (wins: MatchWins)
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
    wins := MatchWins(0, 0);
    var i: nat := 0;
    while i < |a|
      invariant i <= |a|
      invariant MemoIsNormalized(memo)
      invariant wins.a + wins.b == OpeningMass(a[..i]) * perA
    {
      var branch := CountAgainstOpeners(a[i], b, first, cards, bRemaining,
        factorials, lookahead, memo);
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
      factorials: seq<nat>, lookahead: nat, memo: NativeMap.MutableMap<MatchState, MatchWins>) returns (wins: MatchWins)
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
      var branch := CountSuffixes(start, cards, factorials, lookahead, memo);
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
    wins := CountSuffixes(start, cards, factorials, lookahead, memo);
  }

  // Weight each draw by its remaining copies in the depth-first reference.
  method {:isolate_assertions} CountSuffixes(state: MatchState, cards: seq<TurnEngine.CardBehavior>,
      factorials: seq<nat>, lookahead: nat, memo: NativeMap.MutableMap<MatchState, MatchWins>) returns (wins: MatchWins)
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
      } else {
        assert state.skipDraw;
        assert DeckSize(step.state.a.library) + DeckSize(step.state.b.library) == n + other;
        CompletionMassBySeat(step.state, state.active);
        assert CompletionMass(step.state) == CompletionMass(state);
        wins := CountSuffixes(step.state, cards, factorials, lookahead, memo);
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
        var step := TakeMatchTurn(state, cards, i, lookahead);
        if step.Won? {
          branch := WinnerWeight(step.winner, suffixMass);
        } else {
          assert DeckSize(step.state.a.library) + DeckSize(step.state.b.library) == n + other - 1;
          CompletionMassBySeat(step.state, state.active);
          assert DeckSize(Seat(step.state, state.active).library) == n - 1;
          assert DeckSize(Seat(step.state, Opponent(state.active)).library) == other;
          assert CompletionMass(step.state) == suffixMass;
          branch := CountSuffixes(step.state, cards, factorials, lookahead, memo);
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
