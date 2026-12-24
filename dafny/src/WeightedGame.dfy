include "Weighted.dfy"
include "Decks.dfy"
include "NativeMap.dfy"
include "ParallelMap.dfy"
include "Progress.dfy"

// The contract every game satisfies. A game counts the equally likely ways,
// called completions, to finish from a state, and nothing here names cards.
abstract module Game {
  import opened Weighted
  // Weight maps store states, so a game's native state codec builds on this.
  import NativeMap

  type Rules(!new)
  type State(==, !new)

  // A branch either continues, or finishes with a dense outcome index and the
  // number of completions that share that ending.
  datatype Step = Pending(state: State) | Done(outcome: nat, completions: nat)

  ghost predicate Valid(r: Rules, s: State)
  // Every continuing branch lowers the rank, so play terminates.
  ghost function Rank(r: Rules, s: State): nat
  ghost function Completions(r: Rules, s: State): nat
  function Outcomes(r: Rules): nat

  ghost predicate Follows(r: Rules, s: State, step: Step)
  {
    match step
    case Pending(t) => Valid(r, t) && Rank(r, t) < Rank(r, s)
    case Done(outcome, _) => outcome < Outcomes(r)
  }

  // The branches from a state, each with the number of ways to take it.
  function Expand(r: Rules, s: State): (steps: seq<(nat, Step)>)
    requires Valid(r, s)
    ensures forall p <- steps :: Follows(r, s, p.1)

  ghost function StepCompletions(r: Rules): Step -> nat
  {
    (step: Step) => match step case Pending(t) => Completions(r, t) case Done(_, completions) => completions
  }

  // The transition neither loses nor invents a completion.
  lemma Conserves(r: Rules, s: State)
    requires Valid(r, s)
    ensures Sum(Expand(r, s), StepCompletions(r)) == Completions(r, s)
}

// Exact outcome counting for any Game: a reference recurrence, and a layered
// solver that merges equal states and is proved equal to it.
abstract module WeightedGame {
  import G : Game
  import opened Weighted
  import Decks
  import NativeMap
  import ParallelMap
  import opened Progress

  // The reference: the completions from s, each valued by f of its outcome.
  // It is depth first and shares no storage or merging with the solver.
  function Value(r: G.Rules, s: G.State, f: nat -> nat): nat
    requires G.Valid(r, s)
    decreases G.Rank(r, s), 1
  {
    StepsValue(r, s, G.Expand(r, s), f)
  }

  function StepsValue(r: G.Rules, ghost s: G.State, steps: seq<(nat, G.Step)>, f: nat -> nat): nat
    requires forall p <- steps :: G.Follows(r, s, p.1)
    decreases G.Rank(r, s), 0, |steps|
  {
    if |steps| == 0 then 0 else
      var last := steps[|steps|-1];
      assert last in steps;
      StepsValue(r, s, steps[..|steps|-1], f) + last.0 * StepValue(r, s, last.1, f)
  }

  function StepValue(r: G.Rules, ghost s: G.State, step: G.Step, f: nat -> nat): nat
    requires G.Follows(r, s, step)
    decreases G.Rank(r, s), 0, 0
  {
    match step
    case Pending(t) => Value(r, t, f)
    case Done(outcome, completions) => completions * f(outcome)
  }

  ghost function Measure(r: G.Rules, f: nat -> nat): G.State -> nat
  {
    s => if G.Valid(r, s) then Value(r, s, f) else 0
  }

  ghost function Worth(r: G.Rules, f: nat -> nat): G.Step -> nat
  {
    (step: G.Step) => WorthOf(r, step, f)
  }

  ghost function WorthOf(r: G.Rules, step: G.Step, f: nat -> nat): nat
  {
    match step
    case Pending(t) => Measure(r, f)(t)
    case Done(outcome, completions) => completions * f(outcome)
  }

  ghost function Mass(r: G.Rules): G.State -> nat
  {
    s => G.Completions(r, s)
  }

  lemma StepsAreSum(r: G.Rules, s: G.State, steps: seq<(nat, G.Step)>, f: nat -> nat)
    requires forall p <- steps :: G.Follows(r, s, p.1)
    ensures StepsValue(r, s, steps, f) == Sum(steps, Worth(r, f))
  {
    if |steps| > 0 {
      assert steps[|steps|-1] in steps;
      StepsAreSum(r, s, steps[..|steps|-1], f);
    }
  }

  // Valuing every outcome as one counts the completions, so outcomes partition them.
  lemma Normalized(r: G.Rules, s: G.State)
    requires G.Valid(r, s)
    ensures Value(r, s, _ => 1) == G.Completions(r, s)
    decreases G.Rank(r, s)
  {
    var steps: seq<(nat, G.Step)> := G.Expand(r, s);
    var one: nat -> nat := _ => 1;
    forall p <- steps
      ensures Worth(r, one)(p.1) == G.StepCompletions(r)(p.1)
    {
      assert G.Follows(r, s, p.1);
      if p.1.Pending? {
        Normalized(r, p.1.state);
      }
    }
    SumSame(steps, Worth(r, one), G.StepCompletions(r));
    StepsAreSum(r, s, steps, one);
    G.Conserves(r, s);
  }

  // The keys a layer may hold: valid states of rank below the bound.
  ghost predicate Below(r: G.Rules, entries: map<G.State, nat>, bound: nat)
  {
    forall s <- entries :: G.Valid(r, s) && G.Rank(r, s) < bound
  }

  // Add scale times each item's weight to the state that make gives it.
  method Seed<X(!new)>(ghost r: G.Rules, table: NativeMap.WeightMap<G.State>, scale: nat,
      items: seq<(nat, X)>, make: X --> G.State, ghost bound: nat)
    requires forall p <- items :: make.requires(p.1) && G.Valid(r, make(p.1)) && G.Rank(r, make(p.1)) < bound
    requires Below(r, table.entries, bound)
    modifies table
    ensures Below(r, table.entries, bound)
    ensures forall m: G.State -> nat :: (MapSum(table.entries, m) ==
      old(MapSum(table.entries, m)) + scale * Sum(items, Composed(make, m)))
  {
    for i := 0 to |items|
      invariant Below(r, table.entries, bound)
      invariant forall m: G.State -> nat :: (MapSum(table.entries, m) ==
        old(MapSum(table.entries, m)) + scale * Sum(items[..i], Composed(make, m)))
    {
      var (weight, item) := items[i];
      assert items[i] in items;
      var key := make(item);
      var amount := scale * weight;
      ghost var before := table.entries;
      if amount > 0 {
        table.AddWeight(key, amount);
      }
      forall m: G.State -> nat
        ensures MapSum(table.entries, m) == old(MapSum(table.entries, m)) + scale * Sum(items[..i+1], Composed(make, m))
      {
        SumPrefixStep(items, i, Composed(make, m));
        assert Composed(make, m)(item) == m(key);
        if amount > 0 {
          Add(before, key, amount, m);
        }
        var sum := Sum(items[..i], Composed(make, m));
        assert scale * (sum + weight * m(key)) == scale * sum + amount * m(key);
      }
    }
    assert items[..|items|] == items;
  }

  ghost function Composed<X(!new)>(make: X --> G.State, m: G.State -> nat): X -> nat
  {
    x => if make.requires(x) then m(make(x)) else 0
  }

  // Seed every pair from two independent weighted lists, without building the pairs.
  method SeedProduct<X(!new), Y(!new)>(ghost r: G.Rules, table: NativeMap.WeightMap<G.State>,
      first: seq<(nat, X)>, second: seq<(nat, Y)>, make: (X, Y) -> G.State, ghost bound: nat)
    requires forall x <- first, y <- second ::
      G.Valid(r, make(x.1, y.1)) && G.Rank(r, make(x.1, y.1)) < bound
    requires Below(r, table.entries, bound)
    modifies table
    ensures Below(r, table.entries, bound)
    ensures forall m: G.State -> nat :: (MapSum(table.entries, m) ==
      old(MapSum(table.entries, m)) + Sum(first, Pairs(second, make, m)))
  {
    for i := 0 to |first|
      invariant Below(r, table.entries, bound)
      invariant forall m: G.State -> nat :: (MapSum(table.entries, m) ==
        old(MapSum(table.entries, m)) + Sum(first[..i], Pairs(second, make, m)))
    {
      var (weight, x) := first[i];
      assert first[i] in first;
      ghost var before := table.entries;
      Seed(r, table, weight, second, y => make(x, y), bound);
      forall m: G.State -> nat
        ensures MapSum(table.entries, m) == old(MapSum(table.entries, m)) + Sum(first[..i+1], Pairs(second, make, m))
      {
        SumPrefixStep(first, i, Pairs(second, make, m));
        SumSame(second, Composed(y => make(x, y), m), y => m(make(x, y)));
      }
    }
    assert first[..|first|] == first;
  }

  ghost function Pairs<X(!new), Y(!new)>(second: seq<(nat, Y)>, make: (X, Y) -> G.State, m: G.State -> nat): X -> nat
  {
    x => Sum(second, Partner(make, m, x))
  }

  ghost function Partner<X(!new), Y(!new)>(make: (X, Y) -> G.State, m: G.State -> nat, x: X): Y -> nat
  {
    y => m(make(x, y))
  }

  // The reference value of seeded states, computed one state at a time.
  method Unmerged<X(!new)>(r: G.Rules, items: seq<(nat, X)>, make: X --> G.State, f: nat -> nat)
      returns (value: nat)
    requires forall p <- items :: make.requires(p.1) && G.Valid(r, make(p.1))
    ensures value == Sum(items, Composed(make, Measure(r, f)))
  {
    value := 0;
    for i := 0 to |items|
      invariant value == Sum(items[..i], Composed(make, Measure(r, f)))
    {
      var (weight, item) := items[i];
      assert items[i] in items;
      SumPrefixStep(items, i, Composed(make, Measure(r, f)));
      value := value + weight * Value(r, make(item), f);
    }
    assert items[..|items|] == items;
  }

  method UnmergedProduct<X(!new), Y(!new)>(r: G.Rules, first: seq<(nat, X)>, second: seq<(nat, Y)>,
      make: (X, Y) -> G.State, f: nat -> nat) returns (value: nat)
    requires forall x <- first, y <- second :: G.Valid(r, make(x.1, y.1))
    ensures value == Sum(first, Pairs(second, make, Measure(r, f)))
  {
    value := 0;
    for i := 0 to |first|
      invariant value == Sum(first[..i], Pairs(second, make, Measure(r, f)))
    {
      var (weight, x) := first[i];
      assert first[i] in first;
      SumPrefixStep(first, i, Pairs(second, make, Measure(r, f)));
      var row := Unmerged(r, second, y => make(x, y), f);
      SumSame(second, Composed(y => make(x, y), Measure(r, f)), y => Measure(r, f)(make(x, y)));
      value := value + weight * row;
    }
    assert first[..|first|] == first;
  }

  // Drain layer after layer, merging equal states, until every completion has an
  // outcome. The result equals the reference for every valuation of outcomes.
  method Solve(r: G.Rules, start: NativeMap.WeightMap<G.State>, ghost bound: nat,
      progress: AnalysisProgress?, seating: Seating) returns (tally: seq<nat>)
    requires Below(r, start.entries, bound)
    modifies start
    ensures |tally| == G.Outcomes(r)
    ensures forall f: nat -> nat :: Tally(tally, f) == old(MapSum(start.entries, Measure(r, f)))
    ensures Decks.SumCounts(tally, 0) == old(MapSum(start.entries, Mass(r)))
  {
    ghost var initial := start.entries;
    var counts := new nat[G.Outcomes(r)](_ => 0);
    forall f: nat -> nat
      ensures Tally(counts[..], f) == 0
    {
      TallyZero(counts[..], f);
    }
    var layer := start;
    ghost var depth := bound;
    var turn := 1;
    while !layer.Empty()
      invariant layer == start || fresh(layer)
      invariant Below(r, layer.entries, depth)
      invariant forall f: nat -> nat ::
        MapSum(layer.entries, Measure(r, f)) + Tally(counts[..], f) == MapSum(initial, Measure(r, f))
      decreases depth
    {
      ghost var state := Pick(layer.entries);
      assert G.Rank(r, state) < depth;
      var next := Advance(r, layer, counts, depth - 1, progress, seating, turn);
      layer, depth, turn := next, depth - 1, turn + 1;
    }
    tally := counts[..];
    forall f: nat -> nat
      ensures Tally(tally, f) == MapSum(initial, Measure(r, f))
    {
      Empty(Measure(r, f));
    }
    TotalIsMass(r, initial, tally);
  }

  lemma TotalIsMass(r: G.Rules, initial: map<G.State, nat>, tally: seq<nat>)
    requires forall s <- initial :: G.Valid(r, s)
    requires forall f: nat -> nat :: Tally(tally, f) == MapSum(initial, Measure(r, f))
    ensures Decks.SumCounts(tally, 0) == MapSum(initial, Mass(r))
  {
    var one: nat -> nat := _ => 1;
    assert Tally(tally, one) == MapSum(initial, Measure(r, one));
    TallyTotal(tally, |tally|);
    assert tally[..|tally|] == tally;
    Decks.SumCountsDecompose(tally, |tally|);
    forall s <- initial
      ensures Measure(r, one)(s) == Mass(r)(s)
    {
      Normalized(r, s);
    }
    MapSumSame(initial, Measure(r, one), Mass(r));
  }

  lemma TallyTotal(counts: seq<nat>, length: nat)
    requires length <= |counts|
    ensures Tally(counts[..length], _ => 1) == Decks.SumPrefix(counts, length)
  {
    if length > 0 {
      TallyTotal(counts, length - 1);
      assert counts[..length][..length-1] == counts[..length-1];
    }
  }

  lemma MapSumSame(entries: map<G.State, nat>, first: G.State -> nat, second: G.State -> nat)
    requires forall s <- entries :: first(s) == second(s)
    ensures MapSum(entries, first) == MapSum(entries, second)
    decreases |entries|
  {
    if |entries| == 0 {
      assert entries == map[];
      Empty(first);
      Empty(second);
    } else {
      var key := Pick(entries);
      Remove(entries, key, first);
      Remove(entries, key, second);
      MapSumSame(entries - {key}, first, second);
    }
  }

  // Expand one whole layer into the outcome counts and a layer of continuing states.
  method Advance(r: G.Rules, layer: NativeMap.WeightMap<G.State>, counts: array<nat>, ghost bound: nat,
      progress: AnalysisProgress?, seating: Seating, turn: nat)
      returns (next: NativeMap.WeightMap<G.State>)
    requires counts.Length == G.Outcomes(r)
    requires Below(r, layer.entries, bound + 1)
    modifies layer, counts
    ensures fresh(next) && layer.entries == map[] && Below(r, next.entries, bound)
    ensures forall f: nat -> nat :: (MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) ==
      old(MapSum(layer.entries, Measure(r, f)) + Tally(counts[..], f)))
  {
    next := new NativeMap.WeightMap<G.State>();
    forall f: nat -> nat
      ensures MapSum(next.entries, Measure(r, f)) == 0
    {
      Empty(Measure(r, f));
    }
    var total := layer.Size();
    var batchSize := ParallelMap.BatchSize();
    if progress != null {
      progress.Report(seating, turn, 0, total);
    }
    while !layer.Empty()
      invariant layer != next && layer.Size() <= total
      invariant Below(r, layer.entries, bound + 1) && Below(r, next.entries, bound)
      invariant forall f: nat -> nat ::
        MapSum(layer.entries, Measure(r, f)) + MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) ==
        old(MapSum(layer.entries, Measure(r, f)) + Tally(counts[..], f))
      decreases |layer.entries|
    {
      var batch := TakeBatch(r, layer, batchSize, bound + 1);
      var credit := MergeBatch(r, batch, next, counts, bound);
      if progress != null {
        if credit > 0 {
          progress.Credit(credit);
        }
        progress.Report(seating, turn, total - layer.Size(), total);
      }
    }
  }

  // Remove a bounded number of states before computing their independent transitions.
  method TakeBatch(ghost r: G.Rules, layer: NativeMap.WeightMap<G.State>, limit: nat, ghost bound: nat)
      returns (batch: seq<(nat, G.State)>)
    requires limit > 0 && layer.entries != map[] && Below(r, layer.entries, bound)
    modifies layer
    ensures |batch| > 0 && |layer.entries| + |batch| == old(|layer.entries|)
    ensures Below(r, layer.entries, bound)
    ensures forall p <- batch :: G.Valid(r, p.1) && G.Rank(r, p.1) < bound
    ensures forall m: G.State -> nat ::
      MapSum(layer.entries, m) + Sum(batch, m) == old(MapSum(layer.entries, m))
  {
    batch := [];
    while |batch| < limit && !layer.Empty()
      invariant |layer.entries| + |batch| == old(|layer.entries|)
      invariant Below(r, layer.entries, bound)
      invariant forall p <- batch :: G.Valid(r, p.1) && G.Rank(r, p.1) < bound
      invariant forall m: G.State -> nat ::
        MapSum(layer.entries, m) + Sum(batch, m) == old(MapSum(layer.entries, m))
      decreases limit - |batch|
    {
      ghost var before := layer.entries;
      var state, weight := layer.TakeWeight();
      ghost var taken := batch;
      batch := batch + [(weight, state)];
      forall m: G.State -> nat
        ensures MapSum(layer.entries, m) + Sum(batch, m) == old(MapSum(layer.entries, m))
      {
        Remove(before, state, m);
        SumConcat(taken, [(weight, state)], m);
        assert Sum([(weight, state)], m) == weight * m(state);
      }
    }
  }

  // Expand a batch in parallel, then merge its branches one at a time.
  method MergeBatch(r: G.Rules, batch: seq<(nat, G.State)>, next: NativeMap.WeightMap<G.State>,
      counts: array<nat>, ghost bound: nat) returns (credit: nat)
    requires counts.Length == G.Outcomes(r)
    requires forall p <- batch :: G.Valid(r, p.1) && G.Rank(r, p.1) <= bound
    requires Below(r, next.entries, bound)
    modifies next, counts
    ensures Below(r, next.entries, bound)
    ensures forall f: nat -> nat :: (MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) ==
      old(MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f)) + Sum(batch, Measure(r, f)))
  {
    var states := seq(|batch|, i requires 0 <= i < |batch| => batch[i].1);
    var expanded := ParallelMap.Map(s requires G.Valid(r, s) => G.Expand(r, s), states);
    credit := 0;
    for i := 0 to |batch|
      invariant Below(r, next.entries, bound)
      invariant forall f: nat -> nat :: (MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) ==
        old(MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f)) + Sum(batch[..i], Measure(r, f)))
    {
      var (weight, state) := batch[i];
      assert batch[i] in batch;
      var steps := expanded[i];
      assert steps == G.Expand(r, state);
      var finished := MergeSteps(r, state, weight, steps, next, counts, bound);
      credit := credit + finished;
      forall f: nat -> nat
        ensures MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) ==
          old(MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f)) + Sum(batch[..i+1], Measure(r, f))
      {
        SumPrefixStep(batch, i, Measure(r, f));
        StepsAreSum(r, state, steps, f);
        assert Measure(r, f)(state) == Sum(steps, Worth(r, f));
      }
    }
    assert batch[..|batch|] == batch;
  }

  // Merge the branches of one state that has the given weight.
  method MergeSteps(r: G.Rules, ghost state: G.State, weight: nat, steps: seq<(nat, G.Step)>,
      next: NativeMap.WeightMap<G.State>, counts: array<nat>, ghost bound: nat) returns (credit: nat)
    requires counts.Length == G.Outcomes(r) && G.Valid(r, state) && G.Rank(r, state) <= bound
    requires forall p <- steps :: G.Follows(r, state, p.1)
    requires Below(r, next.entries, bound)
    modifies next, counts
    ensures Below(r, next.entries, bound)
    ensures forall f: nat -> nat :: (MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) ==
      old(MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f)) + weight * Sum(steps, Worth(r, f)))
  {
    credit := 0;
    for i := 0 to |steps|
      invariant Below(r, next.entries, bound)
      invariant forall f: nat -> nat :: (MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) ==
        old(MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f)) + weight * Sum(steps[..i], Worth(r, f)))
    {
      var (copies, step) := steps[i];
      assert steps[i] in steps;
      var finished := AddBranch(r, weight * copies, step, next, counts, bound);
      credit := credit + finished;
      forall f: nat -> nat
        ensures MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) ==
          old(MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f)) + weight * Sum(steps[..i+1], Worth(r, f))
      {
        SumPrefixStep(steps, i, Worth(r, f));
        var sum := Sum(steps[..i], Worth(r, f));
        assert weight * (sum + copies * Worth(r, f)(step)) == weight * sum + weight * copies * Worth(r, f)(step);
      }
    }
    assert steps[..|steps|] == steps;
  }

  // Store a continuing branch, or count a finished one and report its completions.
  method AddBranch(r: G.Rules, weight: nat, step: G.Step, next: NativeMap.WeightMap<G.State>,
      counts: array<nat>, ghost bound: nat) returns (finished: nat)
    requires counts.Length == G.Outcomes(r)
    requires match step
      case Pending(t) => G.Valid(r, t) && G.Rank(r, t) < bound
      case Done(outcome, _) => outcome < G.Outcomes(r)
    requires Below(r, next.entries, bound)
    modifies next, counts
    ensures Below(r, next.entries, bound)
    ensures forall f: nat -> nat :: (MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) ==
      old(MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f)) + weight * Worth(r, f)(step))
  {
    finished := 0;
    if weight == 0 {
      return;
    }
    ghost var entries, tallied := next.entries, counts[..];
    match step {
      case Pending(t) =>
        next.AddWeight(t, weight);
        forall f: nat -> nat
          ensures MapSum(next.entries, Measure(r, f)) == MapSum(entries, Measure(r, f)) + weight * Worth(r, f)(step)
        {
          Add(entries, t, weight, Measure(r, f));
        }
      case Done(outcome, completions) =>
        finished := weight * completions;
        counts[outcome] := counts[outcome] + finished;
        forall f: nat -> nat
          ensures Tally(counts[..], f) == Tally(tallied, f) + weight * Worth(r, f)(step)
        {
          assert counts[..] == tallied[outcome := tallied[outcome] + finished];
          TallyAdd(tallied, outcome, finished, f);
          assert finished * f(outcome) == weight * (completions * f(outcome));
        }
    }
  }
}
