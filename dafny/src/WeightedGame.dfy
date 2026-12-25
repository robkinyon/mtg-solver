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

  // Equal rules in values no other thread holds. Rust counts references with
  // atomics, so workers that read the same card values contend for them.
  function Unshared(r: Rules): (copy: Rules)
    ensures copy == r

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

  // Completions as compiled code, to count the states a budget sets aside.
  function CountCompletions(r: Rules, s: State): (completions: nat)
    requires Valid(r, s)
    ensures completions == Completions(r, s)

  // The transition neither loses nor invents a completion.
  lemma Conserves(r: Rules, s: State)
    requires Valid(r, s)
    ensures Sum(Expand(r, s), StepCompletions(r)) == Completions(r, s)
}

// Exact outcome counting for any Game: a reference recurrence, and a layered
// solver that merges equal states. A state budget may set states aside; their
// completions are then reported as unknown, so the counts become bounds on the
// reference. With no budget the solver is proved equal to it.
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

  // A valuation that counts a chosen set of outcomes.
  ghost predicate Indicator(f: nat -> nat) { forall i: nat :: f(i) <= 1 }

  // No state is worth more than its completions.
  lemma AtMostCompletions(r: G.Rules, s: G.State, f: nat -> nat)
    requires G.Valid(r, s) && Indicator(f)
    ensures Value(r, s, f) <= G.Completions(r, s)
    decreases G.Rank(r, s)
  {
    var steps: seq<(nat, G.Step)> := G.Expand(r, s);
    forall p <- steps
      ensures Worth(r, f)(p.1) <= G.StepCompletions(r)(p.1)
    {
      assert G.Follows(r, s, p.1);
      match p.1
      case Pending(t) =>
        AtMostCompletions(r, t, f);
      case Done(outcome, completions) =>
        assert f(outcome) <= 1;
        ScaleAtMost(completions, f(outcome), 1);
    }
    SumAtMost(steps, Worth(r, f), G.StepCompletions(r));
    StepsAreSum(r, s, steps, f);
    G.Conserves(r, s);
  }

  // The states a budget set aside, and the completions they held.
  ghost predicate SetAside(r: G.Rules, lost: seq<(nat, G.State)>, unknown: nat)
  {
    (forall p <- lost :: G.Valid(r, p.1)) && unknown == Sum(lost, Mass(r))
  }

  lemma SetAsideBoth(r: G.Rules, first: seq<(nat, G.State)>, unknown: nat,
      second: seq<(nat, G.State)>, more: nat)
    requires SetAside(r, first, unknown) && SetAside(r, second, more)
    ensures SetAside(r, first + second, unknown + more)
    ensures forall m: G.State -> nat :: Sum(first + second, m) == Sum(first, m) + Sum(second, m)
  {
    SumConcat(first, second, Mass(r));
    forall m: G.State -> nat
      ensures Sum(first + second, m) == Sum(first, m) + Sum(second, m)
    {
      SumConcat(first, second, m);
    }
  }

  // What was set aside can add at most its completions to a count.
  lemma SetAsideAtMost(r: G.Rules, lost: seq<(nat, G.State)>, unknown: nat, f: nat -> nat)
    requires SetAside(r, lost, unknown) && Indicator(f)
    ensures Sum(lost, Measure(r, f)) <= unknown
  {
    forall p <- lost
      ensures Measure(r, f)(p.1) <= Mass(r)(p.1)
    {
      AtMostCompletions(r, p.1, f);
    }
    SumAtMost(lost, Measure(r, f), Mass(r));
  }

  // Above the budget, or what memory currently allows of it, set aside the
  // lightest states until a quarter of that is free. A zero budget keeps
  // everything.
  method Trim(r: G.Rules, table: NativeMap.WeightMap<G.State>, budget: nat, ghost bound: nat)
      returns (unknown: nat, ghost lost: seq<(nat, G.State)>)
    requires Below(r, table.entries, bound)
    modifies table
    ensures Below(r, table.entries, bound) && SetAside(r, lost, unknown)
    ensures budget == 0 ==> lost == [] && unknown == 0
    ensures forall m: G.State -> nat ::
      MapSum(table.entries, m) + Sum(lost, m) == old(MapSum(table.entries, m))
  {
    unknown, lost := 0, [];
    if budget == 0 {
      return;
    }
    var allowed := table.Allowance(budget);
    if table.Size() <= allowed {
      return;
    }
    var keep := allowed - allowed / 4;
    while table.Size() > keep
      invariant Below(r, table.entries, bound) && SetAside(r, lost, unknown)
      invariant forall m: G.State -> nat ::
        MapSum(table.entries, m) + Sum(lost, m) == old(MapSum(table.entries, m))
      decreases |table.entries|
    {
      ghost var before := table.entries;
      var state, weight := table.TakeLightest();
      SetAsideBoth(r, lost, unknown, [(weight, state)], weight * Mass(r)(state));
      forall m: G.State -> nat
        ensures MapSum(table.entries, m) + Sum(lost + [(weight, state)], m) == old(MapSum(table.entries, m))
      {
        Remove(before, state, m);
        assert Sum([(weight, state)], m) == weight * m(state);
      }
      unknown := unknown + weight * G.CountCompletions(r, state);
      lost := lost + [(weight, state)];
    }
  }

  // The keys a layer may hold: valid states of rank below the bound.
  ghost predicate Below(r: G.Rules, entries: map<G.State, nat>, bound: nat)
  {
    forall s <- entries :: G.Valid(r, s) && G.Rank(r, s) < bound
  }

  // Add scale times each item's weight to the state that make gives it.
  method Seed<X(!new)>(r: G.Rules, table: NativeMap.WeightMap<G.State>, scale: nat,
      items: seq<(nat, X)>, make: X --> G.State, budget: nat, ghost bound: nat)
      returns (unknown: nat, ghost lost: seq<(nat, G.State)>)
    requires forall p <- items :: make.requires(p.1) && G.Valid(r, make(p.1)) && G.Rank(r, make(p.1)) < bound
    requires Below(r, table.entries, bound)
    modifies table
    ensures Below(r, table.entries, bound) && SetAside(r, lost, unknown)
    ensures budget == 0 ==> lost == [] && unknown == 0
    ensures forall m: G.State -> nat :: (MapSum(table.entries, m) + Sum(lost, m) ==
      old(MapSum(table.entries, m)) + scale * Sum(items, Composed(make, m)))
  {
    unknown, lost := 0, [];
    for i := 0 to |items|
      invariant Below(r, table.entries, bound) && SetAside(r, lost, unknown)
      invariant budget == 0 ==> lost == [] && unknown == 0
      invariant forall m: G.State -> nat :: (MapSum(table.entries, m) + Sum(lost, m) ==
        old(MapSum(table.entries, m)) + scale * Sum(items[..i], Composed(make, m)))
    {
      var (weight, item) := items[i];
      assert items[i] in items;
      var key := make(item);
      var dropped, gone := AddState(r, table, scale * weight, key, budget, bound);
      forall m: G.State -> nat
        ensures MapSum(table.entries, m) + Sum(lost + gone, m) ==
          old(MapSum(table.entries, m)) + scale * Sum(items[..i+1], Composed(make, m))
      {
        SumPrefixStep(items, i, Composed(make, m));
        assert Composed(make, m)(item) == m(key);
        SumConcat(lost, gone, m);
        ScaleStep(scale, Sum(items[..i], Composed(make, m)), weight, m(key));
      }
      SetAsideBoth(r, lost, unknown, gone, dropped);
      unknown, lost := unknown + dropped, lost + gone;
    }
    assert items[..|items|] == items;
  }

  // Store one weighted state, keeping the table within the budget.
  method AddState(r: G.Rules, table: NativeMap.WeightMap<G.State>, amount: nat, key: G.State,
      budget: nat, ghost bound: nat) returns (unknown: nat, ghost lost: seq<(nat, G.State)>)
    requires G.Valid(r, key) && G.Rank(r, key) < bound
    requires Below(r, table.entries, bound)
    modifies table
    ensures Below(r, table.entries, bound) && SetAside(r, lost, unknown)
    ensures budget == 0 ==> lost == [] && unknown == 0
    ensures forall m: G.State -> nat ::
      MapSum(table.entries, m) + Sum(lost, m) == old(MapSum(table.entries, m)) + amount * m(key)
  {
    ghost var before := table.entries;
    if amount > 0 {
      table.AddWeight(key, amount);
    }
    forall m: G.State -> nat
      ensures MapSum(table.entries, m) == old(MapSum(table.entries, m)) + amount * m(key)
    {
      if amount > 0 {
        Add(before, key, amount, m);
      }
    }
    unknown, lost := Trim(r, table, budget, bound);
  }

  ghost function Composed<X(!new)>(make: X --> G.State, m: G.State -> nat): X -> nat
  {
    x => if make.requires(x) then m(make(x)) else 0
  }

  // Seed pairs from two independent weighted lists, without building the pairs.
  // Every pair has `each` completions. Past the budget, only a leading part of
  // each row is stored and the rest is set aside, so lists ordered heaviest
  // first keep the most.
  method SeedProduct<X(!new), Y(!new)>(r: G.Rules, table: NativeMap.WeightMap<G.State>,
      first: seq<(nat, X)>, second: seq<(nat, Y)>, make: (X, Y) -> G.State, each: nat,
      budget: nat, ghost bound: nat)
      returns (unknown: nat, ghost lost: seq<(nat, G.State)>)
    requires forall x <- first, y <- second ::
      G.Valid(r, make(x.1, y.1)) && G.Rank(r, make(x.1, y.1)) < bound && G.Completions(r, make(x.1, y.1)) == each
    requires table.entries == map[]
    modifies table
    ensures Below(r, table.entries, bound) && SetAside(r, lost, unknown)
    ensures budget == 0 ==> lost == [] && unknown == 0
    ensures forall m: G.State -> nat :: (MapSum(table.entries, m) + Sum(lost, m) ==
      Sum(first, Pairs(second, make, m)))
  {
    var lengths := RowLengths(first, second, budget);
    var after := SuffixWeights(second);
    unknown, lost := 0, [];
    forall m: G.State -> nat
      ensures MapSum(table.entries, m) == 0
    {
      Empty(m);
    }
    for i := 0 to |first|
      invariant Below(r, table.entries, bound) && SetAside(r, lost, unknown)
      invariant budget == 0 ==> lost == [] && unknown == 0
      invariant forall m: G.State -> nat :: (MapSum(table.entries, m) + Sum(lost, m) ==
        Sum(first[..i], Pairs(second, make, m)))
    {
      var (weight, x) := first[i];
      assert first[i] in first;
      var length := lengths[i];
      assert length in lengths;
      // Only the stored prefix may be copied: a row's remainder is nearly the whole list.
      var kept := second[..length];
      ghost var rest := second[length..];
      var partner := y => make(x, y);
      var dropped, gone := Seed(r, table, weight, kept, partner, budget, bound);
      SetAsideBoth(r, lost, unknown, gone, dropped);
      ghost var row := Scaled(weight, rest, partner);
      var skipped := weight * after[length] * each;
      RowSetAside(r, weight, rest, partner, each);
      SetAsideBoth(r, lost + gone, unknown + dropped, row, skipped);
      forall m: G.State -> nat
        ensures MapSum(table.entries, m) + Sum(lost + gone + row, m) == Sum(first[..i+1], Pairs(second, make, m))
      {
        SumConcat(lost, gone, m);
        SumPrefixStep(first, i, Pairs(second, make, m));
        assert second == kept + rest;
        SumConcat(kept, rest, Composed(partner, m));
        SumSame(second, Composed(partner, m), Partner(make, m, x));
        ScaledSum(weight, rest, partner, m);
        ScaleSum(weight, Sum(kept, Composed(partner, m)), Sum(rest, Composed(partner, m)));
      }
      unknown, lost := unknown + dropped + skipped, lost + gone + row;
    }
    assert first[..|first|] == first;
  }

  // The items scaled and made into states.
  ghost function Scaled<X(!new)>(scale: nat, items: seq<(nat, X)>, make: X --> G.State): seq<(nat, G.State)>
    requires forall p <- items :: make.requires(p.1)
  {
    if |items| == 0 then [] else
      var last := items[|items|-1];
      assert last in items;
      Scaled(scale, items[..|items|-1], make) + [(scale * last.0, make(last.1))]
  }

  lemma ScaledSum<X(!new)>(scale: nat, items: seq<(nat, X)>, make: X --> G.State, m: G.State -> nat)
    requires forall p <- items :: make.requires(p.1)
    ensures Sum(Scaled(scale, items, make), m) == scale * Sum(items, Composed(make, m))
  {
    if |items| > 0 {
      var rest, last := items[..|items|-1], items[|items|-1];
      assert last in items;
      ScaledSum(scale, rest, make, m);
      var tail: seq<(nat, G.State)> := [(scale * last.0, make(last.1))];
      SumConcat(Scaled(scale, rest, make), tail, m);
      assert tail[..0] == [];
      assert Sum(tail, m) == (scale * last.0) * m(make(last.1));
      assert Composed(make, m)(last.1) == m(make(last.1));
      SumPrefixStep(items, |items| - 1, Composed(make, m));
      assert items[..|items|] == items;
      ScaleStep(scale, Sum(rest, Composed(make, m)), last.0, m(make(last.1)));
    }
  }

  // Setting a whole row aside holds its total weight times the completions of each.
  lemma RowSetAside<X(!new)>(r: G.Rules, scale: nat, items: seq<(nat, X)>, make: X --> G.State, each: nat)
    requires forall p <- items ::
      make.requires(p.1) && G.Valid(r, make(p.1)) && G.Completions(r, make(p.1)) == each
    ensures SetAside(r, Scaled(scale, items, make), scale * Sum(items, _ => 1) * each)
  {
    ScaledValid(r, scale, items, make);
    ScaledSum(scale, items, make, Mass(r));
    forall p <- items
      ensures Composed(make, Mass(r))(p.1) == each
    {}
    SumConstant(items, Composed(make, Mass(r)), each);
    Regroup(scale, Sum(items, _ => 1), each);
  }

  lemma ScaledValid<X(!new)>(r: G.Rules, scale: nat, items: seq<(nat, X)>, make: X --> G.State)
    requires forall p <- items :: make.requires(p.1) && G.Valid(r, make(p.1))
    ensures forall q <- Scaled(scale, items, make) :: G.Valid(r, q.1)
  {
    if |items| > 0 {
      assert items[|items|-1] in items;
      ScaledValid(r, scale, items[..|items|-1], make);
    }
  }

  // The total weight from each position to the end.
  method SuffixWeights<Y(!new)>(items: seq<(nat, Y)>) returns (after: seq<nat>)
    ensures |after| == |items| + 1
    ensures forall i | 0 <= i <= |items| :: after[i] == Sum(items[i..], _ => 1)
  {
    var sums := new nat[|items| + 1](_ => 0);
    var i := |items|;
    while i > 0
      invariant 0 <= i <= |items|
      invariant forall j | i <= j <= |items| :: sums[j] == Sum(items[j..], _ => 1)
    {
      i := i - 1;
      assert items[i..] == [items[i]] + items[i+1..];
      SumConcat([items[i]], items[i+1..], _ => 1);
      assert Sum([items[i]], _ => 1) == items[i].0;
      sums[i] := items[i].0 + sums[i+1];
    }
    after := sums[..];
  }

  ghost function Pairs<X(!new), Y(!new)>(second: seq<(nat, Y)>, make: (X, Y) -> G.State, m: G.State -> nat): X -> nat
  {
    x => Sum(second, Partner(make, m, x))
  }

  ghost function Partner<X(!new), Y(!new)>(make: (X, Y) -> G.State, m: G.State -> nat, x: X): Y -> nat
  {
    y => m(make(x, y))
  }

  // How much of each row of pairs to store: everything within the budget, else
  // the pairs at or above the lowest weight that fits, then some of the next.
  // Only the usefulness of a budgeted result depends on this choice.
  method RowLengths<X, Y>(first: seq<(nat, X)>, second: seq<(nat, Y)>, budget: nat) returns (lengths: seq<nat>)
    ensures |lengths| == |first| && forall n <- lengths :: n <= |second|
    ensures budget == 0 ==> forall n <- lengths :: n == |second|
  {
    if budget == 0 || |first| * |second| <= budget {
      return seq(|first|, _ => |second|);
    }
    // Lists are nonempty here, and no pair outweighs the two leading items.
    var low, high := 0, if |first| > 0 && |second| > 0 then first[0].0 * second[0].0 + 1 else 1;
    // Stop near the threshold: every further step scans all rows, and the
    // weights have hundreds of bits.
    while high - low > 1 + low / 64
      invariant low < high
      decreases high - low
    {
      var middle := low + (high - low) / 2;
      var _, total := RowsAtLeast(first, second, middle);
      if total <= budget {
        high := middle;
      } else {
        low := middle;
      }
    }
    var heavy, kept := RowsAtLeast(first, second, high);
    var next, _ := RowsAtLeast(first, second, low);
    var spare: nat := if kept < budget then budget - kept else 0;
    var rows := new nat[|first|](_ => 0);
    for i := 0 to |first|
      invariant forall j | 0 <= j < i :: rows[j] <= |second|
    {
      var extra := if heavy[i] < next[i] then next[i] - heavy[i] else 0;
      var taken: nat := if extra < spare then extra else spare;
      spare := spare - taken;
      var length := heavy[i] + taken;
      rows[i] := if length <= |second| then length else |second|;
    }
    lengths := rows[..];
  }

  // The length of each row's leading run of pairs at or above a weight, and
  // their total. Rows only shorten when both lists are ordered heaviest first.
  method RowsAtLeast<X, Y>(first: seq<(nat, X)>, second: seq<(nat, Y)>, weight: nat)
      returns (lengths: seq<nat>, total: nat)
    ensures |lengths| == |first| && forall n <- lengths :: n <= |second|
  {
    var runs := new nat[|first|](_ => 0);
    total := 0;
    var length := |second|;
    for i := 0 to |first|
      invariant 0 <= length <= |second|
      invariant forall j | 0 <= j < i :: runs[j] <= |second|
    {
      while length > 0 && first[i].0 * second[length-1].0 < weight
        invariant 0 <= length <= |second|
      {
        length := length - 1;
      }
      runs[i], total := length, total + length;
    }
    lengths := runs[..];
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
  // outcome or was set aside to keep a layer within the budget. Outcomes and the
  // unknown remainder partition all completions, and each indicator valuation of
  // the reference lies between its tally and that plus the remainder. A zero
  // budget sets nothing aside, so the result then equals the reference for every
  // valuation of outcomes.
  method Solve(r: G.Rules, start: NativeMap.WeightMap<G.State>, ghost bound: nat,
      budget: nat, progress: AnalysisProgress?, seating: Seating) returns (tally: seq<nat>, unknown: nat)
    requires Below(r, start.entries, bound)
    modifies start
    ensures |tally| == G.Outcomes(r)
    ensures forall f: nat -> nat | Indicator(f) ::
      Tally(tally, f) <= old(MapSum(start.entries, Measure(r, f))) <= Tally(tally, f) + unknown
    ensures Decks.SumCounts(tally, 0) + unknown == old(MapSum(start.entries, Mass(r)))
    ensures budget == 0 ==> (unknown == 0 &&
      forall f: nat -> nat :: Tally(tally, f) == old(MapSum(start.entries, Measure(r, f))))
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
    unknown := 0;
    ghost var lost: seq<(nat, G.State)> := [];
    while !layer.Empty()
      invariant layer == start || fresh(layer)
      invariant Below(r, layer.entries, depth) && SetAside(r, lost, unknown)
      invariant budget == 0 ==> lost == [] && unknown == 0
      invariant forall f: nat -> nat ::
        MapSum(layer.entries, Measure(r, f)) + Tally(counts[..], f) + Sum(lost, Measure(r, f)) ==
        MapSum(initial, Measure(r, f))
      decreases depth
    {
      ghost var state := Pick(layer.entries);
      assert G.Rank(r, state) < depth;
      var next, dropped, gone := Advance(r, layer, counts, depth - 1, budget, progress, seating, turn);
      SetAsideBoth(r, lost, unknown, gone, dropped);
      layer, depth, turn, unknown, lost := next, depth - 1, turn + 1, unknown + dropped, lost + gone;
    }
    tally := counts[..];
    forall f: nat -> nat
      ensures Tally(tally, f) + Sum(lost, Measure(r, f)) == MapSum(initial, Measure(r, f))
    {
      Empty(Measure(r, f));
    }
    forall f: nat -> nat | Indicator(f)
      ensures Tally(tally, f) <= MapSum(initial, Measure(r, f)) <= Tally(tally, f) + unknown
    {
      SetAsideAtMost(r, lost, unknown, f);
    }
    TotalIsMass(r, initial, tally, lost, unknown);
  }

  // Valuing every outcome as one turns the tally and what was set aside into mass.
  lemma TotalIsMass(r: G.Rules, initial: map<G.State, nat>, tally: seq<nat>,
      lost: seq<(nat, G.State)>, unknown: nat)
    requires forall s <- initial :: G.Valid(r, s)
    requires SetAside(r, lost, unknown)
    requires forall f: nat -> nat :: Tally(tally, f) + Sum(lost, Measure(r, f)) == MapSum(initial, Measure(r, f))
    ensures Decks.SumCounts(tally, 0) + unknown == MapSum(initial, Mass(r))
  {
    var one: nat -> nat := _ => 1;
    assert Tally(tally, one) + Sum(lost, Measure(r, one)) == MapSum(initial, Measure(r, one));
    TallyTotal(tally, |tally|);
    assert tally[..|tally|] == tally;
    Decks.SumCountsDecompose(tally, |tally|);
    forall s <- initial
      ensures Measure(r, one)(s) == Mass(r)(s)
    {
      Normalized(r, s);
    }
    MapSumSame(initial, Measure(r, one), Mass(r));
    forall p <- lost
      ensures Measure(r, one)(p.1) == Mass(r)(p.1)
    {
      Normalized(r, p.1);
    }
    SumSame(lost, Measure(r, one), Mass(r));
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

  // Expand one whole layer into the outcome counts and a layer of continuing
  // states, keeping the new layer within the budget.
  method Advance(r: G.Rules, layer: NativeMap.WeightMap<G.State>, counts: array<nat>, ghost bound: nat,
      budget: nat, progress: AnalysisProgress?, seating: Seating, turn: nat)
      returns (next: NativeMap.WeightMap<G.State>, unknown: nat, ghost lost: seq<(nat, G.State)>)
    requires counts.Length == G.Outcomes(r)
    requires Below(r, layer.entries, bound + 1)
    modifies layer, counts
    ensures fresh(next) && layer.entries == map[] && Below(r, next.entries, bound)
    ensures SetAside(r, lost, unknown)
    ensures budget == 0 ==> lost == [] && unknown == 0
    ensures forall f: nat -> nat :: (MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) + Sum(lost, Measure(r, f)) ==
      old(MapSum(layer.entries, Measure(r, f)) + Tally(counts[..], f)))
  {
    next := new NativeMap.WeightMap<G.State>();
    unknown, lost := 0, [];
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
      invariant SetAside(r, lost, unknown)
      invariant budget == 0 ==> lost == [] && unknown == 0
      invariant forall f: nat -> nat ::
        MapSum(layer.entries, Measure(r, f)) + MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) +
          Sum(lost, Measure(r, f)) ==
        old(MapSum(layer.entries, Measure(r, f)) + Tally(counts[..], f))
      decreases |layer.entries|
    {
      var batch := TakeBatch(r, layer, batchSize, bound + 1);
      var credit, dropped, gone := MergeBatch(r, batch, next, counts, budget, bound);
      SetAsideBoth(r, lost, unknown, gone, dropped);
      unknown, lost := unknown + dropped, lost + gone;
      if progress != null {
        if credit + dropped > 0 {
          progress.Credit(credit + dropped);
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
      counts: array<nat>, budget: nat, ghost bound: nat)
      returns (credit: nat, unknown: nat, ghost lost: seq<(nat, G.State)>)
    requires counts.Length == G.Outcomes(r)
    requires forall p <- batch :: G.Valid(r, p.1) && G.Rank(r, p.1) <= bound
    requires Below(r, next.entries, bound)
    modifies next, counts
    ensures Below(r, next.entries, bound) && SetAside(r, lost, unknown)
    ensures budget == 0 ==> lost == [] && unknown == 0
    ensures forall f: nat -> nat :: (MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) + Sum(lost, Measure(r, f)) ==
      old(MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f)) + Sum(batch, Measure(r, f)))
  {
    var states := seq(|batch|, i requires 0 <= i < |batch| => batch[i].1);
    var expanded := ParallelMap.Map(s requires G.Valid(r, s) => G.Expand(G.Unshared(r), s), states);
    credit, unknown, lost := 0, 0, [];
    for i := 0 to |batch|
      invariant Below(r, next.entries, bound) && SetAside(r, lost, unknown)
      invariant budget == 0 ==> lost == [] && unknown == 0
      invariant forall f: nat -> nat :: (MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) + Sum(lost, Measure(r, f)) ==
        old(MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f)) + Sum(batch[..i], Measure(r, f)))
    {
      var (weight, state) := batch[i];
      assert batch[i] in batch;
      var steps := expanded[i];
      assert steps == G.Expand(r, state);
      var finished := MergeSteps(r, state, weight, steps, next, counts, bound);
      credit := credit + finished;
      var dropped, gone := Trim(r, next, budget, bound);
      SetAsideBoth(r, lost, unknown, gone, dropped);
      unknown, lost := unknown + dropped, lost + gone;
      forall f: nat -> nat
        ensures MapSum(next.entries, Measure(r, f)) + Tally(counts[..], f) + Sum(lost, Measure(r, f)) ==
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
