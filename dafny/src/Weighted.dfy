// Exact weighted sums over finite maps, weighted sequences and dense tallies.
// All definitions here are erased.
module Weighted {
  ghost function Pick<K(!new)>(entries: map<K,nat>): (key: K)
    requires |entries| > 0
    ensures key in entries
  { var key :| key in entries; key }

  // The sum of each stored weight times the measure of its key.
  opaque ghost function MapSum<K(!new)>(entries: map<K,nat>, measure: K -> nat): nat
    decreases entries.Keys
  {
    if |entries| == 0 then 0 else
      var key := Pick(entries);
      entries[key] * measure(key) + MapSum(entries - {key},measure)
  }

  lemma Empty<K(!new)>(measure: K -> nat)
    ensures MapSum(map[],measure) == 0
  { reveal MapSum(); }

  // Any entry can be peeled off the sum, independent of the chosen iteration order.
  lemma Remove<K(!new)>(entries: map<K,nat>, key: K, measure: K -> nat)
    requires key in entries
    ensures MapSum(entries,measure) == entries[key]*measure(key) + MapSum(entries-{key},measure)
    decreases entries.Keys
  {
    // Establish the defining decomposition for the actual choice of MapSum.
    reveal MapSum();
    var chosen := Pick(entries);
    assert MapSum(entries,measure) == entries[chosen]*measure(chosen) + MapSum(entries-{chosen},measure);
    if chosen != key {
      assert (entries-{chosen}).Keys == entries.Keys-{chosen};
      assert (entries-{key}).Keys == entries.Keys-{key};
      assert (entries-{chosen}).Keys < entries.Keys;
      assert (entries-{key}).Keys < entries.Keys;
      Remove(entries-{chosen},key,measure);
      Remove(entries-{key},chosen,measure);
      assert (entries-{chosen})-{key} == (entries-{key})-{chosen};
      assert key in entries-{chosen} && chosen in entries-{key};
      assert (entries-{chosen})[key] == entries[key] && (entries-{key})[chosen] == entries[chosen];
      calc {
        MapSum(entries,measure);
        == entries[chosen]*measure(chosen) + MapSum(entries-{chosen},measure);
        == entries[chosen]*measure(chosen)+entries[key]*measure(key)+MapSum((entries-{chosen})-{key},measure);
        == entries[key]*measure(key)+MapSum(entries-{key},measure);
      }
    }
  }

  lemma Add<K(!new)>(entries: map<K,nat>, key: K, amount: nat, measure: K -> nat)
    ensures MapSum(entries[key := (if key in entries then entries[key] else 0) + amount],measure) ==
      MapSum(entries,measure) + amount*measure(key)
  {
    var updated := entries[key := (if key in entries then entries[key] else 0)+amount];
    Remove(updated,key,measure);
    if key in entries {
      Remove(entries,key,measure);
      assert updated-{key} == entries-{key};
    } else {
      assert updated-{key} == entries;
    }
  }

  // The sum of each item's weight times its measure.
  ghost function Sum<T>(items: seq<(nat,T)>, measure: T -> nat): nat
  {
    if |items| == 0 then 0 else
      var last := items[|items|-1];
      Sum(items[..|items|-1], measure) + last.0 * measure(last.1)
  }

  lemma SumPrefixStep<T>(items: seq<(nat,T)>, i: nat, measure: T -> nat)
    requires i < |items|
    ensures Sum(items[..i+1], measure) == Sum(items[..i], measure) + items[i].0 * measure(items[i].1)
  {
    assert items[..i+1][..i] == items[..i];
  }

  lemma SumConcat<T>(left: seq<(nat,T)>, right: seq<(nat,T)>, measure: T -> nat)
    ensures Sum(left + right, measure) == Sum(left, measure) + Sum(right, measure)
    decreases |right|
  {
    if |right| == 0 {
      assert left + right == left;
    } else {
      var n := |right| - 1;
      assert (left + right)[..|left + right|-1] == left + right[..n];
      SumConcat(left, right[..n], measure);
    }
  }

  // Larger measures give a sum at least as large.
  lemma SumAtMost<T>(items: seq<(nat,T)>, first: T -> nat, second: T -> nat)
    requires forall item <- items :: first(item.1) <= second(item.1)
    ensures Sum(items, first) <= Sum(items, second)
  {
    if |items| > 0 {
      var last := items[|items|-1];
      assert last in items;
      SumAtMost(items[..|items|-1], first, second);
      ScaleAtMost(last.0, first(last.1), second(last.1));
    }
  }

  lemma ScaleAtMost(scale: nat, first: nat, second: nat)
    requires first <= second
    ensures scale * first <= scale * second
  {}

  // Arithmetic facts, proved away from the large contexts that use them.
  lemma ScaleSum(scale: nat, first: nat, second: nat)
    ensures scale * (first + second) == scale * first + scale * second
  {}

  lemma ScaleStep(scale: nat, sum: nat, weight: nat, value: nat)
    ensures scale * (sum + weight * value) == scale * sum + (scale * weight) * value
  {
    ScaleSum(scale, sum, weight * value);
    Regroup(scale, weight, value);
  }

  lemma Regroup(first: nat, second: nat, third: nat)
    ensures first * (second * third) == first * second * third
  {}

  // Measures that agree on every item give the same sum.
  lemma SumSame<T>(items: seq<(nat,T)>, first: T -> nat, second: T -> nat)
    requires forall item <- items :: first(item.1) == second(item.1)
    ensures Sum(items, first) == Sum(items, second)
  {
    if |items| > 0 {
      assert items[|items|-1] in items;
      SumSame(items[..|items|-1], first, second);
    }
  }

  // A constant measure factors out of the total item weight.
  lemma SumConstant<T>(items: seq<(nat,T)>, measure: T -> nat, value: nat)
    requires forall item <- items :: item.0 > 0 ==> measure(item.1) == value
    ensures Sum(items, measure) == Sum(items, _ => 1) * value
  {
    if |items| > 0 {
      var last := items[|items|-1];
      assert last in items;
      var rest := items[..|items|-1];
      SumConstant(rest, measure, value);
      var total := Sum(rest, _ => 1);
      assert (total + last.0) * value == total * value + last.0 * value;
    }
  }

  // The value of dense outcome counts under a valuation of their indexes.
  ghost function Tally(counts: seq<nat>, f: nat -> nat): nat
  {
    if |counts| == 0 then 0 else Tally(counts[..|counts|-1], f) + counts[|counts|-1] * f(|counts|-1)
  }

  lemma TallyZero(counts: seq<nat>, f: nat -> nat)
    requires forall i | 0 <= i < |counts| :: counts[i] == 0
    ensures Tally(counts, f) == 0
  {
    if |counts| > 0 {
      TallyZero(counts[..|counts|-1], f);
    }
  }

  lemma TallyAdd(counts: seq<nat>, index: nat, amount: nat, f: nat -> nat)
    requires index < |counts|
    ensures Tally(counts[index := counts[index] + amount], f) == Tally(counts, f) + amount * f(index)
  {
    var n := |counts| - 1;
    var updated := counts[index := counts[index] + amount];
    if index == n {
      assert updated[..n] == counts[..n];
      assert (counts[n] + amount) * f(n) == counts[n] * f(n) + amount * f(n);
    } else {
      assert updated[..n] == counts[..n][index := counts[index] + amount];
      TallyAdd(counts[..n], index, amount, f);
    }
  }

  // An indicator valuation reads one count.
  lemma TallyOnly(counts: seq<nat>, index: nat, f: nat -> nat)
    requires forall i: nat | i < |counts| :: f(i) == (if i == index then 1 else 0)
    ensures Tally(counts, f) == (if index < |counts| then counts[index] else 0)
  {
    if |counts| > 0 {
      TallyOnly(counts[..|counts|-1], index, f);
    }
  }
}
