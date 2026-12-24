// A canonical order, so that nothing downstream can observe the order the input arrived in.
// Items are compared lexicographically by an integer key.
module CatalogOrder {
  predicate Before(a: seq<int>, b: seq<int>)
    decreases |a|
  {
    |b| > 0 && (|a| == 0 || a[0] < b[0] || (a[0] == b[0] && Before(a[1..], b[1..])))
  }

  lemma Trichotomy(a: seq<int>, b: seq<int>)
    ensures a == b || Before(a, b) || Before(b, a)
    ensures !(Before(a, b) && Before(b, a))
    ensures !Before(a, a)
    decreases |a|
  {
    if |a| > 0 && |b| > 0 { Trichotomy(a[1..], b[1..]); }
    if |a| > 0 { Trichotomy(a[1..], a[1..]); }
  }

  lemma Transitive(a: seq<int>, b: seq<int>, c: seq<int>)
    requires Before(a, b) && Before(b, c)
    ensures Before(a, c)
    decreases |a|
  {
    if |a| > 0 && a[0] == b[0] == c[0] { Transitive(a[1..], b[1..], c[1..]); }
  }

  ghost predicate Sorted<T>(items: seq<T>, key: T -> seq<int>)
  { forall i, j | 0 <= i < j < |items| :: !Before(key(items[j]), key(items[i])) }

  // Distinct items never share a key.
  ghost predicate Identified<T>(items: multiset<T>, key: T -> seq<int>)
  { forall x, y | x in items && y in items && key(x) == key(y) :: x == y }

  function Insert<T>(item: T, items: seq<T>, key: T -> seq<int>): (result: seq<T>)
    ensures multiset(result) == multiset(items) + multiset{item}
  {
    if |items| == 0 then [item] else
    if !Before(key(items[0]), key(item)) then [item] + items else
      assert items == [items[0]] + items[1..];
      [items[0]] + Insert(item, items[1..], key)
  }

  function Sort<T>(items: seq<T>, key: T -> seq<int>): (result: seq<T>)
    ensures multiset(result) == multiset(items)
  {
    if |items| == 0 then [] else
      assert items == [items[0]] + items[1..];
      Insert(items[0], Sort(items[1..], key), key)
  }

  lemma InsertSorted<T>(item: T, items: seq<T>, key: T -> seq<int>)
    requires Sorted(items, key)
    ensures Sorted(Insert(item, items, key), key)
  {
    var result := Insert(item, items, key);
    if |items| > 0 && !Before(key(items[0]), key(item)) {
      forall j | 0 < j < |result| ensures !Before(key(result[j]), key(item)) {
        Trichotomy(key(items[0]), key(item));
        Trichotomy(key(items[0]), key(result[j]));
        if Before(key(result[j]), key(item)) && Before(key(item), key(items[0])) {
          Transitive(key(result[j]), key(item), key(items[0]));
        }
      }
    } else if |items| > 0 {
      InsertSorted(item, items[1..], key);
      var tail := Insert(item, items[1..], key);
      forall j | 0 <= j < |tail| ensures !Before(key(tail[j]), key(items[0])) {
        assert tail[j] in multiset(tail);
        Trichotomy(key(items[0]), key(item));
        if tail[j] != item {
          assert tail[j] in multiset(items[1..]);
          var k :| 0 <= k < |items[1..]| && items[1..][k] == tail[j];
          assert items[k+1] == tail[j];
        }
      }
    }
  }

  lemma SortSorted<T>(items: seq<T>, key: T -> seq<int>)
    ensures Sorted(Sort(items, key), key)
  {
    if |items| > 0 {
      SortSorted(items[1..], key);
      InsertSorted(items[0], Sort(items[1..], key), key);
    }
  }

  lemma SortedUnique<T>(a: seq<T>, b: seq<T>, key: T -> seq<int>)
    requires Sorted(a, key) && Sorted(b, key)
    requires multiset(a) == multiset(b) && Identified(multiset(a), key)
    ensures a == b
    decreases |a|
  {
    assert |a| == |multiset(a)| == |multiset(b)| == |b|;
    if |a| > 0 {
      assert a[0] in multiset(b) && b[0] in multiset(a);
      var i :| 0 <= i < |b| && b[i] == a[0];
      var j :| 0 <= j < |a| && a[j] == b[0];
      Trichotomy(key(a[0]), key(b[0]));
      assert key(a[0]) == key(b[0]);
      assert a[0] == b[0];
      assert a == [a[0]] + a[1..] && b == [b[0]] + b[1..];
      assert multiset(a[1..]) == multiset(a) - multiset{a[0]};
      assert multiset(b[1..]) == multiset(b) - multiset{b[0]};
      SortedUnique(a[1..], b[1..], key);
    }
  }

  // The result depends only on which items were given, never on their order.
  lemma SortIgnoresOrder<T>(a: seq<T>, b: seq<T>, key: T -> seq<int>)
    requires multiset(a) == multiset(b) && Identified(multiset(a), key)
    ensures Sort(a, key) == Sort(b, key)
  {
    SortSorted(a, key);
    SortSorted(b, key);
    SortedUnique(Sort(a, key), Sort(b, key), key);
  }
}
