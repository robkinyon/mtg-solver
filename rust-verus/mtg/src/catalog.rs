//! Why reading a card file gives what [`crate::cards`] says, and the sorting
//! it takes.

#[cfg(verus_only)]
use crate::cards::*;
use crate::cards::{Five, Grant, Kind};
use crate::load::{Card, Item, Skill};
#[cfg(verus_only)]
use crate::load::deeds;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::relations::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

/// What the program's values stand for.
pub open spec fn viewed<T: View>(items: Seq<T>) -> Seq<T::V> {
    items.map_values(|item: T| item@)
}

// ---- Counting letters. ----

// Spec: CARDS-3, the order of letters changes nothing.
// Why: the program counts letters as it goes.
pub proof fn lemma_count_start(text: Seq<char>, c: char)
    ensures
        text.take(0).to_multiset().count(c) == 0,
{
    broadcast use group_to_multiset_ensures;

    assert(text.take(0) =~= Seq::empty());
    assert(text.take(0).to_multiset().len() == 0);
}

// Spec: CARDS-3, the order of letters changes nothing.
// Why: each letter read adds one to its count.
pub proof fn lemma_count_next(text: Seq<char>, i: int, c: char)
    requires
        0 <= i < text.len(),
    ensures
        text.take(i + 1).to_multiset().count(c) == text.take(i).to_multiset().count(c) + if text[i]
            == c {
            1nat
        } else {
            0
        },
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    assert(text.take(i + 1) =~= text.take(i).push(text[i]));
}

// Spec: SAFE-1, no number is out of range.
// Why: each character is at most one colour's letter.
pub proof fn lemma_five_counts(text: Seq<char>)
    ensures
        counted(text).w + counted(text).u + counted(text).b + counted(text).r + counted(text).g
            <= text.len(),
    decreases text.len(),
{
    if text.len() == 0 {
        lemma_count_start(text, 'W');
        lemma_count_start(text, 'U');
        lemma_count_start(text, 'B');
        lemma_count_start(text, 'R');
        lemma_count_start(text, 'G');
        assert(text.take(0) =~= text);
    } else {
        let n = text.len() - 1;
        lemma_five_counts(text.take(n));
        lemma_count_next(text, n, 'W');
        lemma_count_next(text, n, 'U');
        lemma_count_next(text, n, 'B');
        lemma_count_next(text, n, 'R');
        lemma_count_next(text, n, 'G');
        assert(text.take(n + 1) =~= text);
    }
}

// Spec: CARDS-1, names are well formed.
// Why: a name holds no comma exactly when none is counted.
pub proof fn lemma_contains_count<A>(items: Seq<A>, x: A)
    ensures
        items.contains(x) <==> items.to_multiset().count(x) > 0,
{
    broadcast use group_to_multiset_ensures;

}

// Spec: SAFE-1, no number overflows.
// Why: more digits never write a smaller number.
pub proof fn lemma_value_grows(text: Seq<char>, i: int)
    requires
        0 <= i <= text.len(),
        forall|j: int| 0 <= j < text.len() ==> is_digit(#[trigger] text[j]),
    ensures
        value(text.take(i)) <= value(text),
    decreases text.len() - i,
{
    if i < text.len() {
        lemma_value_grows(text, i + 1);
        assert(text.take(i + 1).drop_last() =~= text.take(i));
        assert(is_digit(text[i]));
    } else {
        assert(text.take(i) =~= text);
    }
}

// ---- Keys. ----

pub open spec fn ints(key: Seq<i128>) -> Seq<int> {
    key.map_values(|x: i128| x as int)
}

/// The order that `rank`'s keys give.
pub open spec fn ranked_by<A>(rank: spec_fn(A) -> Seq<int>) -> spec_fn(A, A) -> bool {
    |a: A, b: A| lex_le(rank(a), rank(b))
}

/// `keys` are the keys of `items`.
pub open spec fn keyed<A>(items: Seq<A>, keys: Seq<Vec<i128>>, rank: spec_fn(A) -> Seq<int>) -> bool {
    &&& keys.len() == items.len()
    &&& forall|i: int| 0 <= i < items.len() ==> ints((#[trigger] keys[i])@) == rank(items[i])
}

// Spec: SAFE-2 and CARDS-2, cards can be put in order.
// Why: the order of keys is antisymmetric.
pub proof fn lemma_lex_antisymmetric(a: Seq<int>, b: Seq<int>)
    requires
        lex_le(a, b),
        lex_le(b, a),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_lex_antisymmetric(a.drop_first(), b.drop_first());
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    } else {
        assert(a =~= b);
    }
}

// Spec: CARDS-2, cards can be put in order.
// Why: the order of keys is transitive.
pub proof fn lemma_lex_transitive(a: Seq<int>, b: Seq<int>, c: Seq<int>)
    requires
        lex_le(a, b),
        lex_le(b, c),
    ensures
        lex_le(a, c),
    decreases a.len(),
{
    if a.len() > 0 && a[0] == c[0] {
        lemma_lex_transitive(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

// Spec: CARDS-2, cards can be put in order.
// Why: any two keys compare.
pub proof fn lemma_lex_connected(a: Seq<int>, b: Seq<int>)
    ensures
        lex_le(a, b) || lex_le(b, a),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_lex_connected(a.drop_first(), b.drop_first());
    }
}

pub fn no_later(a: &[i128], b: &[i128]) -> (le: bool)
    ensures
        le == lex_le(ints(a@), ints(b@)),
{
    let mut i = 0;
    assert(ints(a@).skip(0) =~= ints(a@));
    assert(ints(b@).skip(0) =~= ints(b@));
    while i < a.len()
        invariant
            i <= a@.len(),
            i <= b@.len(),
            lex_le(ints(a@), ints(b@)) == lex_le(ints(a@).skip(i as int), ints(b@).skip(i as int)),
        decreases a@.len() - i,
    {
        if i == b.len() || a[i] > b[i] {
            return false;
        }
        if a[i] < b[i] {
            return true;
        }
        assert(ints(a@).skip(i as int).drop_first() =~= ints(a@).skip(i + 1));
        assert(ints(b@).skip(i as int).drop_first() =~= ints(b@).skip(i + 1));
        i += 1;
    }
    true
}

// ---- Sorting. ----

// Spec: CARDS-2, the cards are in card order.
// Why: an empty list is in order.
pub proof fn lemma_nothing_sorted<A>(items: Seq<A>, rank: spec_fn(A) -> Seq<int>)
    requires
        items.len() == 0,
    ensures
        sorted_by(items, ranked_by(rank)),
{
}

// Spec: CARDS-2, the cards are in card order.
// Why: inserting an item in its place keeps a list in order.
proof fn lemma_insert_sorted<A>(items: Seq<A>, i: int, item: A, rank: spec_fn(A) -> Seq<int>)
    requires
        0 <= i <= items.len(),
        sorted_by(items, ranked_by(rank)),
        forall|j: int| 0 <= j < i ==> lex_le(rank(#[trigger] items[j]), rank(item)),
        i < items.len() ==> !lex_le(rank(items[i]), rank(item)),
    ensures
        sorted_by(items.insert(i, item), ranked_by(rank)),
        items.insert(i, item).to_multiset() == items.to_multiset().insert(item),
{
    let leq = ranked_by(rank);
    let after = items.insert(i, item);
    assert(after.remove(i) =~= items);
    assert(after[i] == item);
    assert(after.to_multiset() =~= items.to_multiset().insert(item)) by {
        broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

        assert(after.remove(i).to_multiset() == after.to_multiset().remove(after[i]));
        assert(after.contains(item));
        assert(after.to_multiset().count(item) > 0);
    }
    assert forall|a: int, b: int| 0 <= a < b < after.len() implies #[trigger] leq(
        after[a],
        after[b],
    ) by {
        if b < i {
            assert(leq(items[a], items[b]));
        } else if b == i {
        } else if a > i {
            assert(leq(items[a - 1], items[b - 1]));
        } else {
            lemma_lex_connected(rank(items[i]), rank(item));
            assert(leq(item, items[i]));
            if i < b - 1 {
                assert(leq(items[i], items[b - 1]));
                lemma_lex_transitive(rank(item), rank(items[i]), rank(items[b - 1]));
            }
            assert(leq(item, items[b - 1]));
            if a < i {
                lemma_lex_transitive(rank(items[a]), rank(item), rank(items[b - 1]));
            }
        }
    }
}

/// Puts `item` in its place among items already in order.
pub fn insert<T: View>(
    items: &mut Vec<T>,
    keys: &mut Vec<Vec<i128>>,
    item: T,
    key: Vec<i128>,
    Ghost(rank): Ghost<spec_fn(T::V) -> Seq<int>>,
)
    requires
        sorted_by(viewed(old(items)@), ranked_by(rank)),
        keyed(viewed(old(items)@), old(keys)@, rank),
        ints(key@) == rank(item@),
    ensures
        sorted_by(viewed(final(items)@), ranked_by(rank)),
        keyed(viewed(final(items)@), final(keys)@, rank),
        viewed(final(items)@).to_multiset() == viewed(old(items)@).to_multiset().insert(item@),
        final(items)@.len() == old(items)@.len() + 1,
        exists|i: int|
            0 <= i <= old(items)@.len() && final(items)@ == #[trigger] old(items)@.insert(i, item),
{
    let ghost held = viewed(items@);
    let mut i = 0;
    while i < keys.len() && no_later(keys[i].as_slice(), key.as_slice())
        invariant
            i <= keys@.len(),
            items@ == old(items)@,
            keys@ == old(keys)@,
            held == viewed(items@),
            keyed(held, keys@, rank),
            ints(key@) == rank(item@),
            forall|j: int| 0 <= j < i ==> lex_le(rank(#[trigger] held[j]), rank(item@)),
        decreases keys@.len() - i,
    {
        assert(ints(keys@[i as int]@) == rank(held[i as int]));
        i += 1;
    }
    proof {
        if i < held.len() {
            assert(ints(keys@[i as int]@) == rank(held[i as int]));
        }
        lemma_insert_sorted(held, i as int, item@, rank);
    }
    let ghost added = item@;
    items.insert(i, item);
    keys.insert(i, key);
    assert(viewed(items@) =~= held.insert(i as int, added));
}

// Spec: CARDS-2, the same cards in the same order.
// Why: only one arrangement of the items is in order.
proof fn lemma_sorted_same<A>(a: Seq<A>, b: Seq<A>, leq: spec_fn(A, A) -> bool)
    requires
        sorted_by(a, leq),
        sorted_by(b, leq),
        a.to_multiset() == b.to_multiset(),
        forall|x: A| #[trigger] leq(x, x),
        forall|x: A, y: A|
            a.contains(x) && a.contains(y) && #[trigger] leq(x, y) && #[trigger] leq(y, x) ==> x
                == y,
    ensures
        a == b,
    decreases a.len(),
{
    broadcast use group_to_multiset_ensures;

    assert(a.len() == b.len()) by {
        assert(a.to_multiset().len() == a.len());
    }
    if a.len() > 0 {
        assert(a.contains(a[0]));
        lemma_same_members(a, b, a[0]);
        assert(b.contains(b[0]));
        lemma_same_members(b, a, b[0]);
        let i = choose|i: int| 0 <= i < b.len() && b[i] == a[0];
        let j = choose|j: int| 0 <= j < a.len() && a[j] == b[0];
        assert(leq(b[0], a[0])) by {
            if i > 0 {
                assert(leq(b[0], b[i]));
            }
        }
        assert(leq(a[0], b[0])) by {
            if j > 0 {
                assert(leq(a[0], a[j]));
            }
        }
        assert(a[0] == b[0]);
        assert(a.drop_first() =~= a.remove(0));
        assert(b.drop_first() =~= b.remove(0));
        assert forall|x: A, y: A|
            a.drop_first().contains(x) && a.drop_first().contains(y) && #[trigger] leq(x, y)
                && #[trigger] leq(y, x) implies x == y by {
            let m = choose|m: int| 0 <= m < a.len() - 1 && a.drop_first()[m] == x;
            let n = choose|n: int| 0 <= n < a.len() - 1 && a.drop_first()[n] == y;
            assert(a[m + 1] == x && a[n + 1] == y);
        }
        assert(sorted_by(a.drop_first(), leq)) by {
            assert forall|m: int, n: int| 0 <= m < n < a.len() - 1 implies #[trigger] leq(
                a.drop_first()[m],
                a.drop_first()[n],
            ) by {
                assert(leq(a[m + 1], a[n + 1]));
            }
        }
        assert(sorted_by(b.drop_first(), leq)) by {
            assert forall|m: int, n: int| 0 <= m < n < b.len() - 1 implies #[trigger] leq(
                b.drop_first()[m],
                b.drop_first()[n],
            ) by {
                assert(leq(b[m + 1], b[n + 1]));
            }
        }
        lemma_sorted_same(a.drop_first(), b.drop_first(), leq);
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    } else {
        assert(a =~= b);
    }
}

// Spec: CARDS-2, the same items in the same order.
// Why: among items in order there is a place for one more.
proof fn lemma_place<A>(sorted: Seq<A>, rank: spec_fn(A) -> Seq<int>, x: A, from: int) -> (at: int)
    requires
        0 <= from <= sorted.len(),
        forall|i: int| 0 <= i < from ==> ranked_by(rank)(#[trigger] sorted[i], x),
    ensures
        0 <= at <= sorted.len(),
        forall|i: int| 0 <= i < at ==> ranked_by(rank)(#[trigger] sorted[i], x),
        at < sorted.len() ==> !ranked_by(rank)(sorted[at], x),
    decreases sorted.len() - from,
{
    if from < sorted.len() && ranked_by(rank)(sorted[from], x) {
        lemma_place(sorted, rank, x, from + 1)
    } else {
        from
    }
}

// Spec: CARDS-2, the same items in the same order.
// Why: any items can be put in order, one at a time.
proof fn lemma_orderable<A>(items: Seq<A>, rank: spec_fn(A) -> Seq<int>) -> (sorted: Seq<A>)
    ensures
        sorted_by(sorted, ranked_by(rank)),
        sorted.to_multiset() == items.to_multiset(),
    decreases items.len(),
{
    broadcast use group_to_multiset_ensures;

    if items.len() == 0 {
        items
    } else {
        let x = items.last();
        let rest = lemma_orderable(items.drop_last(), rank);
        let at = lemma_place(rest, rank, x, 0);
        let sorted = rest.insert(at, x);
        assert(items =~= items.drop_last().push(x));
        to_multiset_insert(rest, at, x);
        assert(sorted.to_multiset() =~= items.to_multiset());
        let leq = ranked_by(rank);
        assert forall|i: int, j: int| 0 <= i < j < sorted.len() implies #[trigger] leq(
            sorted[i],
            sorted[j],
        ) by {
            if j == at {
                assert(sorted[i] == rest[i]);
            } else if i == at {
                lemma_lex_connected(rank(x), rank(rest[at]));
                if at < j - 1 {
                    assert(leq(rest[at], rest[j - 1]));
                    lemma_lex_transitive(rank(x), rank(rest[at]), rank(rest[j - 1]));
                }
            } else {
                let a = if i < at {
                    i
                } else {
                    i - 1
                };
                let b = if j < at {
                    j
                } else {
                    j - 1
                };
                assert(sorted[i] == rest[a] && sorted[j] == rest[b]);
                assert(leq(rest[a], rest[b]));
            }
        }
        sorted
    }
}

// Spec: CARDS-1, a card file's cards are those it lists.
// Why: arranging a list keeps its items.
pub proof fn lemma_arranged<A>(items: Seq<A>, rank: spec_fn(A) -> Seq<int>)
    ensures
        in_order(items, ranked_by(rank)).to_multiset() == items.to_multiset(),
        sorted_by(in_order(items, ranked_by(rank)), ranked_by(rank)),
{
    let sorted = lemma_orderable(items, rank);
    let leq = ranked_by(rank);
    assert(sorted_by(sorted, leq) && sorted.to_multiset() == items.to_multiset());
}

// Spec: CARDS-2, the same items in the same order.
// Why: a list in order is the arrangement the chapter means.
pub proof fn lemma_in_order<A>(items: Seq<A>, rank: spec_fn(A) -> Seq<int>, sorted: Seq<A>)
    requires
        sorted_by(sorted, ranked_by(rank)),
        sorted.to_multiset() == items.to_multiset(),
        forall|x: A, y: A|
            items.contains(x) && items.contains(y) && #[trigger] rank(x) == #[trigger] rank(y) ==> x
                == y,
    ensures
        in_order(items, ranked_by(rank)) == sorted,
{
    let leq = ranked_by(rank);
    let chosen = in_order(items, leq);
    assert(sorted_by(chosen, leq) && chosen.to_multiset() == items.to_multiset());
    assert forall|x: A| #[trigger] leq(x, x) by {
        lemma_lex_connected(rank(x), rank(x));
    }
    assert forall|x: A, y: A|
        sorted.contains(x) && sorted.contains(y) && #[trigger] leq(x, y) && #[trigger] leq(
            y,
            x,
        ) implies x == y by {
        lemma_lex_antisymmetric(rank(x), rank(y));
        lemma_same_members(sorted, items, x);
        lemma_same_members(sorted, items, y);
    }
    lemma_sorted_same(sorted, chosen, leq);
}

// Spec: CARDS-2, the same items in the same order.
// Why: lists with the same items hold the same ones.
pub proof fn lemma_same_members<A>(a: Seq<A>, b: Seq<A>, x: A)
    requires
        a.to_multiset() == b.to_multiset(),
        a.contains(x),
    ensures
        b.contains(x),
{
    lemma_contains_count(a, x);
    lemma_contains_count(b, x);
}

// Spec: CARDS-2, the same items in the same order.
// Why: the program collects the items one at a time.
pub proof fn lemma_push_multiset<A>(items: Seq<A>, x: A)
    ensures
        items.push(x).to_multiset() == items.to_multiset().insert(x),
{
    broadcast use group_to_multiset_ensures;

}

// Spec: CARDS-1, an ability's cost taps or sacrifices.
// Why: the program watches for either as it reads the items.
pub proof fn lemma_contains_push<A>(items: Seq<A>, x: A, y: A)
    ensures
        items.push(x).contains(y) <==> items.contains(y) || x == y,
{
    assert(items.push(x)[items.len() as int] == x);
    if items.contains(y) {
        let i = choose|i: int| 0 <= i < items.len() && items[i] == y;
        assert(items.push(x)[i] == y);
    }
}

// Spec: CARDS-1, every item of a list is read.
// Why: what the program read is what the whole list reads as.
pub proof fn lemma_all_read<T>(list: Seq<Toml>, read: spec_fn(Toml) -> Option<T>, seen: Seq<T>)
    requires
        seen.len() == list.len(),
        forall|i: int| 0 <= i < list.len() ==> read(#[trigger] list[i]) == Some(seen[i]),
    ensures
        all_read(list, read) == Some(seen),
{
    assert(all_read(list, read)->0 =~= seen);
}

// ---- Cost items and abilities come in one order. ----

// Spec: CARDS-2, cost items are put in order.
// Why: each colour's run adds its letters and no others.
proof fn lemma_run_count(n: nat, colour: int, k: int)
    ensures
        Seq::new(n, |i: int| colour).to_multiset().count(k) == if colour == k {
            n
        } else {
            0
        },
    decreases n,
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    let run = Seq::new(n, |i: int| colour);
    if n == 0 {
        assert(run.to_multiset().len() == 0);
    } else {
        lemma_run_count((n - 1) as nat, colour, k);
        assert(run =~= Seq::new((n - 1) as nat, |i: int| colour).push(colour));
    }
}

// Spec: CARDS-2, cost items are put in order.
// Why: an amount's letters say how many there are of each colour.
proof fn lemma_letters_count(m: Five<nat>, k: int)
    requires
        0 <= k < 5,
    ensures
        letters(m).to_multiset().count(k) == m.at(k),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let w = Seq::new(m.w, |i: int| 0int);
    let u = Seq::new(m.u, |i: int| 1int);
    let b = Seq::new(m.b, |i: int| 2int);
    let r = Seq::new(m.r, |i: int| 3int);
    let g = Seq::new(m.g, |i: int| 4int);
    lemma_run_count(m.w, 0, k);
    lemma_run_count(m.u, 1, k);
    lemma_run_count(m.b, 2, k);
    lemma_run_count(m.r, 3, k);
    lemma_run_count(m.g, 4, k);
    lemma_run_count(1, -1, k);
    assert(seq![-1int] =~= Seq::new(1, |i: int| -1int));
    lemma_multiset_commutative(w, u);
    lemma_multiset_commutative(w + u, b);
    lemma_multiset_commutative(w + u + b, r);
    lemma_multiset_commutative(w + u + b + r, g);
    lemma_multiset_commutative(w + u + b + r + g, seq![-1int]);
}

// Spec: CARDS-2, cost items are put in order.
// Why: no amount's letters begin another's.
proof fn lemma_letters_apart(a: Five<nat>, b: Five<nat>, x: Seq<int>, y: Seq<int>)
    requires
        letters(a) + x == letters(b) + y,
    ensures
        a == b,
        x == y,
{
    let p = letters(a);
    let q = letters(b);
    assert(p[p.len() - 1] == -1 && forall|i: int| 0 <= i < p.len() - 1 ==> p[i] >= 0);
    assert(q[q.len() - 1] == -1 && forall|i: int| 0 <= i < q.len() - 1 ==> q[i] >= 0);
    assert(p.len() == q.len()) by {
        if p.len() < q.len() {
            assert((p + x)[p.len() - 1] == -1);
            assert((q + y)[p.len() - 1] == q[p.len() - 1]);
        }
        if q.len() < p.len() {
            assert((q + y)[q.len() - 1] == -1);
            assert((p + x)[q.len() - 1] == p[q.len() - 1]);
        }
    }
    assert(p =~= (p + x).take(p.len() as int));
    assert(q =~= (q + y).take(q.len() as int));
    assert(x =~= (p + x).skip(p.len() as int));
    assert(y =~= (q + y).skip(q.len() as int));
    lemma_letters_count(a, 0);
    lemma_letters_count(a, 1);
    lemma_letters_count(a, 2);
    lemma_letters_count(a, 3);
    lemma_letters_count(a, 4);
    lemma_letters_count(b, 0);
    lemma_letters_count(b, 1);
    lemma_letters_count(b, 2);
    lemma_letters_count(b, 3);
    lemma_letters_count(b, 4);
}

// Spec: CARDS-2, cost items are put in order.
// Why: no cost item's key begins another's.
proof fn lemma_part_apart(a: Part, b: Part, x: Seq<int>, y: Seq<int>)
    requires
        part_key(a) + x == part_key(b) + y,
    ensures
        a == b,
        x == y,
{
    let p = part_key(a) + x;
    let q = part_key(b) + y;
    assert(p[0] == q[0]);
    match (a, b) {
        (Part::Mana(m), Part::Mana(n)) => {
            assert(p[1] == q[1]);
            assert(p.skip(2) =~= letters(m.pips) + x);
            assert(q.skip(2) =~= letters(n.pips) + y);
            lemma_letters_apart(m.pips, n.pips, x, y);
        },
        _ => {
            assert(x =~= p.skip(part_key(a).len() as int));
            assert(y =~= q.skip(part_key(b).len() as int));
        },
    }
}

// Spec: CARDS-2, abilities are put in order.
// Why: no cost's key begins another's.
proof fn lemma_cost_apart(a: Seq<Part>, b: Seq<Part>, x: Seq<int>, y: Seq<int>)
    requires
        cost_key(a) + x == cost_key(b) + y,
    ensures
        a == b,
        x == y,
    decreases a.len(),
{
    let p = cost_key(a) + x;
    let q = cost_key(b) + y;
    assert(p[0] == q[0]);
    assert(a.len() == 0 <==> p[0] == -1);
    assert(b.len() == 0 <==> q[0] == -1);
    if a.len() == 0 {
        assert(a =~= b);
        assert(x =~= p.skip(1));
        assert(y =~= q.skip(1));
    } else {
        let s = cost_key(a.drop_first()) + x;
        let t = cost_key(b.drop_first()) + y;
        assert(p =~= part_key(a[0]) + s);
        assert(q =~= part_key(b[0]) + t);
        lemma_part_apart(a[0], b[0], s, t);
        lemma_cost_apart(a.drop_first(), b.drop_first(), x, y);
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    }
}

// Spec: CARDS-2, cost items are put in order.
// Why: two cost items with one key are one.
pub proof fn lemma_part_order()
    ensures
        forall|a: Part, b: Part| #[trigger] part_key(a) == #[trigger] part_key(b) ==> a == b,
{
    assert forall|a: Part, b: Part| #[trigger] part_key(a) == #[trigger] part_key(b) implies a
        == b by {
        lemma_part_apart(a, b, Seq::empty(), Seq::empty());
    }
}

// Spec: CARDS-2, abilities are put in order.
// Why: an effect's key ends itself, so what follows it is told apart.
proof fn lemma_effect_apart(a: Effect, b: Effect, x: Seq<int>, y: Seq<int>)
    requires
        effect_key(a) + x == effect_key(b) + y,
    ensures
        a == b,
        x == y,
{
    let p = effect_key(a) + x;
    let q = effect_key(b) + y;
    assert(p[0] == q[0]);
    match (a, b) {
        (Effect::AddMana(m), Effect::AddMana(n)) => {
            assert(p.skip(1) =~= letters(m) + x);
            assert(q.skip(1) =~= letters(n) + y);
            lemma_letters_apart(m, n, x, y);
        },
        _ => {
            assert(p[1] == q[1]);
            if effect_key(a).len() > 2 {
                assert(p[2] == q[2]);
            }
            if effect_key(a).len() > 3 {
                assert(p[3] == q[3]);
            }
            assert(a == b);
            assert(x =~= p.skip(effect_key(a).len() as int));
            assert(y =~= q.skip(effect_key(b).len() as int));
        },
    }
}

// Spec: CARDS-2, abilities are put in order.
// Why: two lists with one key are one.
proof fn lemma_effects_apart(a: Seq<Effect>, b: Seq<Effect>)
    requires
        effects_key(a) == effects_key(b),
    ensures
        a == b,
    decreases a.len(),
{
    let p = effects_key(a);
    let q = effects_key(b);
    assert(p[0] == q[0]);
    assert(a.len() == 0 <==> p[0] == -1);
    assert(b.len() == 0 <==> q[0] == -1);
    if a.len() > 0 && b.len() > 0 {
        lemma_effect_apart(a[0], b[0], effects_key(a.drop_first()), effects_key(b.drop_first()));
        lemma_effects_apart(a.drop_first(), b.drop_first());
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    } else {
        assert(a =~= b);
    }
}

// Spec: CARDS-2, abilities are put in order.
// Why: two abilities with one key are one.
pub proof fn lemma_ability_order()
    ensures
        forall|a: Ability, b: Ability|
            #[trigger] ability_key(a) == #[trigger] ability_key(b) ==> a == b,
{
    assert forall|a: Ability, b: Ability|
        #[trigger] ability_key(a) == #[trigger] ability_key(b) implies a == b by {
        lemma_cost_apart(a.cost, b.cost, effects_key(a.effects), effects_key(b.effects));
        lemma_effects_apart(a.effects, b.effects);
    }
}

// ---- Cards: names apart. ----

// Spec: CARDS-1, no two cards share a name.
// Why: a name met again refuses the file.
pub proof fn lemma_name_twice(
    list: Seq<Toml>,
    read: spec_fn(Toml) -> Option<Face>,
    k: int,
    i: int,
    card: Face,
)
    requires
        0 <= k < i < list.len(),
        read(list[k]) matches Some(earlier) && earlier.name == card.name,
        read(list[i]) == Some(card),
    ensures
        all_read(list, read) matches Some(seen) ==> !seen.map_values(
            |c: Face| c.name,
        ).no_duplicates(),
{
    if let Some(seen) = all_read(list, read) {
        let names = seen.map_values(|c: Face| c.name);
        assert(names[k] == names[i]);
    }
}

// Spec: CARDS-1, no two cards share a name.
// Why: a card with a new name keeps the names apart.
pub proof fn lemma_new_name(sorted: Seq<Face>, seen: Seq<Face>, card: Face)
    requires
        sorted.to_multiset() == seen.to_multiset(),
        seen.map_values(|c: Face| c.name).no_duplicates(),
        forall|k: int| 0 <= k < sorted.len() ==> (#[trigger] sorted[k]).name != card.name,
    ensures
        seen.push(card).map_values(|c: Face| c.name).no_duplicates(),
{
    let names = seen.map_values(|c: Face| c.name);
    assert forall|i: int| 0 <= i < seen.len() implies (#[trigger] seen[i]).name != card.name by {
        assert(seen.contains(seen[i]));
        lemma_same_members(seen, sorted, seen[i]);
    }
    assert(seen.push(card).map_values(|c: Face| c.name) =~= names.push(card.name));
}

// Spec: CARDS-2, the same cards in the same order.
// Why: only one list of cards with different names is in card order.
pub proof fn lemma_in_cards(seen: Seq<Face>, sorted: Seq<Face>)
    requires
        seen.map_values(|c: Face| c.name).no_duplicates(),
        sorted_by(sorted, ranked_by(|c: Face| card_key(c))),
        sorted.to_multiset() == seen.to_multiset(),
    ensures
        in_order(seen, before()) == sorted,
{
    let rank = |c: Face| card_key(c);
    assert forall|x: Face, y: Face|
        seen.contains(x) && seen.contains(y) && #[trigger] rank(x) == #[trigger] rank(y) implies x
        == y by {
        let letters = |letter: char| letter as int;
        assert(card_key(x).skip(21) =~= x.name.map_values(letters));
        assert(card_key(y).skip(21) =~= y.name.map_values(letters));
        assert(x.name =~= y.name) by {
            assert(x.name.map_values(letters).len() == y.name.map_values(letters).len());
            assert forall|i: int| 0 <= i < x.name.len() implies x.name[i] == y.name[i] by {
                assert(x.name.map_values(letters)[i] == y.name.map_values(letters)[i]);
            }
        }
        let i = choose|i: int| 0 <= i < seen.len() && seen[i] == x;
        let j = choose|j: int| 0 <= j < seen.len() && seen[j] == y;
        let names = seen.map_values(|c: Face| c.name);
        assert(names[i] == names[j]);
    }
    lemma_in_order(seen, rank, sorted);
    assert(ranked_by(rank) =~= before());
}

// ---- The keys the program sorts by. ----

fn push_letters(key: &mut Vec<i128>, m: crate::load::Cost)
    requires
        m@.total() <= MOST_COST,
    ensures
        ints(final(key)@) == ints(old(key)@) + letters(m@.pips),
{
    let ghost start = ints(key@);
    let pips = [m.pips.w, m.pips.u, m.pips.b, m.pips.r, m.pips.g];
    let ghost mut done = Seq::<int>::empty();
    let mut k: usize = 0;
    while k < 5
        invariant
            k <= 5,
            pips@ == seq![m.pips.w, m.pips.u, m.pips.b, m.pips.r, m.pips.g],
            ints(key@) == start + done,
            done == if k == 0 {
                Seq::empty()
            } else if k == 1 {
                Seq::new(m@.pips.w, |i: int| 0int)
            } else if k == 2 {
                Seq::new(m@.pips.w, |i: int| 0int) + Seq::new(m@.pips.u, |i: int| 1int)
            } else if k == 3 {
                Seq::new(m@.pips.w, |i: int| 0int) + Seq::new(m@.pips.u, |i: int| 1int) + Seq::new(
                    m@.pips.b,
                    |i: int| 2int,
                )
            } else if k == 4 {
                Seq::new(m@.pips.w, |i: int| 0int) + Seq::new(m@.pips.u, |i: int| 1int) + Seq::new(
                    m@.pips.b,
                    |i: int| 2int,
                ) + Seq::new(m@.pips.r, |i: int| 3int)
            } else {
                Seq::new(m@.pips.w, |i: int| 0int) + Seq::new(m@.pips.u, |i: int| 1int) + Seq::new(
                    m@.pips.b,
                    |i: int| 2int,
                ) + Seq::new(m@.pips.r, |i: int| 3int) + Seq::new(m@.pips.g, |i: int| 4int)
            },
        decreases 5 - k,
    {
        let ghost before = done;
        let mut i = 0;
        while i < pips[k]
            invariant
                k < 5,
                i <= pips@[k as int],
                ints(key@) == start + before + Seq::new(i as nat, |j: int| k as int),
            decreases pips@[k as int] - i,
        {
            let ghost held = key@;
            key.push(k as i128);
            assert(ints(key@) =~= ints(held).push(k as int));
            i += 1;
            assert(Seq::new(i as nat, |j: int| k as int) =~= Seq::new(
                (i - 1) as nat,
                |j: int| k as int,
            ).push(k as int));
        }
        proof {
            done = before + Seq::new(pips@[k as int] as nat, |j: int| k as int);
            assert(ints(key@) =~= start + done);
            if k == 0 {
                assert(done =~= Seq::new(m@.pips.w, |i: int| 0int));
            }
        }
        k += 1;
    }
    let ghost held = key@;
    key.push(-1);
    assert(ints(key@) =~= ints(held).push(-1int));
    assert(ints(key@) =~= start + letters(m@.pips));
}

fn push(key: &mut Vec<i128>, x: i128)
    ensures
        ints(final(key)@) == ints(old(key)@).push(x as int),
{
    key.push(x);
    assert(ints(key@) =~= ints(old(key)@).push(x as int));
}

fn push_part(key: &mut Vec<i128>, part: &Item)
    requires
        *part matches Item::Mana(cost) ==> cost@.total() <= MOST_COST,
    ensures
        ints(final(key)@) == ints(old(key)@) + part_key(part@),
{
    let ghost start = ints(key@);
    match part {
        Item::Mana(cost) => {
            push(key, 0);
            push(key, cost.generic as i128);
            push_letters(key, *cost);
        },
        Item::Tap => push(key, 1),
        Item::Sacrifice => push(key, 2),
    }
    assert(ints(key@) =~= start + part_key(part@));
}

pub fn part_key_of(part: &Item) -> (key: Vec<i128>)
    requires
        *part matches Item::Mana(cost) ==> cost@.total() <= MOST_COST,
    ensures
        ints(key@) == part_key(part@),
{
    let mut key = Vec::new();
    assert(ints(key@) =~= Seq::empty());
    push_part(&mut key, part);
    assert(ints(key@) =~= part_key(part@));
    key
}

// Spec: CARDS-2, abilities are put in order.
// Why: a cost's key is its items' keys, one after another.
proof fn lemma_cost_key_push(cost: Seq<Part>, part: Part)
    ensures
        cost_key(cost.push(part)) == cost_key(cost).drop_last() + part_key(part) + seq![-1int],
        cost_key(cost).len() > 0,
        cost_key(cost).last() == -1,
    decreases cost.len(),
{
    reveal_with_fuel(cost_key, 2);
    if cost.len() == 0 {
        assert(cost.push(part).drop_first() =~= Seq::empty());
        assert(cost_key(cost.push(part)) =~= cost_key(cost).drop_last() + part_key(part) + seq![
            -1int,
        ]);
    } else {
        lemma_cost_key_push(cost.drop_first(), part);
        assert(cost.push(part).drop_first() =~= cost.drop_first().push(part));
        assert(cost_key(cost.push(part)) =~= cost_key(cost).drop_last() + part_key(part) + seq![
            -1int,
        ]);
    }
}

fn push_effect_key(key: &mut Vec<i128>, effect: crate::load::Deed)
    requires
        effect.small(),
    ensures
        ints(final(key)@) == ints(old(key)@) + effect_key(effect@),
{
    match effect {
        crate::load::Deed::AddMana(mana) => {
            push(key, 0);
            push_letters(key, crate::load::Cost { generic: 0, pips: mana });
        },
        crate::load::Deed::Damage(n) => {
            push(key, 1);
            push(key, n as i128);
        },
        crate::load::Deed::Grant(g) => {
            push(key, 3);
            push(key, match g {
                Grant::FirstStrike => 0,
                Grant::Trample => 1,
                Grant::Indestructible => 2,
                Grant::Hexproof => 3,
                Grant::Deathtouch => 4,
                Grant::Lifelink => 5,
                Grant::Vigilance => 6,
            });
        },
        crate::load::Deed::Pump(p, t) => {
            push(key, 2);
            push(key, p as i128);
            push(key, t as i128);
        },
        crate::load::Deed::Destroy(nonblack, nonartifact, limit) => {
            push(key, 4);
            push(key, if nonblack { 1 } else { 0 });
            push(key, if nonartifact { 1 } else { 0 });
            push(
                key,
                match limit {
                    Some(n) => n as i128,
                    None => -1,
                },
            );
        },
    }
    assert(ints(key@) =~= ints(old(key)@) + effect_key(effect@));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub fn ability_key_of(skill: &Skill) -> (key: Vec<i128>)
    requires
        crate::load::skill_limited(*skill),
    ensures
        ints(key@) == ability_key(skill@),
{
    let ghost cost = skill@.cost;
    let mut key: Vec<i128> = Vec::new();
    let mut i = 0;
    assert(cost.take(0) =~= Seq::empty());
    assert(ints(key@) =~= cost_key(cost.take(0)).drop_last());
    while i < skill.cost.len()
        invariant
            i <= skill.cost@.len(),
            cost == skill@.cost,
            crate::load::skill_limited(*skill),
            ints(key@) == cost_key(cost.take(i as int)).drop_last(),
        decreases skill.cost@.len() - i,
    {
        assert(skill.cost@[i as int] matches Item::Mana(c) ==> c@.total() <= MOST_COST);
        assert(cost[i as int] == skill.cost@[i as int]@);
        push_part(&mut key, &skill.cost[i]);
        proof {
            lemma_cost_key_push(cost.take(i as int), cost[i as int]);
            assert(cost.take(i + 1) =~= cost.take(i as int).push(cost[i as int]));
            assert(ints(key@) =~= cost_key(cost.take(i + 1)).drop_last());
        }
        i += 1;
    }
    proof {
        lemma_cost_key_push(cost, Part::Tap);
        assert(cost.take(i as int) =~= cost);
    }
    push(&mut key, -1);
    assert(ints(key@) =~= cost_key(cost));
    let ghost all = deeds(skill.effects@);
    let ghost before = ints(key@);
    let mut e = 0;
    proof {
        assert(all.skip(0) =~= all);
    }
    while e < skill.effects.len()
        invariant
            e <= skill.effects@.len() <= MOST_PARTS,
            all == deeds(skill.effects@),
            forall|j: int|
                0 <= j < skill.effects@.len() ==> (#[trigger] skill.effects@[j]).small(),
            ints(key@) + effects_key(all.skip(e as int)) == before + effects_key(all),
        decreases skill.effects@.len() - e,
    {
        let ghost held = ints(key@);
        push_effect_key(&mut key, skill.effects[e]);
        proof {
            let rest = all.skip(e as int);
            assert(rest[0] == skill.effects@[e as int]@);
            assert(rest.drop_first() =~= all.skip(e + 1));
            assert(ints(key@) + effects_key(all.skip(e + 1)) =~= held + effects_key(rest));
        }
        e += 1;
    }
    let ghost held = ints(key@);
    push(&mut key, -1);
    proof {
        assert(all.skip(e as int) =~= Seq::empty());
        assert(ints(key@) =~= held + effects_key(all.skip(e as int)));
    }
    assert(ints(key@) =~= ability_key(skill@));
    key
}

/// `made` with the colours the effects add.
fn also_made(made: Five<bool>, effects: &[crate::load::Deed]) -> (all: Five<bool>)
    ensures
        forall|k: int|
            0 <= k < 5 ==> #[trigger] all.at(k) == (made.at(k) || makes(deeds(effects@), k)),
{
    let mut all = made;
    let ghost listed = deeds(effects@);
    let mut j = 0;
    while j < effects.len()
        invariant
            j <= effects@.len(),
            listed == deeds(effects@),
            forall|k: int|
                0 <= k < 5 ==> #[trigger] all.at(k) == (made.at(k) || makes(listed.take(j as int), k)),
        decreases effects@.len() - j,
    {
        let ghost before = all;
        if let crate::load::Deed::AddMana(m) = effects[j] {
            all = Five {
                w: all.w || m.w > 0,
                u: all.u || m.u > 0,
                b: all.b || m.b > 0,
                r: all.r || m.r > 0,
                g: all.g || m.g > 0,
            };
        }
        assert forall|k: int| 0 <= k < 5 implies #[trigger] all.at(k) == (made.at(k) || makes(
            listed.take(j + 1),
            k,
        )) by {
            let now = listed[j as int] matches Effect::AddMana(m) && m.at(k) > 0;
            assert(before.at(k) == before.at(k));
            assert(listed[j as int] == effects@[j as int]@);
            assert(all.at(k) == (before.at(k) || now));
            lemma_makes_push(listed.take(j as int), listed[j as int], k);
            assert(listed.take(j + 1) =~= listed.take(j as int).push(listed[j as int]));
        }
        j += 1;
    }
    assert(listed.take(j as int) =~= listed);
    all
}

// Spec: CARDS-2, what a card can make orders it.
// Why: a list makes what one effect more of it does.
proof fn lemma_makes_push(effects: Seq<Effect>, e: Effect, k: int)
    ensures
        makes(effects.push(e), k) == (makes(effects, k) || (e matches Effect::AddMana(m) && m.at(k)
            > 0)),
{
    let all = effects.push(e);
    assert(all[effects.len() as int] == e);
    if makes(effects, k) {
        let j = choose|j: int|
            0 <= j < effects.len() && (#[trigger] effects[j] matches Effect::AddMana(m) && m.at(k)
                > 0);
        assert(all[j] == effects[j]);
    }
    if makes(all, k) {
        let j = choose|j: int|
            0 <= j < all.len() && (#[trigger] all[j] matches Effect::AddMana(m) && m.at(k) > 0);
        if j < effects.len() {
            assert(effects[j] == all[j]);
        }
    }
}

/// Whether some ability or the effect of the card adds mana of each colour.
pub fn made_by(card: &Card) -> (made: Five<bool>)
    ensures
        forall|k: int| 0 <= k < 5 ==> #[trigger] made.at(k) == can_make(card@, k),
{
    let mut made = Five { w: false, u: false, b: false, r: false, g: false };
    let mut i = 0;
    while i < card.abilities.len()
        invariant
            i <= card.abilities@.len(),
            forall|k: int|
                0 <= k < 5 ==> (#[trigger] made.at(k) <==> exists|j: int|
                    0 <= j < i && makes(#[trigger] card@.abilities[j].effects, k)),
        decreases card.abilities@.len() - i,
    {
        assert(card@.abilities[i as int] == card.abilities@[i as int]@);
        let ghost had = made;
        made = also_made(made, card.abilities[i].effects.as_slice());
        assert forall|k: int| 0 <= k < 5 implies (#[trigger] made.at(k) <==> exists|j: int|
            0 <= j < i + 1 && makes(#[trigger] card@.abilities[j].effects, k)) by {
            assert(made.at(k) == (had.at(k) || makes(card@.abilities[i as int].effects, k)));
            if had.at(k) {
                let j = choose|j: int|
                    0 <= j < i && makes(#[trigger] card@.abilities[j].effects, k);
                assert(makes(card@.abilities[j].effects, k));
            }
        }
        i += 1;
    }
    assert(card@.abilities.len() == i);
    made = also_made(made, card.effects.as_slice());
    made
}

pub fn card_key_of(card: &Card) -> (key: Vec<i128>)
    requires
        crate::load::card_limited(*card),
    ensures
        ints(key@) == card_key(card@),
{
    let made = made_by(card);
    assert(made.at(0) == can_make(card@, 0) && made.at(1) == can_make(card@, 1));
    assert(made.at(2) == can_make(card@, 2) && made.at(3) == can_make(card@, 3));
    assert(made.at(4) == can_make(card@, 4));
    let cost = card.cost;
    let p = cost.pips;
    let total = cost.generic + p.w + p.u + p.b + p.r + p.g;
    let colours = (made.w as i128) + (made.u as i128) + (made.b as i128) + (made.r as i128) + (
    made.g as i128);
    let kind: i128 = match card.kind {
        Kind::Land => 0,
        Kind::Creature => 1,
        Kind::Instant => 2,
    };
    let c = card.colors;
    let mut key: Vec<i128> = vec![
        -(total as i128),
        -(card.power as i128),
        -(card.toughness as i128),
        colours,
        kind,
        cost.generic as i128,
        p.w as i128,
        p.u as i128,
        p.b as i128,
        p.r as i128,
        p.g as i128,
        made.w as i128,
        made.u as i128,
        made.b as i128,
        made.r as i128,
        made.g as i128,
        c.w as i128,
        c.u as i128,
        c.b as i128,
        c.r as i128,
        c.g as i128,
    ];
    let ghost head = card_key(card@).take(21);
    assert(ints(key@) =~= head);
    let mut i = 0;
    while i < card.name.len()
        invariant
            i <= card.name@.len(),
            head == card_key(card@).take(21),
            ints(key@) == head + card.name@.take(i as int).map_values(|letter: char| letter as int),
        decreases card.name@.len() - i,
    {
        push(&mut key, card.name[i] as u32 as i128);
        assert(card.name@.take(i + 1) =~= card.name@.take(i as int).push(card.name@[i as int]));
        assert(ints(key@) =~= head + card.name@.take(i + 1).map_values(
            |letter: char| letter as int,
        ));
        i += 1;
    }
    assert(card.name@.take(i as int) =~= card.name@);
    assert(ints(key@) =~= card_key(card@));
    key
}

} // verus!
