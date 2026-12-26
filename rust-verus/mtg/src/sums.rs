//! Facts about how many there are in all.

#[cfg(verus_only)]
use crate::rules::total;
use vstd::prelude::*;

verus! {

// Spec: SAFE-1, no count goes wrong.
// Why: changing one count changes the total by as much.
pub proof fn lemma_total_update(v: Seq<nat>, i: int, x: nat)
    requires
        0 <= i < v.len(),
    ensures
        total(v.update(i, x)) + v[i] == total(v) + x,
    decreases v.len(),
{
    if i == v.len() - 1 {
        assert(v.update(i, x).drop_last() =~= v.drop_last());
    } else {
        assert(v.update(i, x).drop_last() =~= v.drop_last().update(i, x));
        lemma_total_update(v.drop_last(), i, x);
    }
}

// Spec: SAFE-1, no count goes wrong.
// Why: a part is no more than the whole.
pub proof fn lemma_total_le(a: Seq<nat>, b: Seq<nat>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] <= b[i],
    ensures
        total(a) <= total(b),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a[a.len() - 1] <= b[a.len() - 1]);
        assert forall|i: int| 0 <= i < a.len() - 1 implies #[trigger] a.drop_last()[i]
            <= b.drop_last()[i] by {
            assert(a[i] <= b[i]);
        }
        lemma_total_le(a.drop_last(), b.drop_last());
    }
}

// Spec: SAFE-1, no count goes wrong.
// Why: totals of sums are sums of totals.
pub proof fn lemma_total_add(a: Seq<nat>, b: Seq<nat>, c: Seq<nat>)
    requires
        a.len() == c.len(),
        b.len() == c.len(),
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] == a[i] + b[i],
    ensures
        total(c) == total(a) + total(b),
    decreases c.len(),
{
    if c.len() > 0 {
        assert(c[c.len() - 1] == a[c.len() - 1] + b[c.len() - 1]);
        assert forall|i: int| 0 <= i < c.len() - 1 implies #[trigger] c.drop_last()[i]
            == a.drop_last()[i] + b.drop_last()[i] by {
            assert(c[i] == a[i] + b[i]);
        }
        lemma_total_add(a.drop_last(), b.drop_last(), c.drop_last());
    }
}

// Spec: SAFE-1, no count goes wrong.
// Why: nothing adds up to nothing.
pub proof fn lemma_total_zero(v: Seq<nat>)
    requires
        forall|i: int| 0 <= i < v.len() ==> #[trigger] v[i] == 0,
    ensures
        total(v) == 0,
    decreases v.len(),
{
    if v.len() > 0 {
        assert(v[v.len() - 1] == 0);
        assert forall|i: int| 0 <= i < v.len() - 1 implies #[trigger] v.drop_last()[i] == 0 by {
            assert(v[i] == 0);
        }
        lemma_total_zero(v.drop_last());
    }
}

// Spec: SAFE-1, no count goes wrong.
// Why: a total above nothing has something in it.
pub proof fn lemma_total_positive(v: Seq<nat>) -> (i: int)
    requires
        total(v) > 0,
    ensures
        0 <= i < v.len(),
        v[i] > 0,
    decreases v.len(),
{
    if v.last() > 0 {
        v.len() - 1
    } else {
        lemma_total_positive(v.drop_last())
    }
}

// Spec: SAFE-1, no count goes wrong.
// Why: one count is no more than all of them.
pub proof fn lemma_total_has(v: Seq<nat>, i: int)
    requires
        0 <= i < v.len(),
    ensures
        v[i] <= total(v),
    decreases v.len(),
{
    if i < v.len() - 1 {
        lemma_total_has(v.drop_last(), i);
    }
}

// Spec: SAFE-1, no count goes wrong.
// Why: a sum so far is no more than the sum of all.
pub proof fn lemma_total_take(v: Seq<nat>, k: int)
    requires
        0 <= k <= v.len(),
    ensures
        total(v.take(k)) <= total(v),
    decreases v.len() - k,
{
    if k < v.len() {
        lemma_total_take(v, k + 1);
        assert(v.take(k + 1).drop_last() =~= v.take(k));
    } else {
        assert(v.take(k) =~= v);
    }
}

} // verus!
