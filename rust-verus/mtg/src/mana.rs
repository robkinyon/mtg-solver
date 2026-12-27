//! Paying from the pool and from the available mana abilities.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use crate::greedy::lemma_first;
#[cfg(verus_only)]
use crate::legality::lemma_first_some;
use vstd::prelude::*;

verus! {

/// A witness for the rules' permission to cast, independent of the strategy.
pub open spec fn spending(pool: Five<nat>, cost: ManaCost) -> Five<nat> {
    let w = smaller((pool.w - cost.pips.w) as nat, cost.generic);
    let u = smaller((pool.u - cost.pips.u) as nat, (cost.generic - w) as nat);
    let b = smaller((pool.b - cost.pips.b) as nat, (cost.generic - w - u) as nat);
    let r = smaller((pool.r - cost.pips.r) as nat, (cost.generic - w - u - b) as nat);
    let g = smaller((pool.g - cost.pips.g) as nat, (cost.generic - w - u - b - r) as nat);
    Five {
        w: cost.pips.w + w,
        u: cost.pips.u + u,
        b: cost.pips.b + b,
        r: cost.pips.r + r,
        g: cost.pips.g + g,
    }
}


// Spec: PLAY-1, only legal moves are made.
// Why: each generic unit comes out of a colour still available.
proof fn lemma_extra(from: Seq<Seq<Five<nat>>>, free: Five<nat>, n: nat, later: ManaCost)
    ensures
        ({
            let spent = spend_generic(from, free, n, later);
            &&& mana_total(spent) <= n
            &&& forall|i: int| 0 <= i < 5 ==> #[trigger] spent.at(i) <= free.at(i)
        }),
    decreases n,
{
    if n > 0 {
        let left = |k: int| five(|i: int| (free.at(i) - one(k).at(i)) as nat);
        let keeps = |k: int| free.at(k) > 0 && payable(from, rest(generic((n - 1) as nat).add(later), left(k)));
        if let Some(k) = first(5, keeps) {
            lemma_first(5, keeps);
            lemma_extra(from, left(k), (n - 1) as nat, later);
            let more = spend_generic(from, left(k), (n - 1) as nat, later);
            assert forall|i: int| 0 <= i < 5 implies #[trigger] more.at(i) + one(k).at(i) <= free.at(i) by {
                assert(more.at(i) <= left(k).at(i));
            }
        }
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: the letters and generic units use disjoint portions of the pool.
pub proof fn lemma_aside(from: Seq<Seq<Five<nat>>>, pool: Five<nat>, cost: ManaCost, later: ManaCost)
    ensures
        ({
            let aside = set_aside(from, pool, cost, later);
            &&& forall|i: int| 0 <= i < 5 ==> #[trigger] aside.at(i) <= pool.at(i)
            &&& mana_total(aside) <= cost.total()
            &&& rest(cost, aside).total() == 0 ==> pays_mana(pool, aside, cost)
        }),
{
    let letters = five(|k: int| smaller(cost.pips.at(k), pool.at(k)));
    let free = five(|k: int| (pool.at(k) - letters.at(k)) as nat);
    let short = ManaCost { generic: 0, pips: rest(cost, letters).pips };
    let aside = set_aside(from, pool, cost, later);
    lemma_extra(from, free, cost.generic, later.add(short));
    let extra = spend_generic(from, free, cost.generic, later.add(short));
    assert forall|i: int| 0 <= i < 5 implies #[trigger] aside.at(i) <= pool.at(i) by {
        assert(extra.at(i) <= free.at(i));
    }
    if rest(cost, aside).total() == 0 {
        assert forall|i: int| 0 <= i < 5 implies cost.pips.at(i) <= #[trigger] aside.at(i) by {
            assert(rest(cost, aside).pips.at(i) == 0);
        }
    }
}


/// Pool amounts combine by colour.
pub open spec fn plus_mana(a: Five<nat>, b: Five<nat>) -> Five<nat> {
    five(|i: int| a.at(i) + b.at(i))
}

/// A smaller demand has no more of any colour and no greater total.
pub open spec fn cheaper(a: ManaCost, b: ManaCost) -> bool {
    &&& a.total() <= b.total()
    &&& forall|i: int| 0 <= i < 5 ==> a.pips.at(i) <= #[trigger] b.pips.at(i)
}

// Spec: MANA-1.3, HOLD-1.1
// Why: matching the letters first leaves precisely the larger of the
// unmatched letters and the shortfall in total mana.
pub proof fn lemma_rest(cost: ManaCost, pool: Five<nat>)
    ensures
        ({
            let d = rest(cost, pool);
            &&& forall|i: int| 0 <= i < 5 ==> {
                let missing = #[trigger] d.pips.at(i);
                &&& missing + pool.at(i) >= cost.pips.at(i)
                &&& missing > 0 ==> missing + pool.at(i) == cost.pips.at(i)
            }
            &&& d.total() + mana_total(pool) >= cost.total()
            &&& d.generic > 0 ==> d.total() + mana_total(pool) == cost.total()
        }),
{
    let d = rest(cost, pool);
    let used = five(|k: int| smaller(cost.pips.at(k), pool.at(k)));
    assert forall|i: int| 0 <= i < 5 implies {
        let missing = #[trigger] d.pips.at(i);
        &&& missing + pool.at(i) >= cost.pips.at(i)
        &&& missing > 0 ==> missing + pool.at(i) == cost.pips.at(i)
    } by {
        assert(used.at(i) == smaller(cost.pips.at(i), pool.at(i)));
        assert(d.pips.at(i) == (cost.pips.at(i) - used.at(i)) as nat);
    }
    assert(mana_total(used) + mana_total(d.pips) == mana_total(cost.pips));
    assert(mana_total(used) <= mana_total(pool));
}

// Spec: MANA-1.3, HOLD-1.1
// Why: a pool used in two parts pays the same as their sum.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_rest_plus(cost: ManaCost, a: Five<nat>, b: Five<nat>)
    ensures
        rest(rest(cost, a), b) == rest(cost, plus_mana(a, b)),
{
    let d = rest(rest(cost, a), b);
    let e = rest(cost, plus_mana(a, b));
    lemma_rest(cost, a);
    lemma_rest(rest(cost, a), b);
    lemma_rest(cost, plus_mana(a, b));
    assert(d.pips =~= e.pips);
    assert forall|i: int| 0 <= i < 5 implies #[trigger] d.pips.at(i) + b.at(i) >= rest(cost, a).pips.at(i) by {}
    assert(mana_total(d.pips) + mana_total(b) >= mana_total(rest(cost, a).pips));
    assert(mana_total(plus_mana(a, b)) == mana_total(a) + mana_total(b));
    assert(d.total() == e.total());
}

// Spec: MANA-1.3, HOLD-1.1
// Why: a source that can pay a larger demand also pays a smaller one.
pub proof fn lemma_rest_less(a: ManaCost, b: ManaCost, pool: Five<nat>)
    requires
        cheaper(a, b),
    ensures
        cheaper(rest(a, pool), rest(b, pool)),
{
    lemma_rest(b, pool);
    let large = rest(b, pool);
    assert forall|i: int| 0 <= i < 5 implies #[trigger] large.pips.at(i) + pool.at(i) >= a.pips.at(i) by {
        assert(a.pips.at(i) <= b.pips.at(i));
    }
    lemma_covers(a, pool, large);
}

// Spec: MANA-1.3, HOLD-1.1
// Why: the same choices of abilities work for any smaller demand.
pub proof fn lemma_cheaper(from: Seq<Seq<Five<nat>>>, a: ManaCost, b: ManaCost)
    requires
        cheaper(a, b),
        payable(from, b),
    ensures
        payable(from, a),
    decreases from.len(),
{
    if from.len() > 0 {
        let tail = from.drop_first();
        if payable(tail, b) {
            lemma_cheaper(tail, a, b);
        } else {
            let j = choose|j: int| 0 <= j < from[0].len() && payable(tail, rest(b, #[trigger] from[0][j]));
            let mana = from[0][j];
            lemma_rest_less(a, b, mana);
            lemma_cheaper(tail, rest(a, mana), rest(b, mana));
        }
    }
}

// Spec: MANA-1.3, HOLD-1.1
// Why: the strategy may leave any unused source alone, including a new one.
pub proof fn lemma_empty(from: Seq<Seq<Five<nat>>>, cost: ManaCost)
    requires
        cost.total() == 0,
    ensures
        payable(from, cost),
    decreases from.len(),
{
    if from.len() > 0 {
        lemma_empty(from.drop_first(), cost);
    }
}

// Spec: MANA-1.3, HOLD-1.1
// Why: adding mana to a pool cannot make an affordable demand unaffordable.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_more(from: Seq<Seq<Five<nat>>>, cost: ManaCost, pool: Five<nat>, extra: Five<nat>)
    requires
        payable(from, rest(cost, pool)),
    ensures
        payable(from, rest(cost, plus_mana(pool, extra))),
{
    let d = rest(cost, pool);
    lemma_rest_plus(cost, pool, extra);
    lemma_rest(d, extra);
    lemma_cheaper(from, rest(d, extra), d);
}

// Spec: MANA-1.3, HOLD-1.1
// Why: when one source is used, its result can be taken from the pool
// before the remaining sources are considered.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_use(from: Seq<Seq<Five<nat>>>, cost: ManaCost, i: int, j: int)
    requires
        0 <= i < from.len(),
        0 <= j < from[i].len(),
        payable(from.update(i, Seq::empty()), rest(cost, from[i][j])),
    ensures
        payable(from, cost),
    decreases i,
{
    let after = from.update(i, Seq::empty());
    let mana = from[i][j];
    if i == 0 {
        assert(after.drop_first() =~= from.drop_first());
    } else {
        let tail = from.drop_first();
        assert(after.drop_first() =~= tail.update(i - 1, Seq::empty()));
        if payable(after.drop_first(), rest(cost, mana)) {
            lemma_use(tail, cost, i - 1, j);
        } else {
            let k = choose|k: int| 0 <= k < after[0].len() && payable(after.drop_first(), rest(
                rest(cost, mana), #[trigger] after[0][k]));
            let first = from[0][k];
            lemma_rest_plus(cost, mana, first);
            lemma_rest_plus(cost, first, mana);
            assert(plus_mana(mana, first) =~= plus_mana(first, mana));
            lemma_use(tail, rest(cost, first), i - 1, j);
        }
    }
}

// Spec: MANA-1.3, HOLD-1.1
// Why: without paying from a source, it can be dropped or included empty.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_skip(from: Seq<Seq<Five<nat>>>, cost: ManaCost, i: int)
    requires
        0 <= i < from.len(),
        from[i].len() == 0,
    ensures
        payable(from, cost) == payable(from.remove(i), cost),
    decreases i,
{
    reveal_with_fuel(payable, 2);
    if i == 0 {
        assert(from.remove(i) =~= from.drop_first());
    } else {
        let tail = from.drop_first();
        let shorter = from.remove(i);
        assert(shorter[0] == from[0]);
        assert(shorter.drop_first() =~= tail.remove(i - 1));
        lemma_skip(tail, cost, i - 1);
        assert forall|j: int| 0 <= j < from[0].len() implies payable(tail, rest(cost, #[trigger] from[0][j]))
            == payable(shorter.drop_first(), rest(cost, from[0][j])) by {
            lemma_skip(tail, rest(cost, from[0][j]), i - 1);
        }
    }
}

// Spec: MANA-1.3, HOLD-1.1
// Why: a unit beyond the coloured letters can pay a generic unit without
// changing the demand on the other sources.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_unused(from: Seq<Seq<Five<nat>>>, free: Five<nat>, n: nat, later: ManaCost, k: int)
    requires
        0 <= k < 5,
        payable(from, rest(generic(n).add(later), free)),
        mana_total(spend_generic(from, free, n, later)) < n,
    ensures
        free.at(k) <= later.pips.at(k) + spend_generic(from, free, n, later).at(k),
    decreases n,
{
    let left = |i: int| five(|j: int| (free.at(j) - one(i).at(j)) as nat);
    let keeps = |i: int| free.at(i) > 0 && payable(from, rest(generic((n - 1) as nat).add(later), left(i)));
    if let Some(i) = first(5, keeps) {
        lemma_first(5, keeps);
        let extra = spend_generic(from, left(i), (n - 1) as nat, later);
        assert(mana_total(spend_generic(from, free, n, later)) == 1 + mana_total(extra));
        lemma_unused(from, left(i), (n - 1) as nat, later, k);
    } else if free.at(k) > later.pips.at(k) {
        let cost = generic(n).add(later);
        let less = generic((n - 1) as nat).add(later);
        lemma_rest(cost, free);
        lemma_rest(less, left(k));
        assert(rest(less, left(k)).pips =~= rest(cost, free).pips);
        assert(rest(less, left(k)) == rest(cost, free));
        lemma_first_some(5, keeps, k);
    }
}

// Spec: MANA-1.3, HOLD-1.1
// Why: one spare unit of a colour can pay one generic unit if the
// remaining sources still pay the balance.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_spare(from: Seq<Seq<Five<nat>>>, free: Five<nat>, n: nat, later: ManaCost)
    requires
        payable(from, rest(generic(n).add(later), free)),
    ensures
        ({
            let spent = spend_generic(from, free, n, later);
            let left = five(|i: int| (free.at(i) - spent.at(i)) as nat);
            payable(from, rest(generic((n - mana_total(spent)) as nat).add(later), left))
        }),
    decreases n,
{
    if n > 0 {
        let left = |k: int| five(|i: int| (free.at(i) - one(k).at(i)) as nat);
        let keeps = |k: int| free.at(k) > 0 && payable(from, rest(generic((n - 1) as nat).add(later), left(k)));
        if let Some(k) = first(5, keeps) {
            lemma_first(5, keeps);
            let more = spend_generic(from, left(k), (n - 1) as nat, later);
            lemma_extra(from, left(k), (n - 1) as nat, later);
            lemma_spare(from, left(k), (n - 1) as nat, later);
            let spent = spend_generic(from, free, n, later);
            assert(mana_total(spent) == 1 + mana_total(more));
            assert(five(|i: int| (free.at(i) - spent.at(i)) as nat) =~=
                five(|i: int| (left(k).at(i) - more.at(i)) as nat));
        }
    }
}

// Spec: MANA-1.3, HOLD-1.1
// Why: matching letters removes the same amounts from the pool and the
// combined demand, so the amount still needed is unchanged.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_letters(cost: ManaCost, later: ManaCost, pool: Five<nat>)
    ensures
        ({
            let letters = five(|k: int| smaller(cost.pips.at(k), pool.at(k)));
            let free = five(|k: int| (pool.at(k) - letters.at(k)) as nat);
            let short = ManaCost { generic: 0, pips: rest(cost, letters).pips };
            &&& rest(generic(cost.generic).add(later.add(short)), free) == rest(cost.add(later), pool)
            &&& mana_total(letters) + mana_total(free) == mana_total(pool)
            &&& mana_total(letters) + mana_total(short.pips) == mana_total(cost.pips)
            &&& forall|i: int| 0 <= i < 5 ==> {
                let missing = #[trigger] short.pips.at(i);
                &&& letters.at(i) + missing == cost.pips.at(i)
                &&& missing > 0 ==> free.at(i) == 0
            }
        }),
{
    let letters = five(|k: int| smaller(cost.pips.at(k), pool.at(k)));
    let free = five(|k: int| (pool.at(k) - letters.at(k)) as nat);
    let short = ManaCost { generic: 0, pips: rest(cost, letters).pips };
    let other = later.add(short);
    lemma_rest(cost, letters);
    lemma_rest(cost.add(later), pool);
    lemma_rest(generic(cost.generic).add(other), free);
    assert(rest(generic(cost.generic).add(other), free).pips =~= rest(cost.add(later), pool).pips) by {
        assert forall|i: int| 0 <= i < 5 implies #[trigger] rest(generic(cost.generic).add(other), free).pips.at(i)
            == rest(cost.add(later), pool).pips.at(i) by {
            assert(letters.at(i) == smaller(cost.pips.at(i), pool.at(i)));
            assert(letters.at(i) + free.at(i) == pool.at(i));
            assert(letters.at(i) + short.pips.at(i) == cost.pips.at(i));
        }
    }
    assert(mana_total(letters) + mana_total(free) == mana_total(pool));
    assert(mana_total(letters) + mana_total(short.pips) == mana_total(cost.pips));
    assert(generic(cost.generic).add(other).total() + mana_total(letters) == cost.add(later).total());
    assert(rest(generic(cost.generic).add(other), free).total() == rest(cost.add(later), pool).total());
    assert(rest(generic(cost.generic).add(other), free) == rest(cost.add(later), pool));
}

// Spec: MANA-1.3, HOLD-1.1
// Why: any mana left is unavailable to the unpaid letters of this cost.
// If generic mana is still needed, all the remainder is needed for later letters.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_separate(first: ManaCost, later: ManaCost, left: Five<nat>)
    requires
        forall|i: int| 0 <= i < 5 && #[trigger] first.pips.at(i) > 0 ==> left.at(i) == 0,
        first.generic > 0 ==> forall|i: int| 0 <= i < 5 ==> #[trigger] left.at(i) <= later.pips.at(i),
    ensures
        first.add(rest(later, left)) == rest(first.add(later), left),
{
    let joint = rest(first.add(later), left);
    let separate = first.add(rest(later, left));
    lemma_rest(later, left);
    lemma_rest(first.add(later), left);
    assert forall|i: int| 0 <= i < 5 implies #[trigger] joint.pips.at(i) == separate.pips.at(i) by {
        assert(separate.pips.at(i) == first.pips.at(i) + rest(later, left).pips.at(i));
        if first.pips.at(i) > 0 {
            assert(left.at(i) == 0);
        }
    }
    assert(joint.pips =~= separate.pips);
    if first.generic > 0 {
        assert(mana_total(left) <= mana_total(later.pips));
        assert(mana_total(rest(later, left).pips) + mana_total(left) == mana_total(later.pips));
        assert(rest(later, left).total() + mana_total(left) == later.total());
    }
    assert(joint.total() == separate.total());
}

// Spec: MANA-1.3, HOLD-1.1
// Why: reserving matching letters first and then generic mana leaves
// the rest of both costs payable together.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_reserve(from: Seq<Seq<Five<nat>>>, pool: Five<nat>, cost: ManaCost, later: ManaCost)
    requires
        payable(from, rest(cost.add(later), pool)),
    ensures
        ({
            let aside = set_aside(from, pool, cost, later);
            let left = five(|i: int| (pool.at(i) - aside.at(i)) as nat);
            &&& payable(from, rest(cost, aside).add(rest(later, left)))
            &&& rest(cost.add(later), pool).total() == 0 ==> rest(cost, aside).total() == 0
        }),
{
    hide(rest);
    hide(payable);
    hide(spend_generic);
    let letters = five(|k: int| smaller(cost.pips.at(k), pool.at(k)));
    let free = five(|k: int| (pool.at(k) - letters.at(k)) as nat);
    let short = ManaCost { generic: 0, pips: rest(cost, letters).pips };
    let other = later.add(short);
    let extra = spend_generic(from, free, cost.generic, other);
    let aside = set_aside(from, pool, cost, later);
    let left = five(|i: int| (pool.at(i) - aside.at(i)) as nat);
    lemma_letters(cost, later, pool);
    lemma_spare(from, free, cost.generic, other);
    lemma_extra(from, free, cost.generic, other);
    lemma_rest(cost, aside);
    let remain = generic((cost.generic - mana_total(extra)) as nat).add(other);
    assert(left =~= five(|i: int| (free.at(i) - extra.at(i)) as nat));
    assert(rest(cost, aside).pips =~= short.pips) by {
        assert forall|i: int| 0 <= i < 5 implies #[trigger] rest(cost, aside).pips.at(i) == short.pips.at(i) by {
            assert(extra.at(i) <= free.at(i));
            assert(letters.at(i) + free.at(i) == pool.at(i));
            assert(letters.at(i) + short.pips.at(i) == cost.pips.at(i));
            assert(short.pips.at(i) > 0 ==> free.at(i) == 0);
        }
    }
    assert(mana_total(aside) == mana_total(letters) + mana_total(extra));
    assert(rest(cost, aside).generic == cost.generic - mana_total(extra)) by {
        reveal(rest);
        assert(five(|i: int| smaller(cost.pips.at(i), aside.at(i))) =~= letters);
    }
    assert(mana_total(free) == mana_total(left) + mana_total(extra));
    if rest(cost, aside).generic > 0 {
        // Any remaining mana must be needed for the later letters.
        assert forall|i: int| 0 <= i < 5 implies #[trigger] left.at(i) <= later.pips.at(i) by {
            lemma_unused(from, free, cost.generic, other, i);
            if left.at(i) > 0 {
                assert(short.pips.at(i) == 0);
            }
        }
    }
    assert forall|i: int| 0 <= i < 5 && #[trigger] rest(cost, aside).pips.at(i) > 0 implies left.at(i) == 0 by {
        assert(free.at(i) == 0);
    }
    assert(rest(cost, aside).add(later) == remain);
    lemma_separate(rest(cost, aside), later, left);
    if rest(cost.add(later), pool).total() == 0 {
        lemma_rest(cost.add(later), pool);
        assert(mana_total(short.pips) == 0) by {
            reveal(rest);
        }
        if rest(cost, aside).generic > 0 {
            assert(mana_total(left) <= mana_total(later.pips));
            assert(mana_total(free) >= cost.generic + later.total());
        }
    }
}


// Spec: MANA-1.3, HOLD-1.1
// Why: the payment for the whole plan also covers each part.
pub proof fn lemma_part(from: Seq<Seq<Five<nat>>>, a: ManaCost, b: ManaCost)
    requires
        payable(from, a.add(b)),
    ensures
        payable(from, a),
        payable(from, b),
{
    lemma_cheaper(from, a, a.add(b));
    lemma_cheaper(from, b, a.add(b));
}

// Spec: MANA-1.3, HOLD-1.1
// Why: surviving sources can still pay for the same cost when an
// additional source is available.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_add_source(from: Seq<Seq<Five<nat>>>, more: Seq<Five<nat>>, cost: ManaCost)
    requires
        payable(from, cost),
    ensures
        payable(from.push(more), cost),
    decreases from.len(),
{
    if from.len() == 0 {
        lemma_empty(from.push(more), cost);
    } else {
        let tail = from.drop_first();
        assert(from.push(more)[0] == from[0]);
        assert(from.push(more).drop_first() =~= tail.push(more));
        if payable(tail, cost) {
            lemma_add_source(tail, more, cost);
        } else {
            let j = choose|j: int| 0 <= j < from[0].len() && payable(tail, rest(cost, #[trigger] from[0][j]));
            lemma_add_source(tail, more, rest(cost, from[0][j]));
            assert(payable(from.push(more).drop_first(), rest(cost, from.push(more)[0][j])));
        }
    }
}

// Spec: HOLD-1.1
// Why: putting an unused source back does not change the payment.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_restore(from: Seq<Seq<Five<nat>>>, cost: ManaCost, i: int)
    requires
        0 <= i < from.len(),
        payable(from.update(i, Seq::empty()), cost),
    ensures
        payable(from, cost),
    decreases i,
{
    let fewer = from.update(i, Seq::empty());
    if i == 0 {
        assert(fewer.drop_first() =~= from.drop_first());
    } else {
        let tail = from.drop_first();
        assert(fewer.drop_first() =~= tail.update(i - 1, Seq::empty()));
        if payable(fewer.drop_first(), cost) {
            lemma_restore(tail, cost, i - 1);
        } else {
            let j = choose|j: int| 0 <= j < fewer[0].len() && payable(fewer.drop_first(), rest(cost, #[trigger] fewer[0][j]));
            lemma_restore(tail, rest(cost, from[0][j]), i - 1);
        }
    }
}


// Spec: MANA-1.3
// Why: if a payment still needs a colour, some source used in the
// payment supplies it. For a generic cost any nonempty supply will do.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_supply(from: Seq<Seq<Five<nat>>>, cost: ManaCost, colour: Option<int>) -> (found: (int, int))
    requires
        payable(from, cost),
        cost.total() > 0,
        colour matches Some(k) ==> 0 <= k < 5 && cost.pips.at(k) > 0,
    ensures
        ({
            let (i, j) = found;
            &&& 0 <= i < from.len() && 0 <= j < from[i].len()
            &&& colour matches Some(k) ==> from[i][j].at(k) > 0
            &&& payable(from.update(i, Seq::empty()), rest(cost, from[i][j]))
        }),
    decreases from.len(),
{
    let tail = from.drop_first();
    if payable(tail, cost) {
        let (i, j) = lemma_supply(tail, cost, colour);
        assert(from[i + 1] == tail[i]);
        let after = from.update(i + 1, Seq::empty());
        assert(after.drop_first() =~= tail.update(i, Seq::empty()));
        (i + 1, j)
    } else {
        let a = choose|a: int| 0 <= a < from[0].len() && payable(tail, rest(cost, #[trigger] from[0][a]));
        let made = from[0][a];
        let short = rest(cost, made);
        if colour matches Some(k) && made.at(k) == 0 {
            lemma_rest(cost, made);
            let (i, j) = lemma_supply(tail, short, colour);
            let after = from.update(i + 1, Seq::empty());
            assert(from[i + 1] == tail[i]);
            let chosen = tail[i][j];
            assert(after.drop_first() =~= tail.update(i, Seq::empty()));
            lemma_rest_plus(cost, made, chosen);
            lemma_rest_plus(cost, chosen, made);
            assert(plus_mana(made, chosen) =~= plus_mana(chosen, made));
            assert(after[0] == from[0]);
            assert(payable(after.drop_first(), rest(rest(cost, chosen), made)));
            assert(payable(after, rest(cost, chosen)));
            (i + 1, j)
        } else {
            assert(from.update(0, Seq::empty()).drop_first() =~= tail);
            assert(payable(from.update(0, Seq::empty()), short));
            (0, a)
        }
    }
}

// Spec: MANA-1.3
// Why: using a single source and leaving the remainder payable is a
// payment for the entire demand.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_payment(from: Seq<Seq<Five<nat>>>, pool: Five<nat>, cost: ManaCost, other: ManaCost)
    requires
        payable(from, rest(cost.add(other), pool)),
    ensures
        ({
            let aside = set_aside(from, pool, cost, other);
            let rest_pool = five(|i: int| (pool.at(i) - aside.at(i)) as nat);
            let short = rest(cost, aside);
            let later = rest(other, rest_pool);
            &&& payable(from, short.add(later))
            &&& short.total() == 0 ==> pays_mana(pool, aside, cost)
            &&& short.total() > 0 ==> {
                let k = wanted_colour(short, 0);
                exists|i: int, j: int| 0 <= i < from.len() && 0 <= j < from[i].len()
                    && fits_payment(from, pool, cost, other, k, i, #[trigger] from[i][j])
            }
        }),
{
    lemma_reserve(from, pool, cost, other);
    lemma_aside(from, pool, cost, other);
    let aside = set_aside(from, pool, cost, other);
    let short = rest(cost, aside);
    lemma_rest(cost, aside);
    if short.total() > 0 {
        let need = rest(cost.add(other), pool);
        let k = wanted_colour(short, 0);
        lemma_colour(short, 0);
        lemma_rest(cost.add(other), pool);
        if let Some(c) = k {
            assert(short.pips.at(c) > 0);
            assert(pool.at(c) < cost.pips.at(c));
            assert(need.pips.at(c) > 0);
        } else {
            assert(mana_total(short.pips) == 0);
            assert(need.total() > 0);
        }
        let (i, j) = lemma_supply(from, need, k);
        let made = from[i][j];
        let remaining = from.update(i, Seq::empty());
        lemma_rest_plus(cost.add(other), pool, made);
        lemma_reserve(remaining, plus_mana(pool, made), cost, other);
        assert(fits_payment(from, pool, cost, other, k, i, made));
    }
}

// Spec: MANA-1.3
// Why: the next colour asked for is one of the unmet letters, and none
// is asked for only after all letters have been covered.
proof fn lemma_colour(cost: ManaCost, start: int)
    requires
        0 <= start <= 5,
    ensures
        wanted_colour(cost, start) matches Some(k) ==> start <= k < 5 && cost.pips.at(k) > 0,
        wanted_colour(cost, start) is None ==> forall|k: int| start <= k < 5 ==> #[trigger] cost.pips.at(k) == 0,
    decreases 5 - start,
{
    if start < 5 && cost.pips.at(start) == 0 {
        lemma_colour(cost, start + 1);
    }
}


// Spec: MANA-1.3
// Why: a remainder covering every colour and the total shortfall is enough.
proof fn lemma_covers(cost: ManaCost, pool: Five<nat>, other: ManaCost)
    requires
        other.total() + mana_total(pool) >= cost.total(),
        forall|i: int| 0 <= i < 5 ==> #[trigger] other.pips.at(i) + pool.at(i) >= cost.pips.at(i),
    ensures
        cheaper(rest(cost, pool), other),
{
    lemma_rest(cost, pool);
    let missing = rest(cost, pool);
    assert forall|i: int| 0 <= i < 5 implies #[trigger] missing.pips.at(i) <= other.pips.at(i) by {
        assert(other.pips.at(i) + pool.at(i) >= cost.pips.at(i));
    }
    assert(missing.pips.at(0) <= other.pips.at(0));
    assert(missing.pips.at(1) <= other.pips.at(1));
    assert(missing.pips.at(2) <= other.pips.at(2));
    assert(missing.pips.at(3) <= other.pips.at(3));
    assert(missing.pips.at(4) <= other.pips.at(4));
    assert(mana_total(missing.pips) <= mana_total(other.pips));
}

// Spec: MANA-1.3
// Why: if the pool covers a payment exactly, subtracting it from the
// demand and the pool leaves the same amount to be made.
pub proof fn lemma_spent(pool: Five<nat>, cost: ManaCost, other: ManaCost, spend: Five<nat>)
    requires
        pays_mana(pool, spend, cost),
    ensures
        cheaper(rest(cost.add(other), pool), rest(other, five(|i: int| (pool.at(i) - spend.at(i)) as nat))),
{
    let left = five(|i: int| (pool.at(i) - spend.at(i)) as nat);
    let b = rest(other, left);
    lemma_rest(other, left);
    assert forall|i: int| 0 <= i < 5 implies #[trigger] b.pips.at(i) + pool.at(i) >= cost.add(other).pips.at(i) by {
        assert(spend.at(i) >= cost.pips.at(i));
        assert(left.at(i) + spend.at(i) == pool.at(i));
        assert(b.pips.at(i) + left.at(i) >= other.pips.at(i));
    }
    assert(mana_total(left) + cost.total() == mana_total(pool));
    assert(cost.add(other).total() == cost.total() + other.total());
    lemma_covers(cost.add(other), pool, b);
}

// Spec: MANA-1.3
// Why: a source to be tapped can be included in the original offer
// even if it was used only to pay for a later cost.
pub proof fn lemma_recover(from: Seq<Seq<Five<nat>>>, cost: ManaCost, pool: Five<nat>, i: int, j: int)
    requires
        0 <= i < from.len(),
        0 <= j < from[i].len(),
        payable(from.update(i, Seq::empty()), rest(cost, plus_mana(pool, from[i][j]))),
    ensures
        payable(from, rest(cost, pool)),
{
    lemma_rest_plus(cost, pool, from[i][j]);
    lemma_use(from, rest(cost, pool), i, j);
}


// Spec: MANA-1.3
// Why: paying two demands separately from disjoint portions of a pool
// cannot leave less work than paying them together.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_join_payment(from: Seq<Seq<Five<nat>>>, a: ManaCost, b: ManaCost, p: Five<nat>, q: Five<nat>)
    requires
        payable(from, rest(a, p).add(rest(b, q))),
    ensures
        payable(from, rest(a.add(b), plus_mana(p, q))),
{
    let all = rest(a.add(b), plus_mana(p, q));
    let both = rest(a, p).add(rest(b, q));
    lemma_rest(a, p);
    lemma_rest(b, q);
    assert forall|i: int| 0 <= i < 5 implies #[trigger] both.pips.at(i) + plus_mana(p, q).at(i)
        >= a.add(b).pips.at(i) by {
        assert(rest(a, p).pips.at(i) + p.at(i) >= a.pips.at(i));
        assert(rest(b, q).pips.at(i) + q.at(i) >= b.pips.at(i));
    }
    assert(both.total() == rest(a, p).total() + rest(b, q).total());
    assert(mana_total(plus_mana(p, q)) == mana_total(p) + mana_total(q));
    assert(a.add(b).total() == a.total() + b.total());
    lemma_covers(a.add(b), plus_mana(p, q), both);
    lemma_cheaper(from, all, both);
}

} // verus!
