//! Why the shuffle's claims hold.

#[cfg(verus_only)]
use crate::spec::*;
#[cfg(verus_only)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_only)]
use vstd::arithmetic::mul::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;
#[cfg(verus_only)]
use vstd::set_lib::*;

verus! {

// ---- The generator visits every word, so `below` ends. ----

pub const MIX_A_INVERSE: u64 = 0x96de1b173f119089;

pub const MIX_B_INVERSE: u64 = 0x319642b2d24d8ec3;

pub const GAMMA_INVERSE: u64 = 0xf1de83e19937733d;

/// The word `mix` sends to `y`.
pub open spec fn unmix(y: u64) -> u64 {
    let b = y ^ (y >> 31) ^ (y >> 62);
    let b = wrap_mul(b, MIX_B_INVERSE);
    let a = b ^ (b >> 27) ^ (b >> 54);
    let a = wrap_mul(a, MIX_A_INVERSE);
    a ^ (a >> 30) ^ (a >> 60)
}

/// How many words after the next one come before a word `below` must accept.
pub open spec fn wait(state: u64) -> nat {
    (((unmix(u64::MAX) - wrap_add(state, GAMMA)) * GAMMA_INVERSE) % words()) as nat
}

// Spec: SAFE-2, every loop ends.
// Why: `mix` is undone one multiplication at a time.
/// Multiplying by inverses, mod 2^64, gives back the number.
proof fn lemma_undo(x: int, c: int, inverse: int)
    requires
        (c * inverse) % words() == 1,
    ensures
        (((x * c) % words()) * inverse) % words() == x % words(),
{
    let m = words();
    lemma_mul_mod_noop_left(x * c, inverse, m);
    lemma_mul_is_associative(x, c, inverse);
    lemma_mul_mod_noop_right(x, c * inverse, m);
}

// Spec: SAFE-2, every loop ends.
// Why: `below` loops until a word is accepted, and `mix` must reach one.
proof fn lemma_mix_unmix(y: u64)
    ensures
        mix(unmix(y)) == y,
{
    assert((MIX_A_INVERSE * MIX_A) % words() == 1) by (compute);
    assert((MIX_B_INVERSE * MIX_B) % words() == 1) by (compute);
    let q = y ^ (y >> 31) ^ (y >> 62);
    let b = wrap_mul(q, MIX_B_INVERSE);
    let r = b ^ (b >> 27) ^ (b >> 54);
    let a = wrap_mul(r, MIX_A_INVERSE);
    let z = a ^ (a >> 30) ^ (a >> 60);
    assert(z ^ (z >> 30) == a) by (bit_vector)
        requires
            z == a ^ (a >> 30) ^ (a >> 60),
    ;
    lemma_undo(r as int, MIX_A_INVERSE as int, MIX_A as int);
    lemma_small_mod(r as nat, words() as nat);
    assert(wrap_mul(a, MIX_A) == r);
    assert(r ^ (r >> 27) == b) by (bit_vector)
        requires
            r == b ^ (b >> 27) ^ (b >> 54),
    ;
    lemma_undo(q as int, MIX_B_INVERSE as int, MIX_B as int);
    lemma_small_mod(q as nat, words() as nat);
    assert(wrap_mul(b, MIX_B) == q);
    assert(q ^ (q >> 31) == y) by (bit_vector)
        requires
            q == y ^ (y >> 31) ^ (y >> 62),
    ;
}

// Spec: SAFE-2, every loop ends.
// Why: a refused word leaves one fewer to wait for.
pub proof fn lemma_wait(state: u64, bound: u64)
    requires
        bound > 0,
    ensures
        mix(wrap_add(state, GAMMA)) < rejected(bound) ==> wait(wrap_add(state, GAMMA)) < wait(state),
{
    let next = wrap_add(state, GAMMA);
    if mix(next) < rejected(bound) {
        let m = words();
        let target = unmix(u64::MAX);
        lemma_mix_unmix(u64::MAX);
        lemma_mod_bound(m, bound as int);
        assert(next != target);
        let gap = target - next;
        let k = (gap * GAMMA_INVERSE) % m;
        // The gap is k steps of GAMMA, so k is not zero.
        assert((GAMMA_INVERSE * GAMMA) % m == 1) by (compute);
        lemma_undo(gap, GAMMA_INVERSE as int, GAMMA as int);
        lemma_mod_bound(gap * GAMMA_INVERSE, m);
        assert(gap % m != 0) by {
            if gap >= 0 {
                lemma_small_mod(gap as nat, m as nat);
            } else {
                lemma_mod_add_multiples_vanish(gap, m);
                lemma_small_mod((m + gap) as nat, m as nat);
            }
        }
        assert(k != 0);
        // One step later there is one GAMMA less to cover.
        let after = target - wrap_add(next, GAMMA);
        assert(after * GAMMA_INVERSE % m == k - 1) by {
            lemma_mul_mod_noop_left(target - wrap_add(next, GAMMA), GAMMA_INVERSE as int, m);
            lemma_sub_mod_noop_right(target as int, next + GAMMA, m);
            assert(after % m == (gap - GAMMA) % m);
            lemma_mul_mod_noop_left(gap - GAMMA, GAMMA_INVERSE as int, m);
            assert(after * GAMMA_INVERSE % m == (gap - GAMMA) * GAMMA_INVERSE % m);
            lemma_mul_is_distributive_sub_other_way(GAMMA_INVERSE as int, gap, GAMMA as int);
            lemma_mul_is_commutative(GAMMA as int, GAMMA_INVERSE as int);
            lemma_sub_mod_noop(gap * GAMMA_INVERSE, GAMMA * GAMMA_INVERSE, m);
            lemma_small_mod((k - 1) as nat, m as nat);
        }
    }
}

// Spec: SAFE-1, no index is out of range.
// Why: a draw under `n - i` stays among the last `n - i` cards.
pub proof fn lemma_below_is_under(state: u64, bound: u64)
    requires
        bound > 0,
    ensures
        below(state, bound).0 < bound,
    decreases wait(state),
{
    lemma_wait(state, bound);
    let next = wrap_add(state, GAMMA);
    if mix(next) < rejected(bound) {
        lemma_below_is_under(next, bound);
    }
}

// Spec: SHUFFLE-3, `below` is unbiased.
// Why: the code must refuse exactly the words the rule does.
/// 2^64 - bound, which fits a word, has the remainder of 2^64.
pub proof fn lemma_rejected(bound: u64)
    requires
        bound > 0,
    ensures
        (u64::MAX - (bound - 1)) as int % (bound as int) == rejected(bound),
{
    lemma_mod_sub_multiples_vanish(words(), bound as int);
}

// ---- The swaps. ----

// Spec: SAFE-1, no index is out of range.
// Why: swapping keeps a list as long.
pub proof fn lemma_swapped_len<A>(s: Seq<A>, d: Seq<nat>)
    requires
        draws_fit(d, s.len()),
    ensures
        swapped(s, d).len() == s.len(),
    decreases d.len(),
{
    if d.len() > 0 {
        lemma_fit_prefix(d, s.len(), d.len() - 1);
        assert(d.drop_last() == d.take(d.len() - 1));
        lemma_swapped_len(s, d.drop_last());
    }
}

// Spec: SAFE-1, no index is out of range.
// Why: the first draws of a shuffle stay in range too.
proof fn lemma_fit_prefix(d: Seq<nat>, n: nat, k: int)
    requires
        draws_fit(d, n),
        0 <= k <= d.len(),
    ensures
        draws_fit(d.take(k), n),
{
    assert forall|i: int| 0 <= i < k implies #[trigger] d.take(k)[i] < n - i by {
        assert(d.take(k)[i] == d[i]);
    }
}

// Spec: SHUFFLE-3, every ordering of positions is equally likely.
// Why: the other proofs follow the swaps one at a time.
/// The last swap, spelled out.
proof fn lemma_swapped_step<A>(s: Seq<A>, d: Seq<nat>, k: int)
    requires
        draws_fit(d, s.len()),
        0 <= k < d.len(),
    ensures
        swapped(s, d.take(k)).len() == s.len(),
        k + d[k] < s.len(),
        swapped(s, d.take(k + 1)) == swap(swapped(s, d.take(k)), k, k + d[k]),
{
    lemma_fit_prefix(d, s.len(), k);
    lemma_swapped_len(s, d.take(k));
    assert(d.take(k + 1).drop_last() == d.take(k));
}

// Spec: SHUFFLE-1, a shuffle lists exactly the cards it was given.
// Why: each swap exchanges two cards and drops none.
pub proof fn lemma_swapped_multiset<A>(s: Seq<A>, d: Seq<nat>)
    requires
        draws_fit(d, s.len()),
    ensures
        swapped(s, d).to_multiset() == s.to_multiset(),
    decreases d.len(),
{
    broadcast use group_to_multiset_ensures;

    if d.len() > 0 {
        let i = d.len() - 1;
        lemma_fit_prefix(d, s.len(), i);
        assert(d.drop_last() == d.take(i));
        lemma_swapped_multiset(s, d.drop_last());
        lemma_swapped_len(s, d.drop_last());
        let t = swapped(s, d.drop_last());
        let j = i + d.last();
        assert(d[i] < s.len() - i);
        let u = t.update(i, t[j]);
        assert(u.to_multiset() =~= t.to_multiset().insert(t[j]).remove(t[i]));
        assert(u.update(j, t[i]).to_multiset() =~= u.to_multiset().insert(t[i]).remove(u[j]));
        assert(u[j] == t[j]);
        assert(t.to_multiset().count(t[i]) > 0);
        assert(swap(t, i, j).to_multiset() =~= t.to_multiset());
    }
}

// Spec: SHUFFLE-4, which positions move does not depend on the cards.
// Why: the swaps move whatever is there the same way.
pub proof fn lemma_swapped_natural<A>(s: Seq<A>, d: Seq<nat>)
    requires
        draws_fit(d, s.len()),
    ensures
        swapped(s, d).len() == swapped(positions(s.len()), d).len() == s.len(),
        forall|k: int|
            0 <= k < s.len() ==> 0 <= #[trigger] swapped(positions(s.len()), d)[k] < s.len()
                && swapped(s, d)[k] == s[swapped(positions(s.len()), d)[k]],
    decreases d.len(),
{
    let p = positions(s.len());
    lemma_swapped_len(s, d);
    lemma_swapped_len(p, d);
    if d.len() > 0 {
        let i = d.len() - 1;
        lemma_fit_prefix(d, s.len(), i);
        assert(d.drop_last() == d.take(i));
        lemma_swapped_natural(s, d.drop_last());
        assert(d[i] < s.len() - i);
    }
}

// Spec: SHUFFLE-3, every ordering of positions is equally likely.
// Why: a later swap never touches an earlier position, so each draw shows.
proof fn lemma_settled<A>(s: Seq<A>, d: Seq<nat>, k: int)
    requires
        draws_fit(d, s.len()),
        0 <= k <= d.len(),
    ensures
        swapped(s, d).len() == s.len(),
        swapped(s, d.take(k)).len() == s.len(),
        forall|i: int| 0 <= i < k ==> #[trigger] swapped(s, d)[i] == swapped(s, d.take(k))[i],
    decreases d.len() - k,
{
    lemma_swapped_len(s, d);
    lemma_fit_prefix(d, s.len(), k);
    lemma_swapped_len(s, d.take(k));
    if k < d.len() {
        lemma_settled(s, d, k + 1);
        lemma_swapped_step(s, d, k);
    } else {
        assert(d.take(k) == d);
    }
}

// Spec: SHUFFLE-3, every ordering of positions is equally likely.
// Why: a draw shows because no position appears twice.
proof fn lemma_positions_distinct(d: Seq<nat>, n: nat)
    requires
        draws_fit(d, n),
    ensures
        swapped(positions(n), d).no_duplicates(),
        swapped(positions(n), d).len() == n,
    decreases d.len(),
{
    lemma_swapped_len(positions(n), d);
    if d.len() > 0 {
        let i = d.len() - 1;
        lemma_fit_prefix(d, n, i);
        assert(d.drop_last() == d.take(i));
        lemma_positions_distinct(d.drop_last(), n);
        assert(d[i] < n - i);
    }
}

// Spec: SHUFFLE-3, every ordering of positions is equally likely.
// Why: no two sequences of draws give the same ordering.
pub proof fn lemma_draws_distinct(n: nat, d: Seq<nat>, e: Seq<nat>, k: int)
    requires
        draws_fit(d, n),
        draws_fit(e, n),
        d.len() == n,
        e.len() == n,
        swapped(positions(n), d) == swapped(positions(n), e),
        0 <= k <= n,
    ensures
        d.take(k) == e.take(k),
    decreases k,
{
    let p = positions(n);
    if k > 0 {
        let i = k - 1;
        lemma_draws_distinct(n, d, e, i);
        lemma_settled(p, d, k);
        lemma_settled(p, e, k);
        lemma_swapped_step(p, d, i);
        lemma_swapped_step(p, e, i);
        let t = swapped(p, d.take(i));
        lemma_fit_prefix(d, n, i);
        lemma_positions_distinct(d.take(i), n);
        assert(swapped(p, d.take(k))[i] == swapped(p, d)[i]);
        assert(swapped(p, e.take(k))[i] == swapped(p, e)[i]);
        assert(t[i + d[i]] == t[i + e[i]]);
        assert(d[i] == e[i]);
        assert(d.take(k) =~= d.take(i).push(d[i]));
        assert(e.take(k) =~= e.take(i).push(e[i]));
    } else {
        assert(d.take(k) =~= e.take(k));
    }
}

/// The first `k` draws that bring about the ordering `q`.
pub open spec fn draws_for(q: Seq<int>, k: nat) -> Seq<nat>
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        let d = draws_for(q, (k - 1) as nat);
        let t = swapped(positions(q.len()), d);
        d.push((t.index_of(q[k - 1]) - (k - 1)) as nat)
    }
}

// Spec: SHUFFLE-3, every ordering of positions is equally likely.
// Why: every ordering comes from some sequence of draws.
pub proof fn lemma_draws_reach(q: Seq<int>, k: nat)
    requires
        q.to_multiset() == positions(q.len()).to_multiset(),
        k <= q.len(),
    ensures
        draws_for(q, k).len() == k,
        draws_fit(draws_for(q, k), q.len()),
        forall|i: int|
            0 <= i < k ==> #[trigger] swapped(positions(q.len()), draws_for(q, k))[i] == q[i],
    decreases k,
{
    broadcast use group_to_multiset_ensures;

    let n = q.len();
    let p = positions(n);
    if k > 0 {
        let i = k - 1;
        lemma_draws_reach(q, i as nat);
        let d = draws_for(q, i as nat);
        let t = swapped(p, d);
        lemma_swapped_multiset(p, d);
        lemma_positions_distinct(d, n);
        // q has no repeats either, having the same elements as the positions.
        assert(p.no_duplicates());
        assert(q.no_duplicates()) by {
            p.lemma_multiset_has_no_duplicates();
            q.lemma_multiset_has_no_duplicates_conv();
        }
        assert(q.to_multiset().count(q[i]) > 0);
        assert(t.to_multiset().count(q[i]) > 0);
        assert(t.contains(q[i]));
        let at = t.index_of(q[i]);
        assert(at >= i) by {
            if at < i {
                assert(t[at] == q[at]);
            }
        }
        let e = draws_for(q, k);
        assert(e == d.push((at - i) as nat));
        assert(draws_fit(e, n)) by {
            assert forall|x: int| 0 <= x < e.len() implies #[trigger] e[x] < n - x by {
                if x < i {
                    assert(e[x] == d[x]);
                }
            }
        }
        assert(e.drop_last() == d);
        assert(swapped(p, e) == swap(t, i, at));
    }
}

// ---- `below` is unbiased. ----

/// The words from `low` up to `high` that leave `r` on division by `bound`.
pub open spec fn residue_class(low: int, high: int, bound: int, r: int) -> Set<int> {
    set_int_range(low, high).filter(|w: int| w % bound == r)
}

// Spec: SHUFFLE-3, `below` is unbiased.
// Why: any `n` whole blocks of `bound` words hold `n` of each remainder.
pub proof fn lemma_residues(low: int, n: nat, bound: int, r: int)
    requires
        bound > 0,
        0 <= r < bound,
    ensures
        residue_class(low, low + n * bound, bound, r).len() == n,
    decreases n,
{
    let all = residue_class(low, low + n * bound, bound, r);
    broadcast use range_set_properties;

    if n == 0 {
        assert(n * bound == 0) by (nonlinear_arith)
            requires
                n == 0,
        ;
        assert(all =~= Set::empty());
    } else {
        let m = (n - 1) as nat;
        let split = low + m * bound;
        assert(n * bound == m * bound + bound) by (nonlinear_arith)
            requires
                m == n - 1,
        ;
        lemma_residues(low, m, bound, r);
        // The one word of the last block with that remainder.
        let x = split + (r - split) % bound;
        lemma_mod_bound(r - split, bound);
        assert(x % bound == r) by {
            lemma_add_mod_noop_right(split, r - split, bound);
            lemma_small_mod(r as nat, bound as nat);
        }
        assert forall|w: int| split <= w < split + bound && #[trigger] (w % bound) == r implies w
            == x by {
            lemma_fundamental_div_mod(w, bound);
            lemma_fundamental_div_mod(x, bound);
            // Two such words less than `bound` apart have the same quotient.
            let gap = w / bound - x / bound;
            assert(bound * gap == w - x) by (nonlinear_arith)
                requires
                    w == bound * (w / bound) + r,
                    x == bound * (x / bound) + r,
                    gap == w / bound - x / bound,
            ;
            assert(gap == 0) by (nonlinear_arith)
                requires
                    -bound < bound * gap < bound,
                    bound > 0,
            ;
        }
        let lower = residue_class(low, split, bound, r);
        assert(0 <= m * bound) by (nonlinear_arith)
            requires
                bound > 0,
        ;
        assert(all =~= lower.insert(x));
        assert(!lower.contains(x));
    }
}

} // verus!
