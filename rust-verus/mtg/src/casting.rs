//! Why the strategy casts all it chooses (MANA-1.3): the mana it makes for one
//! creature never leaves a later one unpayable.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::choices::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::deck_list::*;
#[cfg(verus_only)]
use crate::mana::*;
#[cfg(verus_only)]
use crate::moves::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::statements::cast_by;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use crate::sums::*;
#[cfg(verus_only)]
use turn_game::spec::Step;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

// ---- Costs. ----

// Spec: MANA-1.3
// Why: the cost of a list is that of its parts.
proof fn lemma_together_joined(cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>)
    ensures
        together(cards, a + b) == together(cards, a).add(together(cards, b)),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(together(cards, a).add(together(cards, b)).pips =~= together(cards, b).pips);
    } else {
        lemma_together_joined(cards, a.drop_first(), b);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        assert(together(cards, a + b).pips =~= together(cards, a).add(together(cards, b)).pips);
    }
}

// Spec: MANA-1.3
// Why: a list that can be paid for has a part that can.
proof fn lemma_payable_less(cards: Seq<Face>, lands: Seq<nat>, more: ManaCost, less: ManaCost)
    requires
        payable(cards, lands, more),
        less.generic <= more.generic,
        forall|k: int| 0 <= k < 5 ==> #[trigger] less.pips.at(k) <= more.pips.at(k),
    ensures
        payable(cards, lands, less),
{
    assert(less.pips.at(0) <= more.pips.at(0) && less.pips.at(1) <= more.pips.at(1));
    assert(less.pips.at(2) <= more.pips.at(2) && less.pips.at(3) <= more.pips.at(3));
    assert(less.pips.at(4) <= more.pips.at(4));
    lemma_payable_is_hall(cards, lands, more);
    lemma_less_demanding(cards, lands, more, less);
    lemma_payable_is_hall(cards, lands, less);
}

// Spec: MANA-1.3
// Why: what the first creatures of a plan ask for, the plan asks for too.
proof fn lemma_needed_prefix(cards: Seq<Face>, pool: Five<nat>, q: Seq<nat>, p: Seq<nat>)
    requires
        q.len() > 0,
        q.is_prefix_of(p),
    ensures
        needed(cards, pool, q).generic <= needed(cards, pool, p).generic,
        forall|k: int|
            0 <= k < 5 ==> #[trigger] needed(cards, pool, q).pips.at(k) <= needed(
                cards,
                pool,
                p,
            ).pips.at(k),
{
    let tail = p.skip(q.len() as int);
    assert(p.drop_first() =~= q.drop_first() + tail);
    assert(p[0] == q[0]);
    lemma_together_joined(cards, q.drop_first(), tail);
}

// ---- What a plan is. ----

// Spec: MANA-1.3
// Why: the walk only adds to what it has chosen.
proof fn lemma_walk_extends(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    queue: Seq<nat>,
    chosen: Seq<nat>,
)
    requires
        chosen.len() == 0 || payable(cards, lands, needed(cards, pool, chosen)),
    ensures
        ({
            let result = walk(cards, lands, pool, queue, chosen);
            &&& chosen.is_prefix_of(result)
            &&& result.len() == 0 || payable(cards, lands, needed(cards, pool, result))
        }),
    decreases queue.len(),
{
    if queue.len() > 0 {
        let more = chosen.push(queue[0]);
        if payable(cards, lands, needed(cards, pool, more)) {
            lemma_walk_extends(cards, lands, pool, queue.drop_first(), more);
            let result = walk(cards, lands, pool, queue.drop_first(), more);
            assert(chosen =~= result.take(chosen.len() as int)) by {
                assert(more =~= result.take(more.len() as int));
                assert forall|i: int| 0 <= i < chosen.len() implies chosen[i] == result[i] by {
                    assert(result.take(more.len() as int)[i] == more[i]);
                }
            }
        } else {
            lemma_walk_extends(cards, lands, pool, queue.drop_first(), chosen);
        }
    } else {
        assert(chosen =~= chosen.take(chosen.len() as int));
    }
}

// ---- One mana made. ----

// Spec: MANA-1.3
// Why: a mana in the pool takes at most that mana off what is left of a cost.
proof fn lemma_rest_made(cost: ManaCost, pool: Five<nat>, more: Five<nat>, k: int)
    requires
        0 <= k < 5,
        forall|i: int| 0 <= i < 5 ==> #[trigger] more.at(i) == pool.at(i) + if i == k {
            1nat
        } else {
            0
        },
    ensures
        ({
            let before = rest(cost, pool);
            let after = rest(cost, more);
            if before.pips.at(k) > 0 {
                after == less(before, Some(k))
            } else if before.generic > 0 {
                after == less(before, None)
            } else {
                after == before
            }
        }),
        mana_total(more) == mana_total(pool) + 1,
{
    assert(more.at(0) == pool.at(0) + if 0 == k { 1nat } else { 0 });
    assert(more.at(1) == pool.at(1) + if 1 == k { 1nat } else { 0 });
    assert(more.at(2) == pool.at(2) + if 2 == k { 1nat } else { 0 });
    assert(more.at(3) == pool.at(3) + if 3 == k { 1nat } else { 0 });
    assert(more.at(4) == pool.at(4) + if 4 == k { 1nat } else { 0 });
    let before = rest(cost, pool);
    let after = rest(cost, more);
    if before.pips.at(k) > 0 {
        assert(after.pips =~= less(before, Some(k)).pips);
    } else {
        assert(after.pips =~= before.pips);
    }
}

/// What holds when `after_pool` is `pool` with one mana of colour `k` made by a
/// land of card `c`, towards the plan `p`.
spec fn made(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    after_pool: Five<nat>,
    c: int,
    k: int,
    wanted: Option<int>,
    p: Seq<nat>,
) -> bool {
    let first = rest(cards[p[0] as int].cost, pool);
    &&& lands.len() == cards.len()
    &&& 0 <= c < cards.len()
    &&& lands[c] > 0
    &&& 0 <= k < 5
    &&& makes(cards[c]).at(k)
    &&& forall|i: int|
        0 <= i < 5 ==> #[trigger] after_pool.at(i) == pool.at(i) + if i == k {
            1nat
        } else {
            0
        }
    &&& match wanted {
        Some(j) => j == k && first.pips.at(k) > 0,
        None => first.generic > 0 && forall|j: int| 0 <= j < 5 ==> #[trigger] first.pips.at(j) == 0,
    }
    &&& payable(cards, one_fewer(lands, c), less(needed(cards, pool, p), wanted))
}

// Spec: MANA-1.3, no payment leaves a later one unpayable.
// Why: after one mana is made, a list can be paid for exactly if it could be.
#[verifier::spinoff_prover]
proof fn lemma_same_test(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    after_pool: Five<nat>,
    c: int,
    k: int,
    wanted: Option<int>,
    p: Seq<nat>,
    q: Seq<nat>,
)
    requires
        p.len() > 0,
        q.len() > 0,
        made(cards, lands, pool, after_pool, c, k, wanted, p),
        payable(cards, lands, needed(cards, pool, q)) ==> q.is_prefix_of(p),
        q[0] != p[0] ==> q.len() == 1 && !payable(cards, lands, needed(cards, pool, q)),
    ensures
        payable(cards, one_fewer(lands, c), needed(cards, after_pool, q)) == payable(
            cards,
            lands,
            needed(cards, pool, q),
        ),
{
    let fewer = one_fewer(lands, c);
    let now = needed(cards, pool, q);
    let then = needed(cards, after_pool, q);
    let accepted = payable(cards, lands, now);
    if q[0] == p[0] {
        lemma_same_first(cards, lands, pool, after_pool, c, k, wanted, p, q);
    } else {
        // Nothing is chosen yet and the plan starts elsewhere: refused both times.
        lemma_rest_made(cards[q[0] as int].cost, pool, after_pool, k);
        let x = rest(cards[q[0] as int].cost, pool);
        assert(q.drop_first() =~= Seq::empty());
        assert(now.pips =~= x.pips);
        assert(now == x);
        assert(then.pips =~= rest(cards[q[0] as int].cost, after_pool).pips);
        assert(then == rest(cards[q[0] as int].cost, after_pool));
        if payable(cards, fewer, then) {
            if x.pips.at(k) > 0 {
                lemma_add_land(cards, lands, c, Some(k), now);
            } else if x.generic > 0 {
                lemma_add_land(cards, lands, c, None, now);
            } else {
                assert(then == now);
                lemma_more_lands(cards, lands, c, now);
            }
        }
    }
}

// Spec: MANA-1.3, no payment leaves a later one unpayable.
// Why: a list that starts where the plan does asks for one mana less.
#[verifier::spinoff_prover]
proof fn lemma_same_first(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    after_pool: Five<nat>,
    c: int,
    k: int,
    wanted: Option<int>,
    p: Seq<nat>,
    q: Seq<nat>,
)
    requires
        p.len() > 0,
        q.len() > 0,
        q[0] == p[0],
        made(cards, lands, pool, after_pool, c, k, wanted, p),
        payable(cards, lands, needed(cards, pool, q)) ==> q.is_prefix_of(p),
    ensures
        payable(cards, one_fewer(lands, c), needed(cards, after_pool, q)) == payable(
            cards,
            lands,
            needed(cards, pool, q),
        ),
{
    let fewer = one_fewer(lands, c);
    let now = needed(cards, pool, q);
    let then = needed(cards, after_pool, q);
    let first = rest(cards[p[0] as int].cost, pool);
    lemma_rest_made(cards[p[0] as int].cost, pool, after_pool, k);
    if let Some(j) = wanted {
        assert(then.pips =~= less(now, wanted).pips);
        assert(now.pips.at(j) >= first.pips.at(j));
    } else {
        assert(first.pips.at(k) == 0);
        assert(then.pips =~= less(now, wanted).pips);
        assert(now.generic >= first.generic);
    }
    assert(then == less(now, wanted));
    if payable(cards, lands, now) {
        lemma_needed_prefix(cards, pool, q, p);
        let whole = needed(cards, pool, p);
        assert forall|i: int| 0 <= i < 5 implies #[trigger] then.pips.at(i) <= less(
            whole,
            wanted,
        ).pips.at(i) by {
            assert(now.pips.at(i) <= whole.pips.at(i));
        }
        lemma_payable_less(cards, fewer, less(whole, wanted), then);
    }
    if payable(cards, fewer, then) {
        lemma_add_land(cards, lands, c, wanted, now);
    }
}

// Spec: MANA-1.3, no payment leaves a later one unpayable.
// Why: after one mana is made, the same lists of creatures can be paid for.
proof fn lemma_walk_same(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    after_pool: Five<nat>,
    c: int,
    k: int,
    wanted: Option<int>,
    p: Seq<nat>,
    queue: Seq<nat>,
    chosen: Seq<nat>,
)
    requires
        p.len() > 0,
        made(cards, lands, pool, after_pool, c, k, wanted, p),
        walk(cards, lands, pool, queue, chosen) == p,
        chosen.len() == 0 || payable(cards, lands, needed(cards, pool, chosen)),
        chosen.len() > 0 ==> chosen[0] == p[0],
    ensures
        walk(cards, one_fewer(lands, c), after_pool, queue, chosen) == p,
    decreases queue.len(),
{
    if queue.len() > 0 {
        let q = chosen.push(queue[0]);
        let accepted = payable(cards, lands, needed(cards, pool, q));
        if accepted {
            lemma_walk_extends(cards, lands, pool, queue.drop_first(), q);
            assert(q.is_prefix_of(p));
            assert(q[0] == p.take(q.len() as int)[0]);
        }
        lemma_same_test(cards, lands, pool, after_pool, c, k, wanted, p, q);
        let next = if accepted {
            q
        } else {
            chosen
        };
        lemma_walk_same(
            cards,
            lands,
            pool,
            after_pool,
            c,
            k,
            wanted,
            p,
            queue.drop_first(),
            next,
        );
    }
}

// Spec: MANA-1.3
// Why: a land more refuses nothing.
proof fn lemma_more_lands(cards: Seq<Face>, lands: Seq<nat>, c: int, cost: ManaCost)
    requires
        0 <= c < lands.len(),
        lands[c] > 0,
        payable(cards, one_fewer(lands, c), cost),
    ensures
        payable(cards, lands, cost),
{
    let fewer = one_fewer(lands, c);
    let tap = choose|tap: Seq<nat>| within(tap, fewer) && #[trigger] lands_pay(cards, tap, cost);
    assert forall|d: int| 0 <= d < tap.len() implies #[trigger] tap[d] <= lands[d] by {
        assert(tap[d] <= fewer[d]);
    }
    assert(within(tap, lands));
}

// Spec: MANA-1.3
// Why: some land of a payment can be taken for the mana wanted, the rest still
// paying for the rest.
proof fn lemma_take_land(cards: Seq<Face>, lands: Seq<nat>, cost: ManaCost, k: Option<int>) -> (c:
    int)
    requires
        payable(cards, lands, cost),
        match k {
            Some(k) => 0 <= k < 5 && cost.pips.at(k) > 0,
            None => cost.generic > 0,
        },
    ensures
        0 <= c < cards.len(),
        lands.len() == cards.len(),
        lands[c] > 0,
        k matches Some(k) ==> makes(cards[c]).at(k),
        payable(cards, one_fewer(lands, c), less(cost, k)),
{
    let tap = choose|tap: Seq<nat>| within(tap, lands) && #[trigger] lands_pay(cards, tap, cost);
    let letters = choose|letters: Five<Seq<nat>>| assigns(cards, tap, cost, letters);
    let n = cards.len() as int;
    assert(letters.at(0).len() == n && letters.at(1).len() == n && letters.at(2).len() == n);
    assert(letters.at(3).len() == n && letters.at(4).len() == n);
    assert(letters.w == letters.at(0) && letters.u == letters.at(1) && letters.b == letters.at(2));
    assert(letters.r == letters.at(3) && letters.g == letters.at(4));
    let add = |x: Seq<nat>, y: Seq<nat>| Seq::new(n as nat, |i: int| x[i] + y[i]);
    let c = match k {
        Some(j) => {
            assert(total(letters.at(j)) == cost.pips.at(j));
            lemma_total_positive(letters.at(j))
        },
        None => {
            let wu = add(letters.w, letters.u);
            let wub = add(wu, letters.b);
            let wubr = add(wub, letters.r);
            let all = add(wubr, letters.g);
            lemma_total_add(letters.w, letters.u, wu);
            lemma_total_add(wu, letters.b, wub);
            lemma_total_add(wub, letters.r, wubr);
            lemma_total_add(wubr, letters.g, all);
            assert(total(letters.at(0)) == cost.pips.at(0));
            assert(total(letters.at(1)) == cost.pips.at(1));
            assert(total(letters.at(2)) == cost.pips.at(2));
            assert(total(letters.at(3)) == cost.pips.at(3));
            assert(total(letters.at(4)) == cost.pips.at(4));
            // Some land of the payment pays no letter.
            let free = Seq::new(
                n as nat,
                |i: int| if tap[i] > all[i] { (tap[i] - all[i]) as nat } else { 0nat },
            );
            assert forall|i: int| 0 <= i < n implies #[trigger] tap[i] == all[i] + free[i] by {
                assert(letters.w[i] + letters.u[i] + letters.b[i] + letters.r[i] + letters.g[i]
                    <= tap[i]);
            }
            lemma_total_add(all, free, tap);
            lemma_total_positive(free)
        },
    };
    assert(letters.w[c] + letters.u[c] + letters.b[c] + letters.r[c] + letters.g[c] <= tap[c]);
    let fewer = one_fewer(lands, c);
    let less_tap = tap.update(c, (tap[c] - 1) as nat);
    let after = less(cost, k);
    let taken = five(
        |i: int|
            if k == Some(i) {
                letters.at(i).update(c, (letters.at(i)[c] - 1) as nat)
            } else {
                letters.at(i)
            },
    );
    lemma_total_update(tap, c, (tap[c] - 1) as nat);
    assert forall|i: int| #![trigger taken.at(i)] 0 <= i < 5 implies {
        &&& taken.at(i).len() == cards.len()
        &&& total(taken.at(i)) == after.pips.at(i)
        &&& forall|d: int|
            0 <= d < cards.len() && #[trigger] taken.at(i)[d] > 0 ==> makes(cards[d]).at(i)
    } by {
        assert(letters.at(i).len() == n);
        assert(total(letters.at(i)) == cost.pips.at(i));
        if k == Some(i) {
            lemma_total_update(letters.at(i), c, (letters.at(i)[c] - 1) as nat);
        }
        assert forall|d: int| 0 <= d < cards.len() && #[trigger] taken.at(i)[d] > 0 implies makes(
            cards[d],
        ).at(i) by {
            assert(letters.at(i)[d] > 0);
        }
    }
    assert forall|d: int| 0 <= d < cards.len() implies taken.w[d] + taken.u[d] + taken.b[d]
        + taken.r[d] + taken.g[d] <= #[trigger] less_tap[d] by {
        assert(letters.w[d] + letters.u[d] + letters.b[d] + letters.r[d] + letters.g[d] <= tap[d]);
        assert(taken.w == taken.at(0) && taken.u == taken.at(1) && taken.b == taken.at(2));
        assert(taken.r == taken.at(3) && taken.g == taken.at(4));
    }
    assert(assigns(cards, less_tap, after, taken));
    assert(lands_pay(cards, less_tap, after));
    assert forall|d: int| 0 <= d < less_tap.len() implies #[trigger] less_tap[d] <= fewer[d] by {
        assert(tap[d] <= lands[d]);
    }
    assert(within(less_tap, fewer));
    assert(makes(cards[c]).at(match k {
        Some(j) => j,
        None => 0,
    }) || k is None) by {
        if let Some(j) = k {
            assert(letters.at(j)[c] > 0);
        }
    }
    c
}

// Spec: MANA-1.3
// Why: a land that serves is found.
proof fn lemma_serves_found(
    cards: Seq<Face>,
    lands: Seq<nat>,
    k: Option<int>,
    after: ManaCost,
    c: int,
    from: int,
)
    requires
        0 <= from <= c < cards.len(),
        serves(cards, lands, k, after, c),
    ensures
        first_land(cards, lands, k, after, from) is Some,
    decreases c - from,
{
    if !serves(cards, lands, k, after, from) {
        lemma_serves_found(cards, lands, k, after, c, from + 1);
    }
}

// ---- One creature cast. ----

// Spec: MANA-1.3
// Why: the listing of joined runs is their listings joined.
proof fn lemma_listing_joined<C>(a: Seq<(C, nat)>, b: Seq<(C, nat)>)
    ensures
        listing(a + b) == listing(a) + listing(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(listing(a) + listing(b) =~= listing(a));
    } else {
        lemma_listing_joined(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(listing(a + b) =~= listing(a) + listing(b));
    }
}

// Spec: MANA-1.3
// Why: casting a creature takes its first copy out of the candidates.
proof fn lemma_candidates_less(cards: Seq<Face>, hand: Seq<HandCard<nat>>, card: nat)
    requires
        card < cards.len(),
        !cards[card as int].land,
        copies_in(hand, card) > 0,
        candidates(cards, hand).contains(card),
    ensures
        ({
            let queue = candidates(cards, hand);
            let i = queue.index_of_first(card)->0;
            &&& queue.index_of_first(card) is Some
            &&& candidates(cards, without(hand, card)) == queue.remove(i)
        }),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let queue = candidates(cards, hand);
    let order = ranked(cards);
    lemma_ranked(cards);
    let old_runs = runs(cards, hand, order);
    let new_runs = runs(cards, without(hand, card), order);
    assert(queue =~= listing(old_runs));
    assert(candidates(cards, without(hand, card)) =~= listing(new_runs));
    lemma_without(hand, card);
    // The run of the card.
    queue.index_of_first_ensures(card);
    let i = queue.index_of_first(card)->0;
    lemma_listing_from(old_runs, i);
    let r = choose|r: int|
        0 <= r < old_runs.len() && (#[trigger] old_runs[r]).0 == listing(old_runs)[i]
            && old_runs[r].1 > 0;
    assert(order[r] == card);
    let front = old_runs.take(r);
    let back = old_runs.skip(r + 1);
    let count = copies_in(hand, card);
    assert(old_runs =~= front + seq![(card, count)] + back);
    assert forall|j: int| 0 <= j < new_runs.len() implies #[trigger] new_runs[j] == (front + seq![
        (card, (count - 1) as nat),
    ] + back)[j] by {
        if j != r {
            assert(order[j] != card);
            assert(HandCard::Known(order[j]) != HandCard::Known(card));
        }
    }
    assert(new_runs =~= front + seq![(card, (count - 1) as nat)] + back);
    lemma_listing_joined(front, seq![(card, count)]);
    lemma_listing_joined(front + seq![(card, count)], back);
    lemma_listing_joined(front, seq![(card, (count - 1) as nat)]);
    lemma_listing_joined(front + seq![(card, (count - 1) as nat)], back);
    reveal_with_fuel(listing, 2);
    let one = seq![(card, count)];
    let fewer = seq![(card, (count - 1) as nat)];
    assert(one.drop_last() =~= Seq::empty());
    assert(fewer.drop_last() =~= Seq::empty());
    assert(listing(one) =~= Seq::new(count, |x: int| card));
    assert(listing(fewer) =~= Seq::new((count - 1) as nat, |x: int| card));
    let ahead = listing(front);
    // Nothing ahead of the run is the card, so the first copy starts it.
    assert forall|j: int| 0 <= j < ahead.len() implies #[trigger] ahead[j] != card by {
        lemma_listing_from(front, j);
        let s = choose|s: int|
            0 <= s < front.len() && (#[trigger] front[s]).0 == listing(front)[j] && front[s].1 > 0;
        assert(front[s].0 == order[s]);
        assert(order[s] != order[r]);
    }
    assert(queue =~= ahead + listing(one) + listing(back));
    assert(queue[ahead.len() as int] == card);
    assert(i == ahead.len()) by {
        if i < ahead.len() {
            assert(queue[i] == ahead[i]);
        }
    }
    assert(queue.remove(i) =~= ahead + listing(fewer) + listing(back));
}

// Spec: MANA-1.3
// Why: once the first creature's cost is what the pool holds, the lands pay for
// the others alone.
proof fn lemma_walk_shift(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    first: nat,
    queue: Seq<nat>,
    chosen: Seq<nat>,
)
    requires
        rest(cards[first as int].cost, pool) == ManaCost::zero(),
    ensures
        walk(cards, lands, pool, queue, seq![first] + chosen) == seq![first] + walk(
            cards,
            lands,
            no_mana(),
            queue,
            chosen,
        ),
    decreases queue.len(),
{
    if queue.len() > 0 {
        let q = chosen.push(queue[0]);
        let whole = (seq![first] + chosen).push(queue[0]);
        assert(whole =~= seq![first] + q);
        assert(whole.drop_first() =~= q);
        assert(needed(cards, pool, whole).pips =~= together(cards, q).pips);
        lemma_needed_empty(cards, q);
        assert(needed(cards, pool, whole) == needed(cards, no_mana(), q));
        if payable(cards, lands, needed(cards, no_mana(), q)) {
            lemma_walk_shift(cards, lands, pool, first, queue.drop_first(), q);
        } else {
            lemma_walk_shift(cards, lands, pool, first, queue.drop_first(), chosen);
        }
    }
}

// Spec: MANA-1.3
// Why: with an empty pool, the lands pay for the whole list.
proof fn lemma_needed_empty(cards: Seq<Face>, list: Seq<nat>)
    ensures
        needed(cards, no_mana(), list) == together(cards, list),
{
    if list.len() > 0 {
        let cost = cards[list[0] as int].cost;
        assert(rest(cost, no_mana()).pips =~= cost.pips);
        assert(rest(cost, no_mana()) == cost);
    }
}

// Spec: MANA-1.3, no payment leaves a later one unpayable.
// Why: after the first creature is cast, the plan is the rest of it.
proof fn lemma_walk_after_cast(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    queue: Seq<nat>,
    p: Seq<nat>,
    i: int,
)
    requires
        p.len() > 0,
        walk(cards, lands, pool, queue, Seq::empty()) == p,
        rest(cards[p[0] as int].cost, pool) == ManaCost::zero(),
        0 <= i < queue.len(),
        queue[i] == p[0],
        forall|j: int| 0 <= j < i ==> #[trigger] queue[j] != p[0],
    ensures
        walk(cards, lands, no_mana(), queue.remove(i), Seq::empty()) == p.drop_first(),
    decreases queue.len(),
{
    let x = queue[0];
    let q = Seq::<nat>::empty().push(x);
    assert(q.drop_first() =~= Seq::empty());
    let tail = queue.drop_first();
    lemma_walk_extends(cards, lands, pool, queue, Seq::empty());
    let alone = seq![p[0]];
    assert(alone =~= p.take(1));
    lemma_needed_prefix(cards, pool, alone, p);
    lemma_payable_less(cards, lands, needed(cards, pool, p), needed(cards, pool, alone));
    if payable(cards, lands, needed(cards, pool, q)) {
        lemma_walk_extends(cards, lands, pool, tail, q);
        assert(x == p.take(1)[0]);
        assert(i == 0) by {
            if i > 0 {
                assert(queue[0] != p[0]);
            }
        }
        assert(queue.remove(0) =~= tail);
        assert(q =~= seq![p[0]] + Seq::empty());
        lemma_walk_shift(cards, lands, pool, p[0], tail, Seq::empty());
        assert(p.drop_first() =~= walk(cards, lands, no_mana(), tail, Seq::empty()));
    } else {
        assert(x != p[0]) by {
            if x == p[0] {
                assert(q =~= alone);
            }
        }
        assert forall|j: int| 0 <= j < i - 1 implies #[trigger] tail[j] != p[0] by {
            assert(queue[j + 1] != p[0]);
        }
        lemma_walk_after_cast(cards, lands, pool, tail, p, i - 1);
        let after = queue.remove(i);
        assert(after[0] == x);
        assert(after.drop_first() =~= tail.remove(i - 1));
        lemma_needed_empty(cards, q);
        assert(together(cards, q).pips =~= cards[x as int].cost.pips);
        assert(together(cards, q) == cards[x as int].cost);
        let left = rest(cards[x as int].cost, pool);
        assert(needed(cards, pool, q).pips =~= left.pips);
        if payable(cards, lands, needed(cards, no_mana(), q)) {
            lemma_payable_less(
                cards,
                lands,
                needed(cards, no_mana(), q),
                needed(cards, pool, q),
            );
        }
    }
}

// Spec: MANA-1.3
// Why: a land is worth picking only if one is held.
proof fn lemma_best_land_none(v: Sight, w: Sight, upto: nat)
    requires
        w.cards == v.cards,
        forall|c: nat|
            c < v.cards.len() && v.cards[c as int].land ==> #[trigger] copies_in(w.my_hand, c)
                == copies_in(v.my_hand, c),
        best_land(v, upto) is None,
    ensures
        best_land(w, upto) is None,
    decreases upto,
{
    if upto > 0 {
        lemma_best_land_none(v, w, (upto - 1) as nat);
    }
}

// Spec: MANA-1.3
// Why: casting a creature makes no land wanted.
proof fn lemma_still_no_land(s: State, t: State, card: nat)
    requires
        card < s.cards.len(),
        !s.cards[card as int].land,
        copies_in(s.me.hand, card) > 0,
        candidates(s.cards, s.me.hand).contains(card),
        t == (State {
            me: Player {
                hand: without(s.me.hand, card),
                battlefield: s.me.battlefield.push(arriving(card)),
                pool: t.me.pool,
                ..s.me
            },
            ..s
        }),
        land_play(view(s)) is None,
    ensures
        land_play(view(t)) is None,
        untapped_lands(s.cards, t.me.battlefield) == untapped_lands(s.cards, s.me.battlefield),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let v = view(s);
    let w = view(t);
    assert forall|c: int| 0 <= c < s.cards.len() implies #[trigger] untapped_lands(
        s.cards,
        t.me.battlefield,
    )[c] == untapped_lands(s.cards, s.me.battlefield)[c] by {
        lemma_filter_added(s.me.battlefield, arriving(card), untapped_card(c));
    }
    assert(untapped_lands(s.cards, t.me.battlefield) =~= untapped_lands(
        s.cards,
        s.me.battlefield,
    ));
    if casting_begun(v) {
        let i = choose|i: int|
            0 <= i < v.my_battlefield.len() && (#[trigger] v.my_battlefield[i]).tapped
                && v.cards[v.my_battlefield[i].card as int].land;
        assert(w.my_battlefield[i] == v.my_battlefield[i]);
    } else if v.my_lands_played < v.my_land_allowance {
        if land_wanted(v) {
            lemma_without(s.me.hand, card);
            assert forall|c: nat|
                c < v.cards.len() && v.cards[c as int].land implies #[trigger] copies_in(
                w.my_hand,
                c,
            ) == copies_in(v.my_hand, c) by {
                assert(HandCard::Known(c) != HandCard::Known(card));
            }
            lemma_best_land_none(v, w, v.cards.len());
        } else {
            lemma_candidates_less(s.cards, s.me.hand, card);
            let queue = candidates(s.cards, s.me.hand);
            let i = queue.index_of_first(card)->0;
            queue.index_of_first_ensures(card);
            let fewer = queue.remove(i);
            let lands = untapped_lands(s.cards, s.me.battlefield);
            lemma_together_joined(s.cards, queue.take(i), queue.skip(i));
            lemma_together_joined(s.cards, queue.take(i), queue.skip(i + 1));
            assert(queue =~= queue.take(i) + queue.skip(i));
            assert(fewer =~= queue.take(i) + queue.skip(i + 1));
            assert(queue.skip(i).drop_first() =~= queue.skip(i + 1));
            let held = together(s.cards, queue);
            let left = together(s.cards, fewer);
            assert forall|k: int| 0 <= k < 5 implies #[trigger] left.pips.at(k) <= held.pips.at(
                k,
            ) by {}
            lemma_payable_less(s.cards, lands, held, left);
            assert(!land_wanted(w));
        }
    }
}

// ---- All that is chosen. ----

/// Between two creatures: the second main phase, nothing to play first, and no
/// mana in the pool but what goes to the first creature of the plan.
spec fn lined_up(s: State) -> bool {
    let p = plan(view(s));
    &&& every_ability_taps(s.cards)
    &&& s.turn >= 1
    &&& s.phase is SecondMain
    &&& land_play(view(s)) is None
    &&& p.len() > 0 ==> {
        let cost = s.cards[p[0] as int].cost;
        mana_total(s.me.pool) + rest(cost, s.me.pool).total() == cost.total()
    }
}

// Spec: MANA-1.3, no payment leaves a later one unpayable.
// Why: after the mana the strategy makes, the plan is the same.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_make_mana(s: State)
    requires
        lined_up(s),
        plan(view(s)).len() > 0,
        rest(s.cards[plan(view(s))[0] as int].cost, s.me.pool).total() > 0,
        legal(s, casting(view(s), plan(view(s)))),
    ensures
        ({
            let p = plan(view(s));
            let m = casting(view(s), p);
            &&& !(m is Cast) && !(m is Pass)
            &&& apply(s, m) matches Step::Next(t) && lined_up(t) && plan(view(t)) == p
        }),
{
    let v = view(s);
    let p = plan(v);
    let lands = untapped_lands(v.cards, v.my_battlefield);
    let queue = candidates(v.cards, v.my_hand);
    let card = p[0];
    let cost = v.cards[card as int].cost;
    let left = rest(cost, v.my_pool);
    let m = casting(v, p);
    lemma_planned(v);
    lemma_walk_extends(v.cards, lands, v.my_pool, queue, Seq::empty());
    let k = wanted_colour(left, 0);
    reveal_with_fuel(wanted_colour, 6);
    let whole = needed(v.cards, v.my_pool, p);
    let after = less(whole, k);
    assert(whole.generic >= left.generic);
    assert forall|i: int| 0 <= i < 5 implies #[trigger] whole.pips.at(i) >= left.pips.at(i) by {}
    assert(match k {
        Some(j) => 0 <= j < 5 && left.pips.at(j) > 0,
        None => left.generic > 0 && forall|j: int|
            0 <= j < 5 ==> #[trigger] left.pips.at(j) == 0,
    }) by {
        if k is None {
            assert(left.pips.at(0) == 0 && left.pips.at(1) == 0 && left.pips.at(2) == 0);
            assert(left.pips.at(3) == 0 && left.pips.at(4) == 0);
        }
    }
    if let Some(j) = k {
        assert(whole.pips.at(j) >= left.pips.at(j));
    }
    let serving = lemma_take_land(v.cards, lands, whole, k);
    lemma_serves_found(v.cards, lands, k, after, serving, 0);
    lemma_first_land(v.cards, lands, k, after, 0);
    let c = first_land(v.cards, lands, k, after, 0)->0;
    assert(v.cards[c].land && meets(makes(v.cards[c]), any_colour()));
    let colour = match k {
        Some(j) => j,
        None => first_made(makes(v.cards[c]), 0),
    };
    if k is None {
        let mk = makes(v.cards[c]);
        assert(exists|j: int| 0 <= j < 5 && #[trigger] mk.at(j)) by {
            assert(mk.at(0) || mk.at(1) || mk.at(2) || mk.at(3) || mk.at(4));
        }
        lemma_first_made(mk, 0);
    }
    let found = v.my_battlefield.filter(untapped_card(c));
    assert(lands[c] == found.len());
    assert(exists|i: int|
        0 <= i < v.my_battlefield.len() && !(#[trigger] v.my_battlefield[i]).tapped
            && v.my_battlefield[i].card == c) by {
        broadcast use group_filter_ensures;

        let x = found[0];
        assert(untapped_card(c)(x));
        v.my_battlefield.lemma_filter_contains_rev(untapped_card(c), x);
        let i = choose|i: int| 0 <= i < v.my_battlefield.len() && v.my_battlefield[i] == x;
        assert(!v.my_battlefield[i].tapped && v.my_battlefield[i].card == c);
    }
    lemma_first_untapped(v.my_battlefield, c, 0);
    let place = first_untapped(v.my_battlefield, c, 0);
    assert(m == Move::Activate(place as nat, colour as nat, no_mana()));
    lemma_move_counts(s, m);
    lemma_tapping_cost();
    assert(ability(s, place, colour) == Some(tapping()));
    let t = apply(s, m)->Next_0;
    assert forall|i: int| 0 <= i < 5 implies #[trigger] t.me.pool.at(i) == s.me.pool.at(i) + if i
        == colour {
        1nat
    } else {
        0
    } by {
        assert(no_mana().at(i) == 0);
    }
    let tapped = Permanent { tapped: true, ..s.me.battlefield[place] };
    assert(t.me.battlefield =~= s.me.battlefield.update(place, tapped));
    assert(t.me.hand == s.me.hand);
    assert(made(v.cards, lands, v.my_pool, t.me.pool, c, colour, k, p));
    lemma_walk_same(
        v.cards,
        lands,
        v.my_pool,
        t.me.pool,
        c,
        colour,
        k,
        p,
        queue,
        Seq::empty(),
    );
    assert forall|d: int| 0 <= d < s.cards.len() implies #[trigger] untapped_lands(
        s.cards,
        t.me.battlefield,
    )[d] == one_fewer(lands, c)[d] by {
        lemma_filter_update(s.me.battlefield, place, tapped, untapped_card(d));
    }
    assert(untapped_lands(s.cards, t.me.battlefield) =~= one_fewer(lands, c));
    assert(plan(view(t)) == p);
    assert(view(t).my_battlefield[place] == tapped);
    assert(casting_begun(view(t)));
    lemma_rest_made(cost, v.my_pool, t.me.pool, colour);
    assert(rest(cost, t.me.pool).total() + 1 == left.total()) by {
        if k is None {
            assert(left.pips.at(colour) == 0);
        }
    }
}

// Spec: MANA-1.3
// Why: each move towards the plan keeps it, or casts its first creature.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cast_all(s: State)
    requires
        lined_up(s),
    ensures
        cast_by(s) == plan(view(s)),
    decreases count(s),
{
    let v = view(s);
    let p = plan(v);
    if p.len() == 0 {
        assert(choice(v) is Pass);
        assert(p =~= Seq::empty());
        return;
    }
    let lands = untapped_lands(v.cards, v.my_battlefield);
    let queue = candidates(v.cards, v.my_hand);
    let card = p[0];
    let cost = v.cards[card as int].cost;
    let left = rest(cost, v.my_pool);
    let m = casting(v, p);
    assert(choice(v) == m);
    lemma_planned(v);
    lemma_legal_casting(s);
    lemma_walk_extends(v.cards, lands, v.my_pool, queue, Seq::empty());
    if left.total() == 0 {
        lemma_move_counts(s, m);
        lemma_cast_first(s);
        let t = apply(s, m)->Next_0;
        lemma_cast_all(t);
        assert(seq![card] + p.drop_first() =~= p);
    } else {
        lemma_move_counts(s, m);
        lemma_make_mana(s);
        let t = apply(s, m)->Next_0;
        lemma_cast_all(t);
        assert(Seq::<nat>::empty() + p =~= p);
    }
}

// Spec: MANA-1.3
// Why: casting the first creature of the plan leaves the rest of it.
proof fn lemma_cast_first(s: State)
    requires
        lined_up(s),
        plan(view(s)).len() > 0,
        rest(s.cards[plan(view(s))[0] as int].cost, s.me.pool).total() == 0,
        legal(s, casting(view(s), plan(view(s)))),
    ensures
        ({
            let p = plan(view(s));
            let m = casting(view(s), p);
            &&& m matches Move::Cast(card, _) && card == p[0]
            &&& apply(s, m) matches Step::Next(t) && lined_up(t) && plan(view(t)) == p.drop_first()
        }),
{
    let v = view(s);
    let p = plan(v);
    let lands = untapped_lands(v.cards, v.my_battlefield);
    let queue = candidates(v.cards, v.my_hand);
    let card = p[0];
    let cost = v.cards[card as int].cost;
    let left = rest(cost, v.my_pool);
    let m = casting(v, p);
    lemma_planned(v);
    lemma_spending(v.my_pool, cost);
    let spend = spending(v.my_pool, cost);
    assert(spend.at(0) <= v.my_pool.at(0) && spend.at(1) <= v.my_pool.at(1));
    assert(spend.at(2) <= v.my_pool.at(2) && spend.at(3) <= v.my_pool.at(3));
    assert(spend.at(4) <= v.my_pool.at(4));
    lemma_casting_cost(s.cards[card as int]);
    let t = apply(s, m)->Next_0;
    assert(t.me.pool =~= no_mana());
    assert(t.me.hand == without(s.me.hand, card));
    assert(t.me.battlefield =~= s.me.battlefield.push(arriving(card)));
    lemma_walk_from(v.cards, lands, v.my_pool, queue, Seq::empty(), 0);
    assert(queue.contains(card));
    lemma_still_no_land(s, t, card);
    lemma_candidates_less(v.cards, v.my_hand, card);
    let i = queue.index_of_first(card)->0;
    queue.index_of_first_ensures(card);
    assert(left.pips =~= ManaCost::zero().pips) by {
        assert(left.pips.at(0) == 0 && left.pips.at(1) == 0 && left.pips.at(2) == 0);
        assert(left.pips.at(3) == 0 && left.pips.at(4) == 0);
    }
    assert(left == ManaCost::zero());
    lemma_walk_after_cast(v.cards, lands, v.my_pool, queue, p, i);
    assert(plan(view(t)) == p.drop_first());
    if p.len() > 1 {
        let next = s.cards[p[1] as int].cost;
        assert(rest(next, no_mana()).pips =~= next.pips);
    }
}

// Spec: MANA-1.3
// Why: from an empty pool, the plan is all cast.
pub proof fn lemma_casts_plan(s: State)
    requires
        every_ability_taps(s.cards),
        s.turn >= 1,
        s.phase is SecondMain,
        s.me.pool == no_mana(),
        !(choice(view(s)) is PlayLand),
    ensures
        cast_by(s) == plan(view(s)),
{
    let v = view(s);
    let p = plan(v);
    lemma_best_land(v, v.cards.len());
    if p.len() > 0 {
        let cost = s.cards[p[0] as int].cost;
        assert(rest(cost, no_mana()).pips =~= cost.pips);
    }
    lemma_cast_all(s);
}

} // verus!
