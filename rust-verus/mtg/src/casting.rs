//! Why the strategy casts all it chooses (MANA-1.3): the mana it makes for one
//! creature never leaves a later one unpayable.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::choices::*;
#[cfg(verus_only)]
use crate::counting::lemma_move_counts;
#[cfg(verus_only)]
use crate::deck::listing;
#[cfg(verus_only)]
use crate::deck_list::*;
#[cfg(verus_only)]
use crate::greedy::{lemma_first, runs};
#[cfg(verus_only)]
use crate::invariants::*;
#[cfg(verus_only)]
use crate::legality::*;
#[cfg(verus_only)]
use crate::mana::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::statements::{cast_by, resolved, single_mana};
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use crate::sums::*;
#[cfg(verus_only)]
use turn_game::Side;
#[cfg(verus_only)]
use turn_game::spec::{lower, Step};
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
pub proof fn lemma_payable_less(colours: Seq<Five<bool>>, lands: Seq<nat>, more: ManaCost, less: ManaCost)
    requires
        payable(colours, lands, more),
        less.generic <= more.generic,
        forall|k: int| 0 <= k < 5 ==> #[trigger] less.pips.at(k) <= more.pips.at(k),
    ensures
        payable(colours, lands, less),
{
    assert(less.pips.at(0) <= more.pips.at(0) && less.pips.at(1) <= more.pips.at(1));
    assert(less.pips.at(2) <= more.pips.at(2) && less.pips.at(3) <= more.pips.at(3));
    assert(less.pips.at(4) <= more.pips.at(4));
    lemma_payable_is_hall(colours, lands, more);
    lemma_less_demanding(colours, lands, more, less);
    lemma_payable_is_hall(colours, lands, less);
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

/// Whether the lands pay for `list` and what is held back.
pub open spec fn affords(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    held: ManaCost,
    list: Seq<nat>,
) -> bool {
    payable(colours_of(cards), lands, needed(cards, pool, list).add(held))
}

// Spec: MANA-1.3
// Why: the walk only adds to what it has chosen.
pub proof fn lemma_walk_extends(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    held: ManaCost,
    queue: Seq<nat>,
    chosen: Seq<nat>,
)
    requires
        chosen.len() == 0 || affords(cards, lands, pool, held, chosen),
    ensures
        ({
            let result = walk(cards, lands, pool, held, queue, chosen);
            &&& chosen.is_prefix_of(result)
            &&& result.len() == 0 || affords(cards, lands, pool, held, result)
            &&& forall|i: int|
                chosen.len() <= i < result.len() ==> queue.contains(#[trigger] result[i])
        }),
    decreases queue.len(),
{
    let result = walk(cards, lands, pool, held, queue, chosen);
    if queue.len() > 0 {
        let more = chosen.push(queue[0]);
        let next = if affords(cards, lands, pool, held, more) {
            more
        } else {
            chosen
        };
        lemma_walk_extends(cards, lands, pool, held, queue.drop_first(), next);
        assert(result == walk(cards, lands, pool, held, queue.drop_first(), next));
        assert(next.is_prefix_of(result));
        assert forall|i: int| 0 <= i < chosen.len() implies chosen[i] == result[i] by {
            assert(result.take(next.len() as int)[i] == next[i]);
        }
        assert(chosen =~= result.take(chosen.len() as int));
        assert forall|i: int| chosen.len() <= i < result.len() implies queue.contains(
            #[trigger] result[i],
        ) by {
            if i < next.len() {
                assert(result.take(next.len() as int)[i] == next[i]);
                assert(result[i] == queue[0]);
            } else {
                let j = choose|j: int|
                    0 <= j < queue.drop_first().len() && queue.drop_first()[j] == result[i];
                assert(queue[j + 1] == result[i]);
            }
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
spec fn made_one(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    held: ManaCost,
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
    &&& colours_of(cards)[c].at(k)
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
    &&& payable(
        colours_of(cards),
        one_fewer(lands, c),
        less(needed(cards, pool, p).add(held), wanted),
    )
}

// Spec: MANA-1.3, no payment leaves a later one unpayable.
// Why: after one mana is made, a list can be paid for exactly if it could be.
#[verifier::spinoff_prover]
proof fn lemma_same_test(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    held: ManaCost,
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
        made_one(cards, lands, pool, held, after_pool, c, k, wanted, p),
        affords(cards, lands, pool, held, q) ==> q.is_prefix_of(p),
        q[0] != p[0] ==> q.len() == 1 && !affords(cards, lands, pool, held, q),
    ensures
        affords(cards, one_fewer(lands, c), after_pool, held, q) == affords(
            cards,
            lands,
            pool,
            held,
            q,
        ),
{
    let colours = colours_of(cards);
    let fewer = one_fewer(lands, c);
    let now = needed(cards, pool, q).add(held);
    let then = needed(cards, after_pool, q).add(held);
    if q[0] == p[0] {
        lemma_same_first(cards, lands, pool, held, after_pool, c, k, wanted, p, q);
    } else {
        // Nothing is chosen yet and the plan starts elsewhere: refused both times.
        lemma_rest_made(cards[q[0] as int].cost, pool, after_pool, k);
        let x = rest(cards[q[0] as int].cost, pool);
        let y = rest(cards[q[0] as int].cost, after_pool);
        assert(q.drop_first() =~= Seq::empty());
        assert(needed(cards, pool, q).pips =~= x.pips);
        assert(needed(cards, after_pool, q).pips =~= y.pips);
        assert(now == x.add(held) && then == y.add(held));
        if payable(colours, fewer, then) {
            if x.pips.at(k) > 0 {
                assert(then.pips =~= less(now, Some(k)).pips);
                lemma_add_land(colours, lands, c, Some(k), now);
            } else if x.generic > 0 {
                assert(then.pips =~= less(now, None).pips);
                lemma_add_land(colours, lands, c, None, now);
            } else {
                assert(then == now);
                lemma_more_lands(colours, lands, c, now);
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
    held: ManaCost,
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
        made_one(cards, lands, pool, held, after_pool, c, k, wanted, p),
        affords(cards, lands, pool, held, q) ==> q.is_prefix_of(p),
    ensures
        affords(cards, one_fewer(lands, c), after_pool, held, q) == affords(
            cards,
            lands,
            pool,
            held,
            q,
        ),
{
    let colours = colours_of(cards);
    let fewer = one_fewer(lands, c);
    let now = needed(cards, pool, q).add(held);
    let then = needed(cards, after_pool, q).add(held);
    let first = rest(cards[p[0] as int].cost, pool);
    lemma_rest_made(cards[p[0] as int].cost, pool, after_pool, k);
    if let Some(j) = wanted {
        assert(now.pips.at(j) >= first.pips.at(j));
    } else {
        assert(first.pips.at(k) == 0);
        assert(now.generic >= first.generic);
    }
    assert(then.pips =~= less(now, wanted).pips);
    assert(then == less(now, wanted));
    if payable(colours, lands, now) {
        lemma_needed_prefix(cards, pool, q, p);
        let whole = needed(cards, pool, p).add(held);
        assert forall|i: int| 0 <= i < 5 implies #[trigger] then.pips.at(i) <= less(
            whole,
            wanted,
        ).pips.at(i) by {
            assert(needed(cards, pool, q).pips.at(i) <= needed(cards, pool, p).pips.at(i));
        }
        lemma_payable_less(colours, fewer, less(whole, wanted), then);
    }
    if payable(colours, fewer, then) {
        lemma_add_land(colours, lands, c, wanted, now);
    }
}

// Spec: MANA-1.3, no payment leaves a later one unpayable.
// Why: after one mana is made, the same lists of creatures can be paid for.
proof fn lemma_walk_same(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    held: ManaCost,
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
        made_one(cards, lands, pool, held, after_pool, c, k, wanted, p),
        walk(cards, lands, pool, held, queue, chosen) == p,
        chosen.len() == 0 || affords(cards, lands, pool, held, chosen),
        chosen.len() > 0 ==> chosen[0] == p[0],
    ensures
        walk(cards, one_fewer(lands, c), after_pool, held, queue, chosen) == p,
    decreases queue.len(),
{
    if queue.len() > 0 {
        let q = chosen.push(queue[0]);
        let accepted = affords(cards, lands, pool, held, q);
        if accepted {
            lemma_walk_extends(cards, lands, pool, held, queue.drop_first(), q);
            assert(q.is_prefix_of(p));
            assert(q[0] == p.take(q.len() as int)[0]);
        }
        lemma_same_test(cards, lands, pool, held, after_pool, c, k, wanted, p, q);
        let next = if accepted {
            q
        } else {
            chosen
        };
        lemma_walk_same(
            cards,
            lands,
            pool,
            held,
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
proof fn lemma_more_lands(colours: Seq<Five<bool>>, lands: Seq<nat>, c: int, cost: ManaCost)
    requires
        0 <= c < lands.len(),
        lands[c] > 0,
        payable(colours, one_fewer(lands, c), cost),
    ensures
        payable(colours, lands, cost),
{
    let fewer = one_fewer(lands, c);
    let tap = choose|tap: Seq<nat>| within(tap, fewer) && #[trigger] lands_pay(colours, tap, cost);
    assert forall|d: int| 0 <= d < tap.len() implies #[trigger] tap[d] <= lands[d] by {
        assert(tap[d] <= fewer[d]);
    }
    assert(within(tap, lands));
}

// Spec: MANA-1.3
// Why: some land of a payment can be taken for the mana wanted, the rest still
// paying for the rest.
proof fn lemma_take_land(colours: Seq<Five<bool>>, lands: Seq<nat>, cost: ManaCost, k: Option<int>) -> (c:
    int)
    requires
        payable(colours, lands, cost),
        match k {
            Some(k) => 0 <= k < 5 && cost.pips.at(k) > 0,
            None => cost.generic > 0,
        },
    ensures
        0 <= c < colours.len(),
        lands.len() == colours.len(),
        lands[c] > 0,
        k matches Some(k) ==> colours[c].at(k),
        payable(colours, one_fewer(lands, c), less(cost, k)),
{
    let tap = choose|tap: Seq<nat>| within(tap, lands) && #[trigger] lands_pay(colours, tap, cost);
    let letters = choose|letters: Five<Seq<nat>>| assigns(colours, tap, cost, letters);
    let n = colours.len() as int;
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
        &&& taken.at(i).len() == colours.len()
        &&& total(taken.at(i)) == after.pips.at(i)
        &&& forall|d: int|
            0 <= d < colours.len() && #[trigger] taken.at(i)[d] > 0 ==> colours[d].at(i)
    } by {
        assert(letters.at(i).len() == n);
        assert(total(letters.at(i)) == cost.pips.at(i));
        if k == Some(i) {
            lemma_total_update(letters.at(i), c, (letters.at(i)[c] - 1) as nat);
        }
        assert forall|d: int| 0 <= d < colours.len() && #[trigger] taken.at(i)[d] > 0 implies colours[d].at(i) by {
            assert(letters.at(i)[d] > 0);
        }
    }
    assert forall|d: int| 0 <= d < colours.len() implies taken.w[d] + taken.u[d] + taken.b[d]
        + taken.r[d] + taken.g[d] <= #[trigger] less_tap[d] by {
        assert(letters.w[d] + letters.u[d] + letters.b[d] + letters.r[d] + letters.g[d] <= tap[d]);
        assert(taken.w == taken.at(0) && taken.u == taken.at(1) && taken.b == taken.at(2));
        assert(taken.r == taken.at(3) && taken.g == taken.at(4));
    }
    assert(assigns(colours, less_tap, after, taken));
    assert(lands_pay(colours, less_tap, after));
    assert forall|d: int| 0 <= d < less_tap.len() implies #[trigger] less_tap[d] <= fewer[d] by {
        assert(tap[d] <= lands[d]);
    }
    assert(within(less_tap, fewer));
    if let Some(j) = k {
        assert(letters.at(j)[c] > 0);
    }
    c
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
        cards[card as int].kind is Creature,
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
    held: ManaCost,
    first: nat,
    queue: Seq<nat>,
    chosen: Seq<nat>,
)
    requires
        rest(cards[first as int].cost, pool) == ManaCost::zero(),
    ensures
        walk(cards, lands, pool, held, queue, seq![first] + chosen) == seq![first] + walk(
            cards,
            lands,
            no_mana(),
            held,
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
        if affords(cards, lands, no_mana(), held, q) {
            lemma_walk_shift(cards, lands, pool, held, first, queue.drop_first(), q);
        } else {
            lemma_walk_shift(cards, lands, pool, held, first, queue.drop_first(), chosen);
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
    held: ManaCost,
    queue: Seq<nat>,
    p: Seq<nat>,
    i: int,
)
    requires
        p.len() > 0,
        walk(cards, lands, pool, held, queue, Seq::empty()) == p,
        rest(cards[p[0] as int].cost, pool) == ManaCost::zero(),
        0 <= i < queue.len(),
        queue[i] == p[0],
        forall|j: int| 0 <= j < i ==> #[trigger] queue[j] != p[0],
    ensures
        walk(cards, lands, no_mana(), held, queue.remove(i), Seq::empty()) == p.drop_first(),
    decreases queue.len(),
{
    let colours = colours_of(cards);
    let x = queue[0];
    let q = Seq::<nat>::empty().push(x);
    assert(q.drop_first() =~= Seq::empty());
    let tail = queue.drop_first();
    lemma_walk_extends(cards, lands, pool, held, queue, Seq::empty());
    let alone = seq![p[0]];
    assert(alone =~= p.take(1));
    lemma_needed_prefix(cards, pool, alone, p);
    lemma_payable_less(
        colours,
        lands,
        needed(cards, pool, p).add(held),
        needed(cards, pool, alone).add(held),
    );
    if affords(cards, lands, pool, held, q) {
        lemma_walk_extends(cards, lands, pool, held, tail, q);
        assert(x == p.take(1)[0]);
        assert(i == 0) by {
            if i > 0 {
                assert(queue[0] != p[0]);
            }
        }
        assert(queue.remove(0) =~= tail);
        assert(q =~= seq![p[0]] + Seq::empty());
        lemma_walk_shift(cards, lands, pool, held, p[0], tail, Seq::empty());
        assert(p.drop_first() =~= walk(cards, lands, no_mana(), held, tail, Seq::empty()));
    } else {
        assert(x != p[0]) by {
            if x == p[0] {
                assert(q =~= alone);
            }
        }
        assert forall|j: int| 0 <= j < i - 1 implies #[trigger] tail[j] != p[0] by {
            assert(queue[j + 1] != p[0]);
        }
        lemma_walk_after_cast(cards, lands, pool, held, tail, p, i - 1);
        let after = queue.remove(i);
        assert(after[0] == x);
        assert(after.drop_first() =~= tail.remove(i - 1));
        lemma_needed_empty(cards, q);
        assert(together(cards, q).pips =~= cards[x as int].cost.pips);
        assert(together(cards, q) == cards[x as int].cost);
        let left = rest(cards[x as int].cost, pool);
        assert(needed(cards, pool, q).pips =~= left.pips);
        if affords(cards, lands, no_mana(), held, q) {
            lemma_payable_less(
                colours,
                lands,
                needed(cards, no_mana(), q).add(held),
                needed(cards, pool, q).add(held),
            );
        }
    }
}

// ---- All that is chosen. ----

// Spec: MANA-1.3
// Why: tapping a land leaves one fewer of its card untapped.
pub proof fn lemma_filter_update<A>(v: Seq<A>, i: int, x: A, holds: spec_fn(A) -> bool)
    requires
        0 <= i < v.len(),
    ensures
        v.update(i, x).filter(holds).len() + (if holds(v[i]) {
            1nat
        } else {
            0
        }) == v.filter(holds).len() + (if holds(x) {
            1nat
        } else {
            0
        }),
    decreases v.len(),
{
    reveal(Seq::filter);
    let w = v.update(i, x);
    if i == v.len() - 1 {
        assert(w.drop_last() =~= v.drop_last());
    } else {
        lemma_filter_update(v.drop_last(), i, x, holds);
        assert(w.drop_last() =~= v.drop_last().update(i, x));
    }
}

// Spec: MANA-1.3
// Why: casting a creature kills nothing, so nothing leaves.
pub proof fn lemma_nothing_dies(cards: Seq<Face>, p: Player)
    requires
        all_alive(cards, p.battlefield),
    ensures
        bury(cards, p) == p,
{
    let lives = |x: Permanent<nat>| !dies(cards, x);
    let died = |x: Permanent<nat>| dies(cards, x);
    lemma_filter_kept(p.battlefield, lives, died);
    assert(p.graveyard + Seq::<nat>::empty() =~= p.graveyard);
    assert(p.battlefield.filter(died).map_values(|x: Permanent<nat>| x.card) =~= Seq::empty());
}

// Spec: MANA-1.3
// Why: a filter that keeps everything changes nothing, and its opposite keeps
// nothing.
proof fn lemma_filter_kept<A>(v: Seq<A>, yes: spec_fn(A) -> bool, no: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < v.len() ==> yes(#[trigger] v[i]) && !no(v[i]),
    ensures
        v.filter(yes) == v,
        v.filter(no) == Seq::<A>::empty(),
    decreases v.len(),
{
    reveal(Seq::filter);
    if v.len() > 0 {
        lemma_filter_kept(v.drop_last(), yes, no);
        assert(v.drop_last().push(v.last()) =~= v);
    }
}

// Spec: MANA-1.3
// Why: a move to a state where no creature is due to die is what it says.
pub proof fn lemma_settled_alive(s: State, m: Move, t: State)
    requires
        effect_of_move(s, m) == Step::Next(t),
        t.a.life > 0 && t.b.life > 0,
        all_alive(t.cards, t.a.battlefield),
        all_alive(t.cards, t.b.battlefield),
    ensures
        apply(s, m) == Step::Next(t),
{
    lemma_nothing_dies(t.cards, t.a);
    lemma_nothing_dies(t.cards, t.b);
}

/// A second main phase of the mover's own turn with the stack empty, and no mana
/// in the pool but what goes to the first creature of the plan.
spec fn lined_up(held: ManaCost, s: State) -> bool {
    let p = plan(held, view(s));
    &&& playable(s)
    &&& single_mana(s.cards)
    &&& s.priority == Some(s.active)
    &&& s.phase is SecondMain
    &&& s.stack.len() == 0
    &&& if p.len() > 0 {
        let cost = s.cards[p[0] as int].cost;
        mana_total(s.player(s.active).pool) + rest(cost, s.player(s.active).pool).total()
            == cost.total()
    } else {
        true
    }
}

// Spec: MANA-1.3
// Why: a plan is read from the cards, the lands, the pool and the hand.
pub proof fn lemma_plan_reads(held: ManaCost, s: State)
    requires
        s.priority == Some(s.active),
    ensures
        ({
            let p = s.player(s.active);
            plan(held, view(s)) == walk(
                s.cards,
                untapped_lands(s.cards, p.battlefield),
                p.pool,
                held,
                candidates(s.cards, p.hand),
                Seq::empty(),
            )
        }),
        mine(view(s)).battlefield == s.player(s.active).battlefield,
        mine(view(s)).pool == s.player(s.active).pool,
        mine(view(s)).hand == s.player(s.active).hand,
        view(s).me == s.active,
        view(s).game.cards == s.cards,
        own_main(view(s).game, view(s).me) == (main_phase(s.phase) && s.stack.len() == 0),
{
}

// Spec: MANA-1.3, no payment leaves a later one unpayable.
// Why: while the first creature is not paid for, the move taps a land that leaves
// all the plan asks for payable.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_mana_move(held: ManaCost, s: State, m: Move) -> (found: (int, int, int, int))
    requires
        lined_up(held, s),
        creatures(held, view(s)) == Some(m),
        rest(s.cards[plan(held, view(s))[0] as int].cost, s.player(s.active).pool).total() > 0,
    ensures
        ({
            let (i, c, colour, ability) = found;
            let me = s.player(s.active);
            let p = plan(held, view(s));
            let cards = s.cards;
            let lands = untapped_lands(cards, me.battlefield);
            let left = rest(cards[p[0] as int].cost, me.pool);
            let k = wanted_colour(left, 0);
            let used = cards[c].abilities[ability];
            &&& 0 <= i < me.battlefield.len() && !me.battlefield[i].tapped
            &&& me.battlefield[i].card == c
            &&& 0 <= c < cards.len() && cards[c].kind is Land && lands[c] > 0
            &&& 0 <= colour < 5 && colours_of(cards)[c].at(colour)
            &&& match k {
                Some(j) => j == colour && left.pips.at(colour) > 0,
                None => left.generic > 0 && forall|j: int|
                    0 <= j < 5 ==> #[trigger] left.pips.at(j) == 0,
            }
            &&& payable(
                colours_of(cards),
                one_fewer(lands, c),
                less(needed(cards, me.pool, p).add(held), k),
            )
            &&& 0 <= ability < cards[c].abilities.len()
            &&& used.cost == seq![Part::Tap]
            &&& used.effect matches Effect::AddMana(mana) && mana.at(colour) > 0
            &&& m == Move::Activate(me.battlefield[i].number, ability as nat, no_mana(), None)
            &&& legal(s, m)
        }),
{
    lemma_plan_reads(held, s);
    let v = view(s);
    let p = plan(held, v);
    let me = s.player(s.active);
    let cards = s.cards;
    let colours = colours_of(cards);
    let lands = untapped_lands(cards, me.battlefield);
    let queue = candidates(cards, me.hand);
    let card = p[0];
    let cost = cards[card as int].cost;
    let left = rest(cost, me.pool);
    lemma_planned(held, v);
    lemma_walk_extends(cards, lands, me.pool, held, queue, Seq::empty());
    let k = wanted_colour(left, 0);
    reveal_with_fuel(wanted_colour, 6);
    let later = together(cards, p.drop_first());
    let whole = needed(cards, me.pool, p).add(held);
    assert(whole == left.add(later).add(held));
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
    let serving = lemma_take_land(colours, lands, whole, k);
    let holds = |c: int| serves(colours, lands, k, after, c);
    lemma_first_some(cards.len(), holds, serving);
    lemma_first(cards.len(), holds);
    let c = first(cards.len(), holds)->0;
    assert(lands_for(v, None) == lands);
    assert(colours[c] == makes(cards[c]));
    assert(cards[c].kind is Land && meets(makes(cards[c]), any_colour()));
    let colour = match k {
        Some(j) => j,
        None => first_made(makes(cards[c]), 0),
    };
    assert(0 <= colour < 5 && makes(cards[c]).at(colour)) by {
        let mk = makes(cards[c]);
        assert(mk.at(0) || mk.at(1) || mk.at(2) || mk.at(3) || mk.at(4));
        reveal_with_fuel(first_made, 6);
    }
    let field = me.battlefield;
    let found = field.filter(untapped_card(c));
    assert(lands[c] == found.len());
    field.lemma_filter_pred(untapped_card(c), 0);
    field.lemma_filter_contains_rev(untapped_card(c), found[0]);
    let j = choose|j: int| 0 <= j < field.len() && field[j] == found[0];
    let free = |i: int| !field[i].tapped && field[i].card == c && Option::<int>::None != Some(i);
    assert(free(j));
    lemma_first_some(field.len(), free, j);
    lemma_first(field.len(), free);
    let i = first(field.len(), free)->0;
    let taps = |a: int|
        cards[c].abilities[a].cost == seq![Part::Tap] && (
        cards[c].abilities[a].effect matches Effect::AddMana(mana) && mana.at(colour) > 0);
    lemma_first(cards[c].abilities.len(), taps);
    let ability = mana_ability(cards[c], colour)->0;
    assert(m == Move::Activate(field[i].number, ability as nat, no_mana(), None));
    assert forall|spend: Five<nat>| pays_mana(me.pool, spend, cost) implies legal(
        s,
        #[trigger] made(Use::Cast(card, None), spend),
    ) by {}
    lemma_toward(s, held, cost, later, None, Use::Cast(card, None));
    (i, c, colour, ability)
}

// Spec: MANA-1.3, no payment leaves a later one unpayable.
// Why: after the mana the strategy makes, the plan is the same.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
proof fn lemma_make_mana(held: ManaCost, s: State, m: Move)
    requires
        lined_up(held, s),
        creatures(held, view(s)) == Some(m),
        rest(s.cards[plan(held, view(s))[0] as int].cost, s.player(s.active).pool).total() > 0,
    ensures
        !(m is Cast),
        resolved(s, m) matches Step::Next(t) && lined_up(held, t) && plan(held, view(t)) == plan(
            held,
            view(s),
        ) && lower(count(t), count(s)),
{
    hide(walk);
    hide(candidates);
    hide(count);
    hide(apply);
    hide(legal);
    let (i, c, colour, ability) = lemma_mana_move(held, s, m);
    lemma_plan_reads(held, s);
    let p = plan(held, view(s));
    let me = s.player(s.active);
    let cards = s.cards;
    let lands = untapped_lands(cards, me.battlefield);
    let queue = candidates(cards, me.hand);
    let cost = cards[p[0] as int].cost;
    let left = rest(cost, me.pool);
    let k = wanted_colour(left, 0);
    let field = me.battlefield;
    lemma_walk_extends(cards, lands, me.pool, held, queue, Seq::empty());
    lemma_found(s, s.active, i);
    let used = cards[c].abilities[ability];
    assert(used.cost.drop_last() =~= Seq::<Part>::empty());
    reveal_with_fuel(taps_in, 3);
    reveal_with_fuel(sacrifices_in, 3);
    assert(taps_in(used.cost) == 1 && sacrifices_in(used.cost) == 0);
    let mana = used.effect->AddMana_0;
    assert(mana_total(mana) == 1);
    let t = effect_of_move(s, m)->Next_0;
    let tapped = Permanent { tapped: true, ..field[i] };
    let now = t.player(s.active);
    assert(now.battlefield =~= field.update(i, tapped));
    assert(now.hand == me.hand);
    assert forall|x: int| 0 <= x < 5 implies #[trigger] now.pool.at(x) == me.pool.at(x) + if x
        == colour {
        1nat
    } else {
        0
    } by {
        assert(no_mana().at(x) == 0);
        assert(mana.at(colour) > 0);
        assert(mana.at(0) + mana.at(1) + mana.at(2) + mana.at(3) + mana.at(4) == 1);
    }
    assert forall|d: int| 0 <= d < cards.len() implies #[trigger] untapped_lands(
        cards,
        now.battlefield,
    )[d] == one_fewer(lands, c)[d] by {
        lemma_filter_update(field, i, tapped, untapped_card(d));
    }
    assert(untapped_lands(cards, now.battlefield) =~= one_fewer(lands, c));
    assert(all_alive(cards, t.a.battlefield) && all_alive(cards, t.b.battlefield)) by {
        assert forall|x: int| 0 <= x < now.battlefield.len() implies !dies(
            cards,
            #[trigger] now.battlefield[x],
        ) by {
            assert(!dies(cards, field[x]));
        }
    }
    lemma_settled_alive(s, m, t);
    lemma_keeps_playable(s, m);
    lemma_move_counts(s, m);
    assert(made_one(cards, lands, me.pool, held, now.pool, c, colour, k, p));
    lemma_walk_same(cards, lands, me.pool, held, now.pool, c, colour, k, p, queue, Seq::empty());
    lemma_plan_reads(held, t);
    assert(plan(held, view(t)) == p);
    lemma_rest_made(cost, me.pool, now.pool, colour);
    assert(rest(cost, now.pool).total() + 1 == left.total()) by {
        if k is None {
            assert(left.pips.at(colour) == 0);
        }
    }
}

// Spec: MANA-1.3
// Why: casting the first creature of the plan and letting it resolve leaves the
// rest of the plan.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_cast_first(held: ManaCost, s: State, m: Move)
    requires
        lined_up(held, s),
        creatures(held, view(s)) == Some(m),
        rest(s.cards[plan(held, view(s))[0] as int].cost, s.player(s.active).pool).total() == 0,
    ensures
        m matches Move::Cast(card, _, _) && card == plan(held, view(s))[0],
        resolved(s, m) matches Step::Next(t) && lined_up(held, t) && plan(held, view(t)) == plan(
            held,
            view(s),
        ).drop_first() && lower(count(t), count(s)),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    lemma_plan_reads(held, s);
    let v = view(s);
    let p = plan(held, v);
    let side = s.active;
    let me = s.player(side);
    let cards = s.cards;
    let lands = untapped_lands(cards, me.battlefield);
    let queue = candidates(cards, me.hand);
    let card = p[0];
    let cost = cards[card as int].cost;
    let left = rest(cost, me.pool);
    lemma_planned(held, v);
    lemma_spending(me.pool, cost);
    let spend = spending(me.pool, cost);
    assert(m == Move::Cast(card, spend, None));
    assert(legal(s, m));
    assert(spend.at(0) <= me.pool.at(0) && spend.at(1) <= me.pool.at(1));
    assert(spend.at(2) <= me.pool.at(2) && spend.at(3) <= me.pool.at(3));
    assert(spend.at(4) <= me.pool.at(4));
    let t = effect_of_move(s, m)->Next_0;
    assert(t.player(side).pool =~= no_mana());
    assert(t.player(side).battlefield == me.battlefield);
    lemma_settled_alive(s, m, t);
    lemma_keeps_playable(s, m);
    lemma_move_counts(s, m);
    // The opponent passes, then the caster: the spell resolves.
    let u = effect_of_move(t, Move::Pass)->Next_0;
    lemma_settled_alive(t, Move::Pass, u);
    lemma_keeps_playable(t, Move::Pass);
    lemma_move_counts(t, Move::Pass);
    let raw = effect_of_move(u, Move::Pass)->Next_0;
    assert(u.stack.last() == StackItem::<nat> {
        controller: side,
        card,
        ability: None,
        target: None,
    });
    assert(raw.stack =~= Seq::empty());
    assert(raw.priority == Some(side));
    let arrived = raw.player(side);
    let x = arriving(u.next, card);
    assert(arrived.battlefield == me.battlefield.push(x));
    assert(arrived.hand == without(me.hand, card));
    assert(raw.player(side.spec_other()) == s.player(side.spec_other()));
    lemma_keeps_playable(u, Move::Pass);
    lemma_move_counts(u, Move::Pass);
    let end = apply(u, Move::Pass)->Next_0;
    lemma_nothing_dies(cards, raw.player(side.spec_other()));
    let lives = |y: Permanent<nat>| !dies(cards, y);
    let kept = end.player(side).battlefield;
    assert(kept == me.battlefield.push(x).filter(lives));
    lemma_filter_kept(me.battlefield, lives, |y: Permanent<nat>| dies(cards, y));
    reveal(Seq::filter);
    assert(me.battlefield.push(x).drop_last() =~= me.battlefield);
    assert forall|d: int| 0 <= d < cards.len() implies #[trigger] untapped_lands(cards, kept)[d]
        == lands[d] by {
        lemma_filter_added(me.battlefield, x, untapped_card(d));
        if lives(x) {
            assert(kept == me.battlefield.push(x));
        } else {
            assert(kept == me.battlefield);
        }
    }
    assert(untapped_lands(cards, kept) =~= lands);
    assert(end.player(side).pool == no_mana());
    assert(end.player(side).hand == without(me.hand, card));
    lemma_walk_extends(cards, lands, me.pool, held, queue, Seq::empty());
    assert(queue.contains(p[0]));
    lemma_candidates_less(cards, me.hand, card);
    let i = queue.index_of_first(card)->0;
    queue.index_of_first_ensures(card);
    assert(left.pips =~= ManaCost::zero().pips) by {
        assert(left.pips.at(0) == 0 && left.pips.at(1) == 0 && left.pips.at(2) == 0);
        assert(left.pips.at(3) == 0 && left.pips.at(4) == 0);
    }
    assert(left == ManaCost::zero());
    lemma_walk_after_cast(cards, lands, me.pool, held, queue, p, i);
    lemma_plan_reads(held, end);
    assert(plan(held, view(end)) == p.drop_first());
    if p.len() > 1 {
        let next = cards[p[1] as int].cost;
        assert(rest(next, no_mana()).pips =~= next.pips);
    }
}

// Spec: MANA-1.3
// Why: each move towards the plan keeps it, or casts its first creature.
#[verifier::spinoff_prover]
proof fn lemma_cast_all(held: ManaCost, s: State)
    requires
        lined_up(held, s),
    ensures
        cast_by(held, s) == plan(held, view(s)),
    decreases count(s).0, count(s).1,
{
    // Only what the two lemmas below say of each move matters here.
    hide(walk);
    hide(candidates);
    hide(count);
    hide(apply);
    hide(effect_of_move);
    hide(playable);
    hide(toward);
    lemma_plan_reads(held, s);
    let p = plan(held, view(s));
    if p.len() == 0 {
        assert(creatures(held, view(s)) is None);
        assert(p =~= Seq::empty());
    } else {
        let m = creatures(held, view(s))->0;
        let pool = s.player(s.active).pool;
        if rest(s.cards[p[0] as int].cost, pool).total() == 0 {
            lemma_cast_first(held, s, m);
            lemma_cast_all(held, resolved(s, m)->Next_0);
            assert(seq![p[0]] + p.drop_first() =~= p);
        } else {
            lemma_make_mana(held, s, m);
            lemma_cast_all(held, resolved(s, m)->Next_0);
            assert(Seq::<nat>::empty() + p =~= p);
        }
    }
}

// Spec: MANA-1.3
// Why: from an empty pool, the plan is all cast.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_casts_plan(held: ManaCost, s: State)
    requires
        playable(s),
        single_mana(s.cards),
        s.priority == Some(s.active),
        s.phase is SecondMain,
        s.stack.len() == 0,
        s.player(s.active).pool == no_mana(),
    ensures
        cast_by(held, s) == plan(held, view(s)),
{
    let p = plan(held, view(s));
    if p.len() > 0 {
        let cost = s.cards[p[0] as int].cost;
        assert(rest(cost, no_mana()).pips =~= cost.pips);
    }
    lemma_cast_all(held, s);
}

} // verus!
