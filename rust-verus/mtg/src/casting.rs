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
use crate::greedy::{lemma_first, lemma_least, lemma_gives_tap, runs};
#[cfg(verus_only)]
use crate::invariants::*;
#[cfg(verus_only)]
use crate::legality::*;
#[cfg(verus_only)]
use crate::mana::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::statements::{cast_by, resolved};
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use crate::holding::lemma_paid_sources;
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

// Spec: MANA-1.3, HOLD-1.1
// Why: every new addition to the plan has to be payable together with
// the cards already chosen and the cost held back.
proof fn lemma_funded(held: ManaCost, v: Sight, queue: Seq<nat>, chosen: Seq<nat>)
    requires
        chosen.len() > 0 ==> counts(held, v, together(v.game.cards, chosen), None),
    ensures
        ({
            let result = walk(held, v, queue, chosen);
            result.len() > 0 ==> counts(held, v, together(v.game.cards, result), None)
        }),
    decreases queue.len(),
{
    if queue.len() > 0 {
        let more = chosen.push(queue[0]);
        if counts(held, v, together(v.game.cards, more), None) {
            lemma_funded(held, v, queue.drop_first(), more);
        } else {
            lemma_funded(held, v, queue.drop_first(), chosen);
        }
    }
}

// Spec: MANA-1.3, HOLD-1.1
// Why: an initial empty plan has no costs to meet until a creature is added.
pub proof fn lemma_plan_funded(held: ManaCost, v: Sight)
    ensures
        plan(held, v).len() > 0 ==> counts(held, v, together(v.game.cards, plan(held, v)), None),
{
    lemma_funded(held, v, candidates(v.game.cards, mine(v).hand), Seq::empty());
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

// Spec: MANA-1.3
// Why: committing to the whole plan funds each prefix. Rejected cards
// cannot become payable by using up a source or a land play.
proof fn lemma_follow(held: ManaCost, before: Sight, after: Sight, queue: Seq<nat>, chosen: Seq<nat>)
    requires
        before.game.cards == after.game.cards,
        counts(held, after, together(after.game.cards, walk(held, before, queue, chosen)), None),
        forall|cost: ManaCost| #[trigger] counts(held, after, cost, None) ==> counts(held, before, cost, None),
    ensures
        walk(held, after, queue, chosen) == walk(held, before, queue, chosen),
    decreases queue.len(),
{
    if queue.len() > 0 {
        let more = chosen.push(queue[0]);
        if counts(held, before, together(before.game.cards, more), None) {
            lemma_prefix(held, before, queue.drop_first(), more);
            let plan = walk(held, before, queue, chosen);
            lemma_counts_less(held, after, together(after.game.cards, more), together(after.game.cards, plan));
            lemma_follow(held, before, after, queue.drop_first(), more);
        } else {
            lemma_follow(held, before, after, queue.drop_first(), chosen);
        }
    }
}

// Spec: MANA-1.3
// Why: the walk only appends cards, so what is already chosen remains
// a prefix of the result.
proof fn lemma_prefix(held: ManaCost, v: Sight, queue: Seq<nat>, chosen: Seq<nat>)
    ensures
        ({
            let plan = walk(held, v, queue, chosen);
            &&& plan.take(chosen.len() as int) == chosen
            &&& chosen.len() <= plan.len()
            &&& cheaper(together(v.game.cards, chosen), together(v.game.cards, plan))
        }),
    decreases queue.len(),
{
    if queue.len() > 0 {
        let more = chosen.push(queue[0]);
        if counts(held, v, together(v.game.cards, more), None) {
            lemma_prefix(held, v, queue.drop_first(), more);
            let plan = walk(held, v, queue, chosen);
            assert(plan.take(chosen.len() as int) =~= chosen);
            lemma_together_joined(v.game.cards, chosen, seq![queue[0]]);
        } else {
            lemma_prefix(held, v, queue.drop_first(), chosen);
        }
    }
}

// Spec: MANA-1.3
// Why: the same lands and abilities suffice for a smaller cost.
proof fn lemma_counts_less(held: ManaCost, v: Sight, a: ManaCost, b: ManaCost)
    requires
        cheaper(a, b),
        counts(held, v, b, None),
    ensures
        counts(held, v, a, None),
{
    let from = sources(v, None);
    let list = playable_lands(v);
    let limit = smaller(plays_left(mine(v)), list.len()) + 1;
    let n = fewest(v, from, due(held, v, b))->0;
    let enough = |cost: ManaCost, k: int| {
        let rows = takings(list, k as nat);
        exists|j: int| 0 <= j < rows.len() && pays(v.game.cards, from, #[trigger] rows[j], due(held, v, cost))
    };
    lemma_first(limit, |k: int| enough(b, k));
    let rows = takings(list, n as nat);
    let j = choose|j: int| 0 <= j < rows.len() && pays(v.game.cards, from, #[trigger] rows[j], due(held, v, b));
    lemma_rest_less(a.add(held), b.add(held), mine(v).pool);
    lemma_cheaper(from + land_yields(v.game.cards, rows[j]), due(held, v, a), due(held, v, b));
    lemma_first_some(limit, |k: int| enough(a, k), n);
}

// Spec: MANA-1.3
// Why: a plan with a first creature picks it at its first occurrence,
// since the earlier copies would have passed the same affordability test.
proof fn lemma_first_card(held: ManaCost, v: Sight, queue: Seq<nat>)
    requires
        walk(held, v, queue, Seq::empty()).len() > 0,
    ensures
        ({
            let plan = walk(held, v, queue, Seq::empty());
            let card = plan[0];
            let i = queue.index_of_first(card)->0;
            &&& queue.contains(card) && queue.index_of_first(card) is Some
            &&& 0 <= i < queue.len() && queue[i] == card
            &&& forall|j: int| 0 <= j < i ==> !#[trigger] counts(held, v, v.game.cards[queue[j] as int].cost, None)
            &&& plan == walk(held, v, queue.skip(i + 1), seq![card])
        }),
    decreases queue.len(),
{
    let plan = walk(held, v, queue, Seq::empty());
    let more = seq![queue[0]];
    assert(together(v.game.cards, more) == v.game.cards[queue[0] as int].cost);
    if counts(held, v, together(v.game.cards, more), None) {
        lemma_prefix(held, v, queue.drop_first(), more);
        assert(plan[0] == queue[0]);
        assert(queue.index_of_first(plan[0]) == Some(0int));
        assert(queue.skip(1) =~= queue.drop_first());
    } else {
        let tail = queue.drop_first();
        lemma_first_card(held, v, tail);
        let i = tail.index_of_first(plan[0])->0;
        assert(queue[0] != plan[0]) by {
            lemma_prefix(held, v, tail.skip(i + 1), seq![plan[0]]);
            lemma_funded(held, v, tail, Seq::empty());
            lemma_counts_less(held, v, v.game.cards[plan[0] as int].cost, together(v.game.cards, plan));
        }
        assert(queue.contains(plan[0]));
        queue.index_of_first_ensures(plan[0]);
        tail.index_of_first_ensures(plan[0]);
        assert(queue.index_of_first(plan[0]) == Some(i + 1));
        assert(queue.skip(i + 2) =~= tail.skip(i + 1));
        assert forall|j: int| 0 <= j < i + 1 implies !#[trigger] counts(held, v, v.game.cards[queue[j] as int].cost, None) by {
            if j > 0 {
                assert(queue[j] == tail[j - 1]);
            }
        }
    }
}


// Spec: MANA-1.3
// Why: a legal combination witnesses the existence of a payoff, without
// requiring the strategy to take that particular combination.
proof fn lemma_possible(held: ManaCost, v: Sight, cost: ManaCost, lands: Seq<nat>)
    requires
        lands.len() <= plays_left(mine(v)),
        takings(playable_lands(v), lands.len()).contains(lands),
        pays(v.game.cards, sources(v, None), lands, due(held, v, cost)),
    ensures
        counts(held, v, cost, None),
{
    let list = playable_lands(v);
    let from = sources(v, None);
    let n = lands.len();
    let rows = takings(list, n);
    let j = choose|j: int| 0 <= j < rows.len() && rows[j] == lands;
    let limit = smaller(plays_left(mine(v)), list.len()) + 1;
    lemma_taken(list, n);
    lemma_first_some(limit, |k: int| {
        let choices = takings(list, k as nat);
        exists|i: int| 0 <= i < choices.len() && pays(v.game.cards, from, #[trigger] choices[i], due(held, v, cost))
    }, n as int);
}

// Spec: MANA-1.3
// Why: an empty land choice is always possible when the current
// battlefield already pays the cost.
proof fn lemma_now(held: ManaCost, v: Sight, cost: ManaCost)
    requires
        payable(sources(v, None), due(held, v, cost)),
    ensures
        counts(held, v, cost, None),
{
    assert(sources(v, None) + land_yields(v.game.cards, Seq::empty()) =~= sources(v, None));
    lemma_possible(held, v, cost, Seq::empty());
}

// Spec: MANA-1.3
// Why: omitting a land is an option in the original list too.
proof fn lemma_takings_less(list: Seq<nat>, i: int, n: nat, row: Seq<nat>)
    requires
        0 <= i < list.len(),
        takings(list.remove(i), n).contains(row),
    ensures
        takings(list, n).contains(row),
    decreases list.len(),
{
    if n > 0 {
        let rest = list.remove(i);
        let tail = list.drop_first();
        if i == 0 {
            assert(rest =~= tail);
        } else {
            assert(rest.drop_first() =~= tail.remove(i - 1));
            if takings(rest.drop_first(), n).contains(row) {
                lemma_takings_less(tail, i - 1, n, row);
            } else {
                let shorter = takings(rest.drop_first(), (n - 1) as nat);
                let add = |x: Seq<nat>| seq![rest[0]] + x;
                let j = choose|j: int| 0 <= j < shorter.len() && add(shorter[j]) == row;
                let part = shorter[j];
                lemma_takings_less(tail, i - 1, (n - 1) as nat, part);
                let all = takings(tail, (n - 1) as nat);
                let k = choose|k: int| 0 <= k < all.len() && all[k] == part;
                assert(all.map_values(add)[k] == row);
            }
        }
    }
}

// Spec: MANA-1.3
// Why: a combination led by a card can be paid with the rest of the
// list after removing its first copy.
proof fn lemma_take_first(list: Seq<nat>, n: nat, row: Seq<nat>)
    requires
        n > 0,
        takings(list, n).contains(row),
    ensures
        ({
            let pos = list.index_of_first(row[0])->0;
            &&& row.len() == n && list.contains(row[0])
            &&& list.index_of_first(row[0]) is Some
            &&& takings(list.remove(pos), (n - 1) as nat).contains(row.drop_first())
        }),
    decreases list.len(),
{
    let tail = list.drop_first();
    let rest = takings(tail, (n - 1) as nat);
    let add = |x: Seq<nat>| seq![list[0]] + x;
    if rest.map_values(add).contains(row) {
        let j = choose|j: int| 0 <= j < rest.len() && add(rest[j]) == row;
        assert(row.drop_first() =~= rest[j]);
        assert(list.index_of_first(row[0]) == Some(0int));
        assert(list.remove(0) =~= tail);
        lemma_taken(tail, (n - 1) as nat);
    } else {
        lemma_take_first(tail, n, row);
        let i = tail.index_of_first(row[0])->0;
        tail.index_of_first_ensures(row[0]);
        if list[0] == row[0] {
            assert(list.index_of_first(row[0]) == Some(0int));
            assert(list.remove(0) =~= tail);
            lemma_takings_less(tail, i, (n - 1) as nat, row.drop_first());
        } else {
            assert(list.index_of_first(row[0]) == Some(i + 1));
            let remaining = list.remove(i + 1);
            assert(remaining.drop_first() =~= tail.remove(i));
            if n == 1 {
                assert(row.drop_first() =~= Seq::empty());
            }
        }
    }
}

} // verus!
