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
use crate::greedy::{lemma_first, lemma_least, lemma_gives_tap};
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
    lemma_funded(held, v, candidates(v), Seq::empty());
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
// Why: the hand lists copies in consecutive runs. Removing one copy of
// a land or a creature shortens its run by one, starting at the first copy.
proof fn lemma_shorten(before: Seq<(nat, nat)>, after: Seq<(nat, nat)>, i: int)
    requires
        0 <= i < before.len(),
        before[i].1 > 0,
        forall|j: int| 0 <= j < i ==> (#[trigger] before[j]).0 != before[i].0,
        after == before.update(i, (before[i].0, (before[i].1 - 1) as nat)),
    ensures
        ({
            let list = listing(before);
            let card = before[i].0;
            &&& list.contains(card)
            &&& list.index_of_first(card) is Some
            &&& listing(after) == list.remove(list.index_of_first(card)->0)
        }),
{
    let card = before[i].0;
    let copies = before[i].1;
    let front = before.take(i);
    let back = before.skip(i + 1);
    let one = seq![(card, copies)];
    let fewer = seq![(card, (copies - 1) as nat)];
    assert(before =~= front + one + back);
    assert(after =~= front + fewer + back);
    lemma_listing_joined(front, one);
    lemma_listing_joined(front + one, back);
    lemma_listing_joined(front, fewer);
    lemma_listing_joined(front + fewer, back);
    reveal_with_fuel(listing, 2);
    assert(one.drop_last() =~= Seq::empty());
    assert(fewer.drop_last() =~= Seq::empty());
    assert(listing(one) =~= Seq::new(copies, |x: int| card));
    assert(listing(fewer) =~= Seq::new((copies - 1) as nat, |x: int| card));
    let ahead = listing(front);
    let list = listing(before);
    assert(list[ahead.len() as int] == card);
    assert(list.contains(card));
    list.index_of_first_ensures(card);
    assert forall|j: int| 0 <= j < ahead.len() implies #[trigger] ahead[j] != card by {
        lemma_listing_from(front, j);
        let k = choose|k: int| 0 <= k < front.len() && (#[trigger] front[k]).0 == ahead[j] && front[k].1 > 0;
        assert(front[k] == before[k]);
    }
    assert(list.index_of_first(card) == Some(ahead.len() as int));
    assert(list.remove(ahead.len() as int) =~= ahead + listing(fewer) + listing(back));
}

// Spec: MANA-1.3
// Why: casting a creature takes its first copy out of the candidates.
proof fn lemma_candidates_less(v: Sight, w: Sight, card: nat)
    requires
        v.game.cards == w.game.cards,
        card < v.game.cards.len(),
        v.game.cards[card as int].kind is Creature,
        mine(w).hand == without(mine(v).hand, card),
        mine(w).battlefield == (if v.game.cards[card as int].toughness == 0 {
            mine(v).battlefield
        } else {
            mine(v).battlefield.push(arriving(v.game.next, card))
        }),
        candidates(v).contains(card),
        copies_in(mine(v).hand, card) > 0,
    ensures ({
        let queue = candidates(v);
        &&& queue.index_of_first(card) is Some
        &&& candidates(w) == queue.remove(queue.index_of_first(card)->0)
    }),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let cards = v.game.cards;
    let hand = mine(v).hand;
    let queue = candidates(v);
    let order = ranked(cards);
    lemma_ranked(cards);
    let old_runs = creature_runs(v, order);
    let new_runs = creature_runs(w, order);
    assert(queue =~= listing(old_runs));
    assert(candidates(w) =~= listing(new_runs));
    lemma_without(hand, card);
    lemma_legend_entry(cards, mine(v).battlefield, arriving(v.game.next, card));
    // The run of the card.
    queue.index_of_first_ensures(card);
    let i = queue.index_of_first(card)->0;
    lemma_listing_from(old_runs, i);
    let r = choose|r: int|
        0 <= r < old_runs.len() && (#[trigger] old_runs[r]).0 == listing(old_runs)[i]
            && old_runs[r].1 > 0;
    assert(order[r] == card);
    assert forall|j: int| 0 <= j < r implies (#[trigger] old_runs[j]).0 != old_runs[r].0 by {
        assert(order[j] != order[r]);
    }
    let count = available(v, card);
    assert(new_runs =~= old_runs.update(r, (card, (count - 1) as nat))) by {
        assert forall|j: int| 0 <= j < new_runs.len() implies #[trigger] new_runs[j]
            == old_runs.update(r, (card, (count - 1) as nat))[j] by {
            if j != r {
                assert(order[j] != card);
                assert(HandCard::Known(order[j]) != HandCard::Known(card));
            }
        }
    }
    lemma_shorten(old_runs, new_runs, r);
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
pub proof fn lemma_filter_kept<A>(v: Seq<A>, yes: spec_fn(A) -> bool, no: spec_fn(A) -> bool)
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
        chooser(t) is None,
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
            assert(more =~= chosen + seq![queue[0]]);
            assert(cheaper(together(v.game.cards, chosen), together(v.game.cards, more)));
            assert forall|i: int| 0 <= i < 5 implies together(v.game.cards, chosen).pips.at(i)
                <= #[trigger] together(v.game.cards, plan).pips.at(i) by {
                assert(together(v.game.cards, chosen).pips.at(i) <= together(v.game.cards, more).pips.at(i));
            }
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
    let n = fewest(v, from, due(held, v, b))->0;
    let rows = takings(playable_lands(v), n as nat);
    let j = lemma_fewest_row(v, from, due(held, v, b));
    assert(cheaper(a.add(held), b.add(held)));
    lemma_rest_less(a.add(held), b.add(held), mine(v).pool);
    assert(pays(v.game.cards, from, rows[j], due(held, v, b)));
    lemma_cheaper(from + land_yields(v.game.cards, rows[j]), due(held, v, a), due(held, v, b));
    assert(pays(v.game.cards, from, rows[j], due(held, v, a)));
    lemma_possible(held, v, a, rows[j]);
}

// Spec: MANA-1.3
// Why: the first candidate is tested at its own cost.
proof fn lemma_single_cost(cards: Seq<Face>, card: nat)
    ensures
        together(cards, Seq::<nat>::empty().push(card)) == cards[card as int].cost,
{
    let one = seq![card];
    assert(Seq::<nat>::empty().push(card) =~= one);
    assert(one.drop_first() =~= Seq::empty());
    assert(together(cards, one.drop_first()) == ManaCost::zero());
    assert(together(cards, one).pips =~= cards[card as int].cost.pips);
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
    assert(queue.len() > 0);
    let more = seq![queue[0]];
    assert(Seq::<nat>::empty().push(queue[0]) =~= more);
    lemma_single_cost(v.game.cards, queue[0]);
    if counts(held, v, together(v.game.cards, more), None) {
        lemma_prefix(held, v, queue.drop_first(), more);
        assert(plan[0] == queue[0]);
        assert(queue.contains(plan[0]));
        queue.index_of_first_ensures(plan[0]);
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
        let pos = queue.index_of_first(plan[0])->0;
        assert(pos == i + 1) by {
            if pos < i + 1 {
                assert(pos > 0 && tail[pos - 1] == plan[0]);
            } else if pos > i + 1 {
                assert(queue[i + 1] == plan[0]);
            }
        }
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
    assert(pays(v.game.cards, from, rows[j], due(held, v, cost)));
    assert(exists|i: int| 0 <= i < rows.len() && pays(v.game.cards, from, #[trigger] rows[i], due(held, v, cost)));
    let enough = |k: int| funded_by(v.game.cards, from, takings(list, k as nat), due(held, v, cost));
    assert(funded_by(v.game.cards, from, rows, due(held, v, cost)));
    assert(takings(list, (n as int) as nat) == rows);
    assert(enough(n as int));
    lemma_first_some(limit, enough, n as int);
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
    let rows = takings(playable_lands(v), 0);
    assert(rows[0] == Seq::<nat>::empty());
    assert(rows.contains(Seq::empty()));
    lemma_possible(held, v, cost, Seq::empty());
}

// Spec: MANA-1.3
// Why: a nonempty choice either skips the first land or starts with it.
proof fn lemma_takings_next(list: Seq<nat>, n: nat, row: Seq<nat>)
    requires
        list.len() > 0,
        n > 0,
    ensures
        takings(list, n).contains(row) == (takings(list.drop_first(), n).contains(row)
            || (row.len() > 0 && row[0] == list[0]
                && takings(list.drop_first(), (n - 1) as nat).contains(row.drop_first()))),
{
    let tail = list.drop_first();
    let rest = takings(tail, (n - 1) as nat);
    let add = |x: Seq<nat>| seq![list[0]] + x;
    let with = rest.map_values(add);
    let skip = takings(tail, n);
    let rows = takings(list, n);
    assert(rows == with + skip);
    if rows.contains(row) {
        let i = choose|i: int| 0 <= i < rows.len() && rows[i] == row;
        if i < with.len() {
            assert(row == add(rest[i]));
            assert(row.drop_first() =~= rest[i]);
            assert(rest.contains(row.drop_first()));
        } else {
            assert(skip[i - with.len()] == row);
            assert(skip.contains(row));
        }
    }
    if skip.contains(row) {
        let i = choose|i: int| 0 <= i < skip.len() && skip[i] == row;
        assert(rows[with.len() + i] == row);
        assert(rows.contains(row));
    }
    if row.len() > 0 && row[0] == list[0] && rest.contains(row.drop_first()) {
        let i = choose|i: int| 0 <= i < rest.len() && rest[i] == row.drop_first();
        assert(add(rest[i]) =~= row);
        assert(rows[i] == row);
        assert(rows.contains(row));
    }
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
        assert(rest.len() > 0);
        let tail = list.drop_first();
        lemma_takings_next(list, n, row);
        if i == 0 {
            assert(rest =~= tail);
        } else {
            assert(rest.drop_first() =~= tail.remove(i - 1));
            lemma_takings_next(rest, n, row);
            if takings(rest.drop_first(), n).contains(row) {
                lemma_takings_less(tail, i - 1, n, row);
            } else {
                assert(rest[0] == list[0]);
                lemma_takings_less(tail, i - 1, (n - 1) as nat, row.drop_first());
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
    lemma_taken(list, n);
    let at = choose|i: int| 0 <= i < takings(list, n).len() && takings(list, n)[i] == row;
    assert(row.len() == n);
    assert(list.len() > 0);
    let tail = list.drop_first();
    lemma_takings_next(list, n, row);
    if !takings(tail, n).contains(row) {
        assert(row[0] == list[0]);
        assert(list.contains(row[0]));
        list.index_of_first_ensures(row[0]);
        assert(list.index_of_first(row[0]) == Some(0int));
        assert(list.remove(0) =~= tail);
        lemma_taken(tail, (n - 1) as nat);
    } else {
        lemma_take_first(tail, n, row);
        let i = tail.index_of_first(row[0])->0;
        tail.index_of_first_ensures(row[0]);
        assert(list.contains(row[0]));
        list.index_of_first_ensures(row[0]);
        if list[0] == row[0] {
            assert(list.index_of_first(row[0]) == Some(0int));
            assert(list.remove(0) =~= tail);
            lemma_takings_less(tail, i, (n - 1) as nat, row.drop_first());
            assert(takings(tail, (n - 1) as nat).contains(row.drop_first()));
        } else {
            let pos = list.index_of_first(row[0])->0;
            assert(pos == i + 1) by {
                if pos < i + 1 {
                    assert(pos > 0 && tail[pos - 1] == row[0]);
                } else if pos > i + 1 {
                    assert(list[i + 1] == row[0]);
                }
            }
            let remaining = list.remove(i + 1);
            assert(remaining.drop_first() =~= tail.remove(i));
            if n == 1 {
                assert(row.drop_first() =~= Seq::empty());
                assert(takings(remaining, 0)[0] == row.drop_first());
            } else {
                lemma_takings_next(remaining, (n - 1) as nat, row.drop_first());
            }
        }
    }
}


// Spec: MANA-1.3, KEY-1.10
// Why: which legends are shared depends only on the cards in play.
pub proof fn lemma_same_names(cards: Seq<Face>, one: Seq<Permanent<nat>>, two: Seq<Permanent<nat>>)
    requires
        one.map_values(|p: Permanent<nat>| p.card) == two.map_values(|p: Permanent<nat>| p.card),
    ensures
        conflicted(cards, one) == conflicted(cards, two),
{
    let ids = |ps: Seq<Permanent<nat>>| ps.map_values(|p: Permanent<nat>| p.card);
    assert(ids(one).len() == ids(two).len());
    assert forall|i: int| 0 <= i < one.len() implies (#[trigger] one[i]).card == two[i].card by {
        assert(ids(one)[i] == ids(two)[i]);
    }
    if conflicted(cards, one) {
        let i = choose|i: int| #[trigger] shares(cards, one, i);
        let j = choose|j: int| 0 <= j < one.len() && j != i && (#[trigger] one[j]).card == one[i].card;
        assert(two[j].card == two[i].card);
        assert(shares(cards, two, i));
    }
    if conflicted(cards, two) {
        let i = choose|i: int| #[trigger] shares(cards, two, i);
        let j = choose|j: int| 0 <= j < two.len() && j != i && (#[trigger] two[j]).card == two[i].card;
        assert(one[j].card == one[i].card);
        assert(shares(cards, one, i));
    }
}

// Spec: MANA-4.1, KEY-1.10
// Why: taking a permanent away leaves no new legend to choose.
pub proof fn lemma_unshared_left(cards: Seq<Face>, field: Seq<Permanent<nat>>, at: int)
    requires
        0 <= at < field.len(),
        !conflicted(cards, field),
    ensures
        !conflicted(cards, field.remove(at)),
{
    let after = field.remove(at);
    if conflicted(cards, after) {
        let i = choose|i: int| #[trigger] shares(cards, after, i);
        let j = choose|j: int|
            0 <= j < after.len() && j != i && (#[trigger] after[j]).card == after[i].card;
        let a = if i < at { i } else { i + 1 };
        let b = if j < at { j } else { j + 1 };
        assert(field[a] == after[i] && field[b] == after[j]);
        assert(shares(cards, field, a));
    }
}

// Spec: MANA-1.3, KEY-1.10
// Why: a card that is no second legend of its name leaves nothing to choose.
proof fn lemma_unshared_entry(cards: Seq<Face>, field: Seq<Permanent<nat>>, p: Permanent<nat>)
    requires
        !conflicted(cards, field),
        !duplicate_legend(cards, field, p.card),
    ensures
        !conflicted(cards, field.push(p)),
{
    let after = field.push(p);
    if conflicted(cards, after) {
        let i = choose|i: int| #[trigger] shares(cards, after, i);
        let j = choose|j: int|
            0 <= j < after.len() && j != i && (#[trigger] after[j]).card == after[i].card;
        if i < field.len() && j < field.len() {
            assert(field[j].card == field[i].card);
            assert(shares(cards, field, i));
        } else {
            let k = if i < field.len() { i } else { j };
            assert(field[k].card == p.card);
        }
    }
}

// Spec: MANA-1.3
// Why: only the incoming card can change which legends are available.
proof fn lemma_legend_entry(cards: Seq<Face>, field: Seq<Permanent<nat>>, p: Permanent<nat>)
    ensures
        forall|c: nat| #[trigger] duplicate_legend(cards, field.push(p), c) ==
            (duplicate_legend(cards, field, c) || (c == p.card && cards[c as int].supertypes.legendary)),
{
    let after = field.push(p);
    assert forall|c: nat| #[trigger] duplicate_legend(cards, after, c) ==
        (duplicate_legend(cards, field, c) || (c == p.card && cards[c as int].supertypes.legendary)) by {
        if duplicate_legend(cards, after, c) {
            let i = choose|i: int| 0 <= i < after.len() && (#[trigger] after[i]).card == c;
            if i < field.len() { assert(field[i].card == c); }
        } else if duplicate_legend(cards, field, c) {
            let i = choose|i: int| 0 <= i < field.len() && (#[trigger] field[i]).card == c;
            assert(after[i].card == c);
        } else {
            assert(after[field.len() as int] == p);
        }
    }
}

// Spec: MANA-1.3
// Why: playing a land consumes exactly one copy of it and leaves the
// creature list intact. Casting a creature does not use a land play.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_hand(v: Sight, w: Sight, card: nat)
    requires
        v.game.cards == w.game.cards,
        own_main(v.game, v.me) && own_main(w.game, w.me),
        v.game.priority is Some && w.game.priority is Some,
        card < v.game.cards.len(),
        copies_in(mine(v).hand, card) > 0,
        mine(w).hand == without(mine(v).hand, card),
        is_land(v.game.cards, card) ==> land_copies(v, card) > 0,
        if is_land(v.game.cards, card) {
            mine(w).battlefield == mine(v).battlefield.push(arriving(v.game.next, card))
        } else {
            mine(w).battlefield == mine(v).battlefield
        },
    ensures
        if is_land(v.game.cards, card) && yields(v.game.cards[card as int]).len() > 0 {
            let list = playable_lands(v);
            &&& list.contains(card)
            &&& list.index_of_first(card) is Some
            &&& playable_lands(w) == list.remove(list.index_of_first(card)->0)
            &&& candidates(v) == candidates(w)
        } else {
            playable_lands(w) == playable_lands(v)
        },
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let cards = v.game.cards;
    let hand = mine(v).hand;
    lemma_without(hand, card);
    let before = land_runs(v);
    let updated = land_runs(w);
    if is_land(cards, card) {
        let i = card as int;
        let copies = land_copies(v, card);
        lemma_legend_entry(cards, mine(v).battlefield, arriving(v.game.next, card));
        assert(updated =~= before.update(i, (card, (copies - 1) as nat))) by {
            assert forall|j: int| 0 <= j < updated.len() implies #[trigger] updated[j]
                == before.update(i, (card, (copies - 1) as nat))[j] by {
                if j != i {
                    assert(HandCard::Known(j as nat) != HandCard::Known(card));
                }
            }
        }
        lemma_shorten(before, updated, i);
        let order = ranked(cards);
        lemma_ranked(cards);
        assert(creature_runs(v, order) =~= creature_runs(w, order)) by {
            assert forall|j: int| 0 <= j < order.len() implies #[trigger] creature_runs(v, order)[j] == creature_runs(w, order)[j] by {
                if order[j] != card {
                    assert(HandCard::Known(order[j]) != HandCard::Known(card));
                }
            }
        }
    } else {
        assert(before =~= updated) by {
            assert forall|j: int| 0 <= j < before.len() implies #[trigger] before[j] == updated[j] by {
                if j != card {
                    assert(HandCard::Known(j as nat) != HandCard::Known(card));
                }
            }
        }
    }
}

// Spec: MANA-1.3
// Why: a paid creature is removed from the queue. Costs still payable
// afterwards could have been paid together with it before the cast.
proof fn lemma_shift(held: ManaCost, v: Sight, w: Sight, queue: Seq<nat>, first: nat, chosen: Seq<nat>)
    requires
        v.game.cards == w.game.cards,
        counts(held, w, together(w.game.cards, walk(held, v, queue, seq![first] + chosen).drop_first()), None),
        forall|c: ManaCost| #[trigger] counts(held, w, c, None) ==> counts(held, v, v.game.cards[first as int].cost.add(c), None),
    ensures
        walk(held, v, queue, seq![first] + chosen) == seq![first] + walk(held, w, queue, chosen),
    decreases queue.len(),
{
    let prev = seq![first] + chosen;
    if queue.len() > 0 {
        let more = chosen.push(queue[0]);
        let all = prev.push(queue[0]);
        assert(all =~= seq![first] + more);
        assert(all.drop_first() =~= more);
        let card = v.game.cards[first as int];
        assert(together(v.game.cards, all) == card.cost.add(together(w.game.cards, more)));
        if counts(held, v, together(v.game.cards, all), None) {
            let plan = walk(held, v, queue.drop_first(), all);
            lemma_prefix(held, v, queue.drop_first(), all);
            assert(plan.drop_first().take(more.len() as int) =~= more);
            let tail = plan.drop_first().skip(more.len() as int);
            assert(plan.drop_first() =~= more + tail);
            lemma_together_joined(v.game.cards, more, tail);
            lemma_counts_less(held, w, together(w.game.cards, more), together(w.game.cards, plan.drop_first()));
            lemma_shift(held, v, w, queue.drop_first(), first, more);
        } else {
            lemma_shift(held, v, w, queue.drop_first(), first, chosen);
        }
    }
}

// Spec: MANA-1.3
// Why: cards ahead of the first chosen one are still unaffordable when
// it has been cast.
proof fn lemma_rejected(held: ManaCost, v: Sight, queue: Seq<nat>, n: int)
    requires
        0 <= n <= queue.len(),
        forall|i: int| 0 <= i < n ==> !#[trigger] counts(held, v, v.game.cards[queue[i] as int].cost, None),
    ensures
        walk(held, v, queue, Seq::empty()) == walk(held, v, queue.skip(n), Seq::empty()),
    decreases n,
{
    if n > 0 {
        lemma_single_cost(v.game.cards, queue[0]);
        lemma_rejected(held, v, queue.drop_first(), n - 1);
        assert(queue.drop_first().skip(n - 1) =~= queue.skip(n));
    } else {
        assert(queue.skip(n) =~= queue);
    }
}


// Spec: MANA-1.3
// Why: whenever later payments are possible after casting, the
// original pool could cover that payment and the creature together.
proof fn lemma_before_cast(held: ManaCost, v: Sight, w: Sight, card: nat, spend: Five<nat>, cost: ManaCost)
    requires
        v.game.cards == w.game.cards,
        playable_lands(v) == playable_lands(w),
        plays_left(mine(v)) == plays_left(mine(w)),
        sources(v, None) == sources(w, None),
        pays_mana(mine(v).pool, spend, v.game.cards[card as int].cost),
        mine(w).pool == five(|i: int| (mine(v).pool.at(i) - spend.at(i)) as nat),
        counts(held, w, cost, None),
    ensures
        counts(held, v, v.game.cards[card as int].cost.add(cost), None),
{
    let from = sources(w, None);
    let n = fewest(w, from, due(held, w, cost))->0;
    let rows = takings(playable_lands(w), n as nat);
    let j = lemma_fewest_row(w, from, due(held, w, cost));
    let creature = v.game.cards[card as int].cost;
    lemma_spent(mine(v).pool, creature, cost.add(held), spend);
    assert(creature.add(cost.add(held)) == creature.add(cost).add(held));
    lemma_cheaper(from + land_yields(w.game.cards, rows[j]), due(held, v, creature.add(cost)), due(held, w, cost));
    lemma_possible(held, v, creature.add(cost), rows[j]);
}

// Spec: MANA-1.3
// Why: casting the first creature removes its first copy and leaves
// the rest of the plan in the same order.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_cast_continues(held: ManaCost, v: Sight, w: Sight, spend: Five<nat>, remaining: Seq<nat>)
    requires
        v.game.cards == w.game.cards,
        own_main(v.game, v.me) && own_main(w.game, w.me),
        v.game.priority is Some && w.game.priority is Some,
        plan(held, v).len() > 0,
        mine(w).battlefield == mine(v).battlefield,
        sources(v, None) == sources(w, None),
        plays_left(mine(v)) == plays_left(mine(w)),
        mine(w).hand == without(mine(v).hand, plan(held, v)[0]),
        mine(w).pool == five(|i: int| (mine(v).pool.at(i) - spend.at(i)) as nat),
        pays_mana(mine(v).pool, spend, v.game.cards[plan(held, v)[0] as int].cost),
        payable(sources(w, None), due(held, w, together(w.game.cards, plan(held, v).drop_first()))),
        remaining == candidates(v).remove(candidates(v).index_of_first(plan(held, v)[0])->0),
    ensures
        walk(held, w, remaining, Seq::empty()) == plan(held, v).drop_first(),
{
    let cards = v.game.cards;
    let p = plan(held, v);
    let card = p[0];
    let queue = candidates(v);
    lemma_planned(held, v);
    lemma_hand(v, w, card);
    lemma_first_card(held, v, queue);
    let i = queue.index_of_first(card)->0;
    assert(remaining == queue.remove(i));
    assert(remaining.skip(i) =~= queue.skip(i + 1));
    assert forall|cost: ManaCost| #[trigger] counts(held, w, cost, None) implies counts(held, v, cards[card as int].cost.add(cost), None) by {
        lemma_before_cast(held, v, w, card, spend, cost);
    }
    assert forall|j: int| 0 <= j < i implies !#[trigger] counts(held, w, cards[remaining[j] as int].cost, None) by {
        assert(remaining[j] == queue[j]);
        if counts(held, w, cards[remaining[j] as int].cost, None) {
            let a = cards[queue[j] as int].cost;
            lemma_counts_less(held, v, a, cards[card as int].cost.add(a));
        }
    }
    lemma_rejected(held, w, remaining, i);
    lemma_now(held, w, together(cards, p.drop_first()));
    lemma_shift(held, v, w, queue.skip(i + 1), card, Seq::empty());
    assert(p.drop_first() =~= walk(held, w, remaining, Seq::empty()));
}

// Spec: MANA-1.3
// Why: a land and a new creature add just their own offer, empty for
// a creature that has not been controlled since the turn began.
proof fn lemma_arrival(v: Sight, w: Sight, card: nat, number: nat)
    requires
        v.game.cards == w.game.cards,
        card < v.game.cards.len(),
        mine(w).battlefield == mine(v).battlefield.push(arriving(number, card)),
    ensures
        sources(w, None) == sources(v, None).push(
            if is_creature(v.game.cards, arriving(number, card)) {
                Seq::empty()
            } else {
                yields(v.game.cards[card as int])
            }
        ),
{
    let field = mine(v).battlefield;
    let after = mine(w).battlefield;
    let from = sources(v, None);
    let to = sources(w, None);
    assert(to =~= from.push(if is_creature(v.game.cards, arriving(number, card)) {
        Seq::empty()
    } else {
        yields(v.game.cards[card as int])
    })) by {
        assert forall|i: int| 0 <= i < after.len() implies #[trigger] to[i] == if i < field.len() {
            from[i]
        } else if is_creature(v.game.cards, arriving(number, card)) {
            Seq::empty()
        } else {
            yields(v.game.cards[card as int])
        } by {
            lemma_gives_tap(v.game.cards, after, i);
            if i < field.len() {
                lemma_gives_tap(v.game.cards, field, i);
            }
        }
    }
}


// Spec: MANA-1.3
// Why: the two passes resolve a creature spell. A creature that dies
// immediately contributes no mana, just like a newly arrived survivor.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_resolved(s: State, card: nat, spend: Five<nat>)
    requires
        playable(s),
        s.priority == Some(s.active),
        chooser(s) is None,
        s.phase is SecondMain,
        s.stack.len() == 0,
        legal(s, Move::Cast(card, spend, None)),
        s.cards[card as int].kind is Creature,
        !duplicate_legend(s.cards, s.player(s.active).battlefield, card),
    ensures
        ({
            let m = Move::Cast(card, spend, None);
            let t = resolved(s, m)->Next_0;
            let side = s.active;
            &&& resolved(s, m) is Next
            &&& playable(t) && lower(count(t), count(s))
            &&& t.cards == s.cards && t.active == side && t.priority == Some(side)
            &&& t.phase is SecondMain && t.stack.len() == 0
            &&& chooser(t) is None
            &&& t.player(side).hand == without(s.player(side).hand, card)
            &&& t.player(side).pool == five(|i: int| (s.player(side).pool.at(i) - spend.at(i)) as nat)
            &&& t.player(side).battlefield == (if s.cards[card as int].toughness == 0 {
                s.player(side).battlefield
            } else {
                s.player(side).battlefield.push(arriving(s.next, card))
            })
            &&& plays_left(t.player(side)) == plays_left(s.player(side))
            &&& (sources(view(t), None) == sources(view(s), None)
                || sources(view(t), None) == sources(view(s), None).push(Seq::empty()))
        }),
{
    let m = Move::Cast(card, spend, None);
    let side = s.active;
    let me = s.player(side);
    let t = effect_of_move(s, m)->Next_0;
    lemma_settled_alive(s, m, t);
    lemma_keeps_playable(s, m);
    lemma_move_counts(s, m);
    let u = effect_of_move(t, Move::Pass)->Next_0;
    lemma_settled_alive(t, Move::Pass, u);
    lemma_keeps_playable(t, Move::Pass);
    lemma_move_counts(t, Move::Pass);
    let raw = effect_of_move(u, Move::Pass)->Next_0;
    assert(u.stack.last() == StackItem::<nat> { controller: side, card, ability: None, source: 0, target: None });
    assert(raw.stack =~= Seq::empty());
    assert(raw.priority == Some(side));
    let x = arriving(u.next, card);
    lemma_unshared_entry(s.cards, me.battlefield, x);
    lemma_keeps_playable(u, Move::Pass);
    lemma_move_counts(u, Move::Pass);
    let end = apply(u, Move::Pass)->Next_0;
    lemma_nothing_dies(s.cards, raw.player(side.spec_other()));
    let lives = |y: Permanent<nat>| !dies(s.cards, y);
    let died = |y: Permanent<nat>| dies(s.cards, y);
    lemma_filter_kept(me.battlefield, lives, died);
    reveal(Seq::filter);
    assert(me.battlefield.push(x).drop_last() =~= me.battlefield);
    if dies(s.cards, x) {
        assert(end.player(side).battlefield == me.battlefield);
    } else {
        assert(end.player(side).battlefield == me.battlefield.push(x));
        lemma_arrival(view(s), view(end), card, u.next);
    }
}

// Spec: MANA-1.3
// Why: a newly arrived creature has no usable tap ability. It can be
// omitted from any payment, just like one that died on entry.
proof fn lemma_empty_last(held: ManaCost, before: Sight, after: Sight, cost: ManaCost)
    requires
        before.game.cards == after.game.cards,
        mine(before).pool == mine(after).pool,
        playable_lands(before) == playable_lands(after),
        plays_left(mine(before)) == plays_left(mine(after)),
        sources(after, None) == sources(before, None).push(Seq::empty()),
    ensures
        counts(held, before, cost, None) == counts(held, after, cost, None),
{
    let from = sources(before, None);
    let more = sources(after, None);
    let cards = before.game.cards;
    let list = playable_lands(before);
    let max = smaller(plays_left(mine(before)), list.len()) + 1;
    let demand = due(held, before, cost);
    let old = |n: int| funded_by(cards, from, takings(list, n as nat), demand);
    let new = |n: int| funded_by(cards, more, takings(list, n as nat), demand);
    assert forall|n: int| 0 <= n < max implies #[trigger] old(n) == new(n) by {
        let rows = takings(list, n as nat);
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] pays(cards, more, rows[i], demand)
            == pays(cards, from, rows[i], demand) by {
            let offers = more + land_yields(cards, rows[i]);
            lemma_skip(offers, demand, from.len() as int);
            assert(offers.remove(from.len() as int) =~= from + land_yields(cards, rows[i]));
        }
    }
    let old_keys = Seq::new(max, |n: int| if old(n) { Some(Seq::<int>::empty()) } else { None });
    let new_keys = Seq::new(max, |n: int| if new(n) { Some(Seq::<int>::empty()) } else { None });
    assert(old_keys =~= new_keys) by {
        assert forall|n: int| 0 <= n < max implies #[trigger] old_keys[n] == new_keys[n] by {
            assert(old(n) == new(n));
        }
    }
    assert(first(max, old) == first(max, new));
}

// Spec: MANA-1.3
// Why: the mana left after casting is enough for the rest, with every
// rejected creature still unaffordable.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_cast_step(held: ManaCost, s: State, spend: Five<nat>)
    requires
        playable(s),
        s.priority == Some(s.active),
        chooser(s) is None,
        s.phase is SecondMain,
        s.stack.len() == 0,
        plan(held, view(s)).len() > 0,
        legal(s, Move::Cast(plan(held, view(s))[0], spend, None)),
        payable(sources(view(s), None), rest(together(s.cards, plan(held, view(s)).drop_first()).add(held),
            five(|i: int| (s.player(s.active).pool.at(i) - spend.at(i)) as nat))),
    ensures
        ({
            let p = plan(held, view(s));
            let m = Move::Cast(p[0], spend, None);
            let t = resolved(s, m)->Next_0;
            &&& resolved(s, m) is Next
            &&& playable(t) && lower(count(t), count(s))
            &&& t.priority == Some(t.active) && t.phase is SecondMain && t.stack.len() == 0
            &&& chooser(t) is None
            &&& plan(held, view(t)) == p.drop_first()
        }),
{
    let v = view(s);
    let p = plan(held, v);
    let m = Move::Cast(p[0], spend, None);
    lemma_planned(held, v);
    lemma_resolved(s, p[0], spend);
    let t = resolved(s, m)->Next_0;
    let w = view(t);
    lemma_view(s);
    lemma_view(t);
    let from = sources(v, None);
    let more = sources(w, None);
    let later = together(s.cards, p.drop_first());
    if more != from {
        lemma_skip(more, due(held, w, later), from.len() as int);
        assert(more.remove(from.len() as int) =~= from);
    }

    let new = mine(w);
    // Treat the empty offer as absent for the affordability comparison.
    let old = mine(v);
    let same = Sight { me: w.me, game: w.game.with(w.me, Player { battlefield: old.battlefield, ..new }) };
    assert(mine(same).battlefield == old.battlefield);
    assert(sources(same, None) == from);
    if mine(w).battlefield != old.battlefield {
        lemma_legend_entry(s.cards, old.battlefield, arriving(s.next, p[0]));
        assert(land_runs(same) =~= land_runs(w));
    }
    assert(playable_lands(same) == playable_lands(w));
    assert(plays_left(mine(same)) == plays_left(new));
    assert(mine(same).pool == new.pool);
    let queue = candidates(v);
    lemma_first_card(held, v, queue);
    lemma_candidates_less(v, w, p[0]);
    lemma_cast_continues(held, v, same, spend, candidates(w));
    assert forall|cost: ManaCost| #[trigger] counts(held, w, cost, None) == counts(held, same, cost, None) by {
        if more != from {
            lemma_empty_last(held, same, w, cost);
        }
    }
    if p.drop_first().len() > 0 {
        lemma_funded(held, same, candidates(w), Seq::empty());
        lemma_follow(held, same, w, candidates(w), Seq::empty());
    } else {
        lemma_walk_empty(held, same, w, candidates(w));
    }
}

// Spec: MANA-1.3
// Why: with the same affordability tests, the same empty choice is made.
proof fn lemma_walk_empty(held: ManaCost, v: Sight, w: Sight, queue: Seq<nat>)
    requires
        v.game.cards == w.game.cards,
        walk(held, v, queue, Seq::empty()).len() == 0,
        forall|c: ManaCost| #[trigger] counts(held, w, c, None) ==> counts(held, v, c, None),
    ensures
        walk(held, w, queue, Seq::empty()).len() == 0,
    decreases queue.len(),
{
    if queue.len() > 0 {
        let more = seq![queue[0]];
        if counts(held, v, together(v.game.cards, more), None) {
            lemma_prefix(held, v, queue.drop_first(), more);
        }
        lemma_walk_empty(held, v, w, queue.drop_first());
    }
}


// Spec: MANA-1.3
// Why: the ability supplying a pool increase was one of the source's
// original offers.
proof fn lemma_in_offer(card: Face, a: int)
    requires
        0 <= a < card.abilities.len(),
        taps_mana(card.abilities[a]),
    ensures
        yields(card).contains(added(card.abilities[a].effects)),
{
    let keep = |ability: Ability| taps_mana(ability);
    let all = card.abilities;
    let offer = all.filter(keep);
    assert(all.contains(all[a]));
    all.lemma_filter_contains(keep, a);
    let i = choose|i: int| 0 <= i < offer.len() && offer[i] == all[a];
    assert(yields(card)[i] == added(all[a].effects));
}

// Spec: MANA-1.3
// Why: an ability that adds the wanted mana is present in the
// strategy's ordered list of options.
proof fn lemma_available(v: Sight, cost: ManaCost, other: ManaCost, k: Option<int>, i: int, j: int)
    requires
        0 <= i < sources(v, None).len(),
        0 <= j < sources(v, None)[i].len(),
        fits_payment(sources(v, None), mine(v).pool, cost, other, k, i, sources(v, None)[i][j]),
    ensures
        mana_ability(v, sources(v, None), cost, other, k, i) is Some,
{
    let from = sources(v, None);
    let card = v.game.cards[mine(v).battlefield[i].card as int];
    let offers = card.abilities.filter(|a: Ability| taps_mana(a));
    assert(from[i] == yields(card));
    assert(offers.len() == from[i].len());
    let a = offers[j];
    let keep = |ability: Ability| taps_mana(ability);
    card.abilities.lemma_filter_pred(keep, j);
    card.abilities.lemma_filter_contains_rev(keep, a);
    let n = choose|n: int| 0 <= n < card.abilities.len() && card.abilities[n] == a;
    lemma_first_some(card.abilities.len(), |x: int| from[i].len() > 0 && taps_mana(card.abilities[x])
        && fits_payment(from, mine(v).pool, cost, other, k, i, added(card.abilities[x].effects)), n);
}

// Spec: MANA-1.3
// Why: after a tap, keeping any remaining lands in the payment still
// lets the original source produce the mana for it.
proof fn lemma_before_tap(held: ManaCost, v: Sight, w: Sight, cost: ManaCost, i: int, j: int)
    requires
        v.game.cards == w.game.cards,
        playable_lands(v) == playable_lands(w),
        plays_left(mine(v)) == plays_left(mine(w)),
        0 <= i < sources(v, None).len(),
        0 <= j < sources(v, None)[i].len(),
        sources(w, None) == sources(v, None).update(i, Seq::empty()),
        mine(w).pool == plus_mana(mine(v).pool, sources(v, None)[i][j]),
        counts(held, w, cost, None),
    ensures
        counts(held, v, cost, None),
{
    let from = sources(w, None);
    let n = fewest(w, from, due(held, w, cost))->0;
    let rows = takings(playable_lands(w), n as nat);
    let x = lemma_fewest_row(w, from, due(held, w, cost));
    let extra = land_yields(v.game.cards, rows[x]);
    let all = sources(v, None) + extra;
    assert(all.update(i, Seq::empty()) =~= from + extra);
    lemma_recover(all, cost.add(held), mine(v).pool, i, j);
    lemma_possible(held, v, cost, rows[x]);
}

// Spec: MANA-1.3
// Why: the chosen ability leaves enough for the plan, and using it
// cannot bring an earlier rejected creature within reach.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_tap_step(held: ManaCost, s: State, i: int, a: int)
    requires
        playable(s),
        s.priority == Some(s.active),
        chooser(s) is None,
        s.phase is SecondMain,
        s.stack.len() == 0,
        plan(held, view(s)).len() > 0,
        ({
            let v = view(s);
            let field = mine(v).battlefield;
            let p = plan(held, v);
            let cost = s.cards[p[0] as int].cost;
            let other = together(s.cards, p.drop_first()).add(held);
            let from = sources(v, None);
            let short = rest(cost, set_aside(from, mine(v).pool, cost, other));
            &&& 0 <= i < field.len()
            &&& mana_ability(v, from, cost, other, wanted_colour(short, 0), i) == Some(a)
            &&& legal(s, Move::Activate(field[i].number, a as nat, no_mana(), None))
        }),
    ensures
        ({
            let m = Move::Activate(s.player(s.active).battlefield[i].number, a as nat, no_mana(), None);
            let t = apply(s, m)->Next_0;
            &&& apply(s, m) is Next
            &&& playable(t) && lower(count(t), count(s))
            &&& t.priority == Some(t.active) && t.phase is SecondMain && t.stack.len() == 0
            &&& chooser(t) is None
            &&& plan(held, view(t)) == plan(held, view(s))
        }),
{
    hide(count);
    hide(set_aside);
    hide(rest);
    hide(legal);
    lemma_view(s);
    let v = view(s);
    let field = mine(v).battlefield;
    let p = plan(held, v);
    let cost = s.cards[p[0] as int].cost;
    let other = together(s.cards, p.drop_first()).add(held);
    let from = sources(v, None);
    let short = rest(cost, set_aside(from, mine(v).pool, cost, other));
    let k = wanted_colour(short, 0);
    let card = s.cards[field[i].card as int];
    let abilities = card.abilities;
    lemma_first(abilities.len(), |j: int| from[i].len() > 0 && taps_mana(abilities[j])
        && fits_payment(from, mine(v).pool, cost, other, k, i, added(abilities[j].effects)));
    assert(abilities[a].cost == seq![Part::Tap]);
    assert(abilities[a].cost.drop_last() =~= Seq::empty());
    reveal_with_fuel(sacrifices_in, 2);
    let mana = added(abilities[a].effects);
    lemma_in_offer(card, a);
    assert(from[i] == yields(card));
    let j = choose|j: int| 0 <= j < from[i].len() && from[i][j] == mana;
    let m = Move::Activate(field[i].number, a as nat, no_mana(), None);
    lemma_found(s, s.active, i);
    lemma_paid_sources(s, m, Some(i));
    lemma_keeps_playable(s, m);
    lemma_move_counts(s, m);
    let ids = |ps: Seq<Permanent<nat>>| ps.map_values(|p: Permanent<nat>| p.card);
    let raw = effect_of_move(s, m)->Next_0;
    assert(ids(raw.player(s.active).battlefield) =~= ids(field));
    lemma_same_names(s.cards, raw.player(s.active).battlefield, field);
    assert(raw.player(s.active.spec_other()) == s.player(s.active.spec_other()));
    assert(chooser(raw) is None);
    assert(all_alive(s.cards, raw.player(s.active).battlefield)) by {
        assert forall|x: int| 0 <= x < field.len() implies !dies(
            s.cards,
            #[trigger] raw.player(s.active).battlefield[x],
        ) by {
            assert(!dies(s.cards, field[x]));
        }
    }
    lemma_settled_alive(s, m, raw);
    let t = apply(s, m)->Next_0;
    let w = view(t);
    lemma_view(t);
    let after = mine(w).battlefield;
    assert(ids(after) =~= ids(field));
    lemma_same_names(s.cards, after, field);
    assert forall|c: nat| #[trigger] duplicate_legend(s.cards, after, c) ==
        duplicate_legend(s.cards, field, c) by {
        if duplicate_legend(s.cards, after, c) {
            let k = choose|k: int| 0 <= k < after.len() && (#[trigger] after[k]).card == c;
            assert(ids(after)[k] == ids(field)[k]);
        } else if duplicate_legend(s.cards, field, c) {
            let k = choose|k: int| 0 <= k < field.len() && (#[trigger] field[k]).card == c;
            assert(ids(field)[k] == ids(after)[k]);
        }
    }
    assert(creature_runs(v, ranked(s.cards)) =~= creature_runs(w, ranked(s.cards)));
    assert(land_runs(v) =~= land_runs(w));
    let remaining = from.update(i, Seq::empty());
    let filled = plus_mana(mine(v).pool, mana);
    assert(sources(w, None) == sources(v, Some(i))) by {
        assert(t.actor() == s.actor());
        assert(t.cards == s.cards);
        assert(mine(w).battlefield == t.player(s.actor()).battlefield);
        assert(sources(w, None) =~= sources(Sight { me: s.actor(), game: t }, None));
    }
    assert(sources(v, Some(i)) =~= remaining) by {
        assert forall|x: int| 0 <= x < field.len() implies #[trigger] sources(v, Some(i))[x] == remaining[x] by {}
    }
    assert(mine(w).pool == filled);
    let reserved = set_aside(remaining, filled, cost, other);
    let surplus = five(|x: int| (filled.at(x) - reserved.at(x)) as nat);
    lemma_aside(remaining, filled, cost, other);
    lemma_join_payment(remaining, cost, other, reserved, surplus);
    assert(plus_mana(reserved, surplus) =~= filled);
    assert(together(s.cards, p).add(held) == cost.add(other));
    lemma_now(held, w, together(s.cards, p));
    assert forall|c: ManaCost| #[trigger] counts(held, w, c, None) implies counts(held, v, c, None) by {
        lemma_before_tap(held, v, w, c, i, j);
    }
    lemma_follow(held, v, w, candidates(v), Seq::empty());
}


// Spec: MANA-1.3
// Why: adding the land just played to any later land combination
// makes a combination available before the play.
proof fn lemma_add_land(list: Seq<nat>, i: int, n: nat, row: Seq<nat>) -> (at: int)
    requires
        0 <= i < list.len(),
        takings(list.remove(i), n).contains(row),
    ensures
        0 <= at <= row.len(),
        takings(list, n + 1).contains(row.insert(at, list[i])),
    decreases list.len(),
{
    let tail = list.drop_first();
    let rest = list.remove(i);
    if i == 0 {
        assert(rest =~= tail);
        let added = row.insert(0, list[i]);
        assert(added.drop_first() =~= row);
        lemma_takings_next(list, n + 1, added);
        0
    } else {
        assert(rest.drop_first() =~= tail.remove(i - 1));
        if n == 0 || takings(rest.drop_first(), n).contains(row) {
            if n == 0 {
                assert(takings(rest.drop_first(), 0) == takings(rest, 0));
            }
            let at = lemma_add_land(tail, i - 1, n, row);
            assert(tail[i - 1] == list[i]);
            lemma_takings_next(list, n + 1, row.insert(at, list[i]));
            at
        } else {
            lemma_takings_next(rest, n, row);
            let part = row.drop_first();
            let at = lemma_add_land(tail, i - 1, (n - 1) as nat, part);
            let added = row.insert(at + 1, list[i]);
            assert(added.drop_first() =~= part.insert(at, tail[i - 1]));
            assert(added[0] == list[0]);
            lemma_takings_next(list, n + 1, added);
            at + 1
        }
    }
}

// Spec: MANA-1.3
// Why: payment does not depend on whether the new source comes before
// or after the other lands in the list.
proof fn lemma_slide(from: Seq<Seq<Five<nat>>>, i: int, cost: ManaCost)
    requires
        0 <= i < from.len(),
        payable(from, cost),
    ensures
        payable(from.remove(i).push(from[i]), cost),
    decreases from.len(),
{
    let tail = from.drop_first();
    let moved = from.remove(i).push(from[i]);
    if i == 0 {
        assert(from.remove(i) =~= tail);
        if payable(tail, cost) {
            lemma_add_source(tail, from[0], cost);
        } else {
            let j = choose|j: int| 0 <= j < from[0].len() && payable(tail, rest(cost, #[trigger] from[0][j]));
            let empty = moved.update(tail.len() as int, Seq::empty());
            lemma_add_source(tail, Seq::empty(), rest(cost, from[0][j]));
            assert(empty =~= tail.push(Seq::empty()));
            lemma_use(moved, cost, tail.len() as int, j);
        }
    } else {
        assert(moved.drop_first() =~= tail.remove(i - 1).push(tail[i - 1]));
        if payable(tail, cost) {
            lemma_slide(tail, i - 1, cost);
        } else {
            let j = choose|j: int| 0 <= j < from[0].len() && payable(tail, rest(cost, #[trigger] from[0][j]));
            lemma_slide(tail, i - 1, rest(cost, from[0][j]));
            assert(moved[0] == from[0]);
        }
    }
}

// Spec: MANA-1.3
// Why: a paid combination stays paid when a land in it is played.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_before_land(held: ManaCost, v: Sight, w: Sight, cost: ManaCost, land: nat)
    requires
        v.game.cards == w.game.cards,
        playable_lands(v).contains(land),
        playable_lands(w) == playable_lands(v).remove(playable_lands(v).index_of_first(land)->0),
        plays_left(mine(v)) == plays_left(mine(w)) + 1,
        mine(w).pool == mine(v).pool,
        sources(w, None) == sources(v, None).push(yields(v.game.cards[land as int])),
        counts(held, w, cost, None),
    ensures
        counts(held, v, cost, None),
{
    hide(sources);
    hide(playable_lands);
    hide(payable);
    let from = sources(w, None);
    let n = fewest(w, from, due(held, w, cost))->0;
    let rows = takings(playable_lands(w), n as nat);
    let j = lemma_fewest_row(w, from, due(held, w, cost));
    let old = playable_lands(v);
    old.index_of_first_ensures(land);
    let at = lemma_add_land(old, old.index_of_first(land)->0, n as nat, rows[j]);
    let with = rows[j].insert(at, land);
    let offers = sources(v, None) + land_yields(v.game.cards, with);
    let index = sources(v, None).len() + at;
    let paid = from + land_yields(w.game.cards, rows[j]);
    assert(offers[index] == yields(v.game.cards[land as int]));
    assert(paid.remove(from.len() - 1) =~= sources(v, None) + land_yields(w.game.cards, rows[j]));
    assert(offers.remove(index) =~= sources(v, None) + land_yields(w.game.cards, rows[j])) by {
        assert(with.remove(at) =~= rows[j]);
        assert(land_yields(v.game.cards, with).remove(at) =~= land_yields(v.game.cards, rows[j]));
    }
    lemma_permute_source(paid, offers, from.len() - 1, index, due(held, w, cost));
    lemma_possible(held, v, cost, with);
}

// Spec: MANA-1.3
// Why: the same choice of abilities is valid after rearranging only the
// position of one source.
proof fn lemma_permute_source(paid: Seq<Seq<Five<nat>>>, offers: Seq<Seq<Five<nat>>>, i: int, j: int, cost: ManaCost)
    requires
        0 <= i < paid.len(),
        0 <= j < offers.len(),
        paid[i] == offers[j],
        paid.remove(i) == offers.remove(j),
        payable(paid, cost),
    ensures
        payable(offers, cost),
{
    lemma_slide(paid, i, cost);
    let last = paid.remove(i).push(paid[i]);
    assert(last == offers.remove(j).push(offers[j]));
    if payable(offers.remove(j).push(Seq::empty()), cost) {
        let shorter = offers.remove(j);
        let unused = shorter.push(Seq::empty());
        lemma_skip(unused, cost, shorter.len() as int);
        assert(unused.remove(shorter.len() as int) =~= shorter);
        let empty = offers.update(j, Seq::empty());
        lemma_skip(empty, cost, j);
        assert(empty.remove(j) =~= offers.remove(j));
        assert(payable(offers.remove(j), cost));
        assert(payable(empty, cost));
        lemma_restore(offers, cost, j);
    } else {
        let a = lemma_last_used(offers.remove(j), offers[j], cost);
        let empty = offers.update(j, Seq::empty());
        lemma_skip(empty, rest(cost, offers[j][a]), j);
        assert(empty.remove(j) =~= offers.remove(j));
        lemma_use(offers, cost, j, a);
    }
}

// Spec: MANA-1.3
// Why: a payment requiring the last source includes one of its offers.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_last_used(from: Seq<Seq<Five<nat>>>, last: Seq<Five<nat>>, cost: ManaCost) -> (a: int)
    requires
        payable(from.push(last), cost),
        !payable(from.push(Seq::empty()), cost),
    ensures
        0 <= a < last.len(),
        payable(from, rest(cost, last[a])),
    decreases from.len(),
{
    if from.len() == 0 {
        let full = from.push(last);
        assert(full.drop_first() =~= from);
        assert(full[0] == last);
        assert(!payable(from, cost)) by {
            lemma_skip(from.push(Seq::empty()), cost, 0);
            assert(from.push(Seq::empty()).remove(0) =~= from);
        }
        let j = choose|j: int| 0 <= j < last.len() && payable(from, rest(cost, #[trigger] last[j]));
        j
    } else {
        let tail = from.drop_first();
        let full = from.push(last);
        let empty = from.push(Seq::empty());
        assert(full[0] == from[0]);
        assert(empty[0] == from[0]);
        assert(full.drop_first() =~= tail.push(last));
        assert(empty.drop_first() =~= tail.push(Seq::empty()));
        if payable(tail.push(last), cost) {
            let j = lemma_last_used(tail, last, cost);
            j
        } else {
            let k = choose|k: int| 0 <= k < from[0].len() && payable(tail.push(last), rest(cost, #[trigger] from[0][k]));
            let first = from[0][k];
            assert(!payable(tail.push(Seq::empty()), rest(cost, first)));
            let j = lemma_last_used(tail, last, rest(cost, first));
            lemma_rest_plus(cost, first, last[j]);
            lemma_rest_plus(cost, last[j], first);
            assert(plus_mana(first, last[j]) =~= plus_mana(last[j], first));
            assert(payable(tail, rest(rest(cost, last[j]), first)));
            j
        }
    }
}


// Spec: MANA-1.3
// Why: the land played belongs to the chosen combination, so the
// remaining combination still pays for the plan.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_land_step(held: ManaCost, s: State, land: nat)
    requires
        playable(s),
        s.priority == Some(s.active),
        chooser(s) is None,
        s.phase is SecondMain,
        s.stack.len() == 0,
        plan(held, view(s)).len() > 0,
        legal(s, Move::PlayLand(land)),
        ({
            let v = view(s);
            let p = plan(held, v);
            land_first(held, v, sources(v, None), together(s.cards, p), p) == Some(Move::PlayLand(land))
        }),
    ensures
        ({
            let m = Move::PlayLand(land);
            let t = apply(s, m)->Next_0;
            &&& apply(s, m) is Next
            &&& playable(t) && lower(count(t), count(s))
            &&& t.priority == Some(t.active) && t.phase is SecondMain && t.stack.len() == 0
            &&& chooser(t) is None
            &&& plan(held, view(t)) == plan(held, view(s))
        }),
{
    lemma_view(s);
    let v = view(s);
    let p = plan(held, v);
    let cost = together(s.cards, p);
    let from = sources(v, None);
    let lands = lands_needed(held, v, from, cost, p)->0;
    lemma_plan_funded(held, v);
    lemma_land_first(s, held, from, cost, p);
    let list = playable_lands(v);
    lemma_take_first(list, lands.len(), lands);
    let m = Move::PlayLand(land);
    let raw = effect_of_move(s, m)->Next_0;
    let field = mine(v).battlefield;
    lemma_land_in_hand(v, land);
    let x = arriving(s.next, land);
    assert(raw.player(s.active).battlefield == field.push(x));
    assert(all_alive(s.cards, field.push(x))) by {
        assert forall|i: int| 0 <= i < field.push(x).len() implies !dies(s.cards, #[trigger] field.push(x)[i]) by {
            if i < field.len() {
                assert(!dies(s.cards, field[i]));
            }
        }
    }
    lemma_unshared_entry(s.cards, field, x);
    lemma_settled_alive(s, m, raw);
    lemma_keeps_playable(s, m);
    lemma_move_counts(s, m);
    let w = view(raw);
    lemma_view(raw);
    lemma_arrival(v, w, land, s.next);
    let offers = from + land_yields(s.cards, lands);
    let other = sources(w, None) + land_yields(s.cards, lands.drop_first());
    assert(offers =~= other);
    lemma_hand(v, w, land);
    lemma_possible(held, w, cost, lands.drop_first());
    assert forall|c: ManaCost| #[trigger] counts(held, w, c, None) implies counts(held, v, c, None) by {
        lemma_before_land(held, v, w, c, land);
    }
    lemma_follow(held, v, w, candidates(v), Seq::empty());
}

// Spec: MANA-1.3
// Why: only lands with a usable mana ability are listed for payment.
proof fn lemma_land_in_hand(v: Sight, land: nat)
    requires
        playable_lands(v).contains(land),
    ensures
        land_copies(v, land) > 0,
{
    let runs = land_runs(v);
    let list = playable_lands(v);
    let j = choose|j: int| 0 <= j < list.len() && list[j] == land;
    lemma_listing_from(runs, j);
    let k = choose|k: int| 0 <= k < runs.len() && (#[trigger] runs[k]).0 == land && runs[k].1 > 0;
    assert(k as nat == land);
}

// Spec: MANA-1.3
// Why: at each step a needed land or source is used, or the first
// creature is cast. The game count falls in all three cases.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_step(held: ManaCost, s: State)
    requires
        playable(s),
        s.priority == Some(s.active),
        chooser(s) is None,
        s.phase is SecondMain,
        s.stack.len() == 0,
        plan(held, view(s)).len() > 0,
    ensures
        ({
            let p = plan(held, view(s));
            let m = creatures(held, view(s))->0;
            let t = resolved(s, m)->Next_0;
            &&& creatures(held, view(s)) is Some && resolved(s, m) is Next
            &&& playable(t) && lower(count(t), count(s))
            &&& t.priority == Some(t.active) && t.phase is SecondMain && t.stack.len() == 0
            &&& chooser(t) is None
            &&& p == if m is Cast { seq![m->Cast_0] + plan(held, view(t)) } else { plan(held, view(t)) }
        }),
{
    hide(apply);
    hide(count);
    hide(plan);
    hide(legal);
    hide(set_aside);
    hide(rest);
    lemma_view(s);
    let v = view(s);
    let p = plan(held, v);
    let m = creatures(held, v)->0;
    let from = sources(v, None);
    let cost = s.cards[p[0] as int].cost;
    let later = together(s.cards, p.drop_first());
    let other = later.add(held);
    let pool = mine(v).pool;
    let aside = set_aside(from, pool, cost, other);
    let short = rest(cost, aside);
    assert(together(s.cards, p) == cost.add(later));
    assert(together(s.cards, p).add(held) == cost.add(other));
    lemma_plan_funded(held, v);
    lemma_legal_choice_for_creatures(s, held);
    lemma_land_first(s, held, from, together(s.cards, p), p);
    if let Some(play) = land_first(held, v, from, together(s.cards, p), p) {
        assert(play is PlayLand);
        lemma_land_step(held, s, play->PlayLand_0);
    } else {
        lemma_payment(from, pool, cost, other);
        if short.total() == 0 {
            let left = five(|j: int| (pool.at(j) - aside.at(j)) as nat);
            lemma_part(from, short, rest(other, left));
            lemma_cast_step(held, s, aside);
            assert(seq![p[0]] + p.drop_first() =~= p);
        } else {
            let k = wanted_colour(short, 0);
            let (i, j) = choose|i: int, j: int| 0 <= i < from.len() && 0 <= j < from[i].len()
                && fits_payment(from, pool, cost, other, k, i, #[trigger] from[i][j]);
            lemma_available(v, cost, other, k, i, j);
            let keys = mana_keys(v, from, cost, other, k);
            lemma_least_some(keys, i);
            lemma_least(keys);
            let chosen = least(keys)->0;
            lemma_tap_step(held, s, chosen, mana_ability(v, from, cost, other, k, chosen)->0);
        }
    }
}

// Spec: MANA-1.3
// Why: the creature step reduces the count until the plan is empty.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_casts_plan(held: ManaCost, s: State)
    requires
        playable(s),
        s.priority == Some(s.active),
        chooser(s) is None,
        s.phase is SecondMain,
        s.stack.len() == 0,
    ensures
        cast_by(held, s) == plan(held, view(s)),
    decreases count(s).0, count(s).1,
{
    hide(resolved);
    hide(count);
    hide(plan);
    hide(view);
    let p = plan(held, view(s));
    if p.len() > 0 {
        lemma_step(held, s);
        let m = creatures(held, view(s))->0;
        let t = resolved(s, m)->Next_0;
        lemma_casts_plan(held, t);
        assert(resolved(s, m) == Step::Next(t));
        assert(lower(count(t), count(s)));
        assert(cast_by(held, s) == (if m is Cast { seq![m->Cast_0] } else { Seq::empty() }) + cast_by(held, t));
        if m is Cast {
            assert(seq![p[0]] + p.drop_first() =~= p);
        }
    } else {
        assert(p =~= Seq::empty());
    }
}

} // verus!
