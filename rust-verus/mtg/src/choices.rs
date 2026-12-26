//! Facts about the choices of [`crate::strategy`]: each is a legal move.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::deck_list::*;
#[cfg(verus_only)]
use crate::moves::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use crate::sums::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::relations::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

// Spec: MANA-1, casting takes mana that was there.
// Why: when nothing is left to make, what is spent pays the cost.
pub proof fn lemma_spending(pool: Five<nat>, cost: ManaCost)
    requires
        rest(cost, pool).total() == 0,
    ensures
        pays_mana(pool, spending(pool, cost), cost),
{
    let left = rest(cost, pool);
    assert(left.pips.at(0) == 0 && left.pips.at(1) == 0 && left.pips.at(2) == 0);
    assert(left.pips.at(3) == 0 && left.pips.at(4) == 0);
    assert(cost.pips.w <= pool.w && cost.pips.u <= pool.u && cost.pips.b <= pool.b);
    assert(cost.pips.r <= pool.r && cost.pips.g <= pool.g);
}

// Spec: CARDS-2, cards are considered in one order.
// Why: two cards never rank the same.
pub proof fn lemma_rank_order(cards: Seq<Face>)
    ensures
        total_ordering(by_rank(cards)),
{
    let leq = by_rank(cards);
    assert forall|a: nat, b: nat| #[trigger] leq(a, b) && #[trigger] leq(b, a) implies a == b by {
        crate::catalog::lemma_lex_antisymmetric(rank(cards, a), rank(cards, b));
        assert(rank(cards, a)[2] == rank(cards, b)[2]);
    }
    assert forall|a: nat| #[trigger] leq(a, a) by {
        crate::catalog::lemma_lex_connected(rank(cards, a), rank(cards, a));
    }
    assert forall|a: nat, b: nat, c: nat| #[trigger] leq(a, b) && #[trigger] leq(b, c) implies leq(
        a,
        c,
    ) by {
        crate::catalog::lemma_lex_transitive(rank(cards, a), rank(cards, b), rank(cards, c));
    }
    assert forall|a: nat, b: nat| #[trigger] leq(a, b) || #[trigger] leq(b, a) by {
        crate::catalog::lemma_lex_connected(rank(cards, a), rank(cards, b));
    }
}

/// The cards of the file, best first.
pub open spec fn ranked(cards: Seq<Face>) -> Seq<nat> {
    Seq::new(cards.len(), |c: int| c as nat).sort_by(by_rank(cards))
}

// Spec: CARDS-2, cards are considered in one order.
// Why: the ranking lists every card once.
pub proof fn lemma_ranked(cards: Seq<Face>)
    ensures
        ranked(cards).len() == cards.len(),
        ranked(cards).no_duplicates(),
        forall|i: int| 0 <= i < ranked(cards).len() ==> #[trigger] ranked(cards)[i] < cards.len(),
{
    broadcast use group_to_multiset_ensures;

    let all = Seq::new(cards.len(), |c: int| c as nat);
    lemma_rank_order(cards);
    all.lemma_sort_by_ensures(by_rank(cards));
    let sorted = ranked(cards);
    assert(sorted.len() == sorted.to_multiset().len());
    assert(all.len() == all.to_multiset().len());
    assert(all.no_duplicates());
    all.lemma_multiset_has_no_duplicates();
    sorted.lemma_multiset_has_no_duplicates_conv();
    assert forall|i: int| 0 <= i < sorted.len() implies #[trigger] sorted[i] < cards.len() by {
        assert(sorted.contains(sorted[i]));
        assert(sorted.to_multiset().count(sorted[i]) > 0);
        assert(all.contains(sorted[i]));
    }
}

/// Each card of `order` with the copies of it to consider.
pub open spec fn runs(cards: Seq<Face>, hand: Seq<HandCard<nat>>, order: Seq<nat>) -> Seq<
    (nat, nat),
> {
    order.map_values(
        |c: nat|
            (
                c,
                if cards[c as int].land {
                    0
                } else {
                    copies_in(hand, c)
                },
            ),
    )
}

// Spec: TURN-6, a card is played only if it is held.
// Why: a candidate is a creature held.
pub proof fn lemma_candidate(cards: Seq<Face>, hand: Seq<HandCard<nat>>, i: int)
    requires
        0 <= i < candidates(cards, hand).len(),
    ensures
        ({
            let c = candidates(cards, hand)[i];
            c < cards.len() && !cards[c as int].land && copies_in(hand, c) > 0
        }),
{
    lemma_ranked(cards);
    let all = runs(cards, hand, ranked(cards));
    assert(candidates(cards, hand) =~= listing(all));
    lemma_listing_from(all, i);
    let r = choose|r: int|
        0 <= r < all.len() && (#[trigger] all[r]).0 == listing(all)[i] && all[r].1 > 0;
    assert(ranked(cards)[r] < cards.len());
}

// Spec: TURN-6, a card is played only if it is held.
// Why: only candidates are chosen.
pub proof fn lemma_walk_from(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    queue: Seq<nat>,
    chosen: Seq<nat>,
    i: int,
)
    requires
        0 <= i < walk(cards, lands, pool, queue, chosen).len(),
    ensures
        ({
            let c = walk(cards, lands, pool, queue, chosen)[i];
            chosen.contains(c) || queue.contains(c)
        }),
    decreases queue.len(),
{
    let c = walk(cards, lands, pool, queue, chosen)[i];
    if queue.len() == 0 {
        assert(chosen.contains(chosen[i]));
    } else {
        let tail = queue.drop_first();
        let more = chosen.push(queue[0]);
        let next = if payable(cards, lands, needed(cards, pool, more)) {
            more
        } else {
            chosen
        };
        lemma_walk_from(cards, lands, pool, tail, next, i);
        if tail.contains(c) {
            let j = choose|j: int| 0 <= j < tail.len() && tail[j] == c;
            assert(queue[j + 1] == c);
        } else {
            let j = choose|j: int| 0 <= j < next.len() && next[j] == c;
            if j < chosen.len() {
                assert(chosen[j] == c);
            } else {
                assert(queue[0] == c);
            }
        }
    }
}

// Spec: TURN-6, a card is played only if it is held.
// Why: whatever is planned is a creature held.
pub proof fn lemma_planned(v: Sight)
    requires
        plan(v).len() > 0,
    ensures
        ({
            let c = plan(v)[0];
            c < v.cards.len() && !v.cards[c as int].land && copies_in(v.my_hand, c) > 0
        }),
{
    let queue = candidates(v.cards, v.my_hand);
    lemma_walk_from(
        v.cards,
        untapped_lands(v.cards, v.my_battlefield),
        v.my_pool,
        queue,
        Seq::empty(),
        0,
    );
    let j = choose|j: int| 0 <= j < queue.len() && queue[j] == plan(v)[0];
    lemma_candidate(v.cards, v.my_hand, j);
}

// Spec: TURN-6, a card is played only if it is held.
// Why: the land picked is a land held.
pub proof fn lemma_best_land(v: Sight, upto: nat)
    ensures
        best_land(v, upto) matches Some(c) ==> c < upto && c < v.cards.len()
            && v.cards[c as int].land && copies_in(v.my_hand, c) > 0,
    decreases upto,
{
    if upto > 0 {
        lemma_best_land(v, (upto - 1) as nat);
    }
}

// Spec: MANA-4, a land is tapped at most once until it untaps.
// Why: a land counted as untapped is there to tap.
pub proof fn lemma_first_untapped(battlefield: Seq<Permanent<nat>>, card: int, from: int)
    requires
        0 <= from <= battlefield.len(),
        exists|i: int|
            from <= i < battlefield.len() && !(#[trigger] battlefield[i]).tapped
                && battlefield[i].card == card,
    ensures
        ({
            let i = first_untapped(battlefield, card, from);
            from <= i < battlefield.len() && !battlefield[i].tapped && battlefield[i].card == card
        }),
    decreases battlefield.len() - from,
{
    if battlefield[from].tapped || battlefield[from].card != card {
        lemma_first_untapped(battlefield, card, from + 1);
    }
}

// Spec: MANA-1, only mana that was there.
// Why: the colour made for generic mana is one the land makes.
pub proof fn lemma_first_made(makes: Five<bool>, k: int)
    requires
        0 <= k < 5,
        exists|j: int| k <= j < 5 && #[trigger] makes.at(j),
    ensures
        k <= first_made(makes, k) < 5,
        makes.at(first_made(makes, k)),
    decreases 5 - k,
{
    let j = choose|j: int| k <= j < 5 && #[trigger] makes.at(j);
    if k < 4 && !makes.at(k) {
        lemma_first_made(makes, k + 1);
    }
}

// Spec: MANA-1, only mana that was there.
// Why: the land that serves is a land with an untapped permanent.
pub proof fn lemma_first_land(
    cards: Seq<Face>,
    lands: Seq<nat>,
    k: Option<int>,
    after: ManaCost,
    from: int,
)
    requires
        0 <= from,
    ensures
        first_land(cards, lands, k, after, from) matches Some(c) ==> from <= c < cards.len()
            && serves(cards, lands, k, after, c),
    decreases cards.len() - from,
{
    if from < cards.len() {
        lemma_first_land(cards, lands, k, after, from + 1);
    }
}

// Spec: MANA-1, only mana that was there.
// Why: the colour wanted is a colour.
pub proof fn lemma_wanted_colour(cost: ManaCost, k: int)
    requires
        0 <= k,
    ensures
        wanted_colour(cost, k) matches Some(j) ==> k <= j < 5 && cost.pips.at(j) > 0,
    decreases 5 - k,
{
    if k < 5 {
        lemma_wanted_colour(cost, k + 1);
    }
}

// Spec: MANA-1, casting takes mana that was there.
// Why: each move towards casting is legal.
pub proof fn lemma_legal_casting(s: State)
    requires
        main_phase(s.phase),
        plan(view(s)).len() > 0,
    ensures
        legal(s, casting(view(s), plan(view(s)))),
{
    let v = view(s);
    let p = plan(v);
    lemma_planned(v);
    let card = p[0];
    let cost = v.cards[card as int].cost;
    let left = rest(cost, v.my_pool);
    if left.total() == 0 {
        lemma_spending(v.my_pool, cost);
        lemma_casting_cost(s.cards[card as int]);
    } else {
        let k = wanted_colour(left, 0);
        lemma_wanted_colour(left, 0);
        let lands = untapped_lands(v.cards, v.my_battlefield);
        let after = less(needed(v.cards, v.my_pool, p), k);
        lemma_first_land(v.cards, lands, k, after, 0);
        if let Some(c) = first_land(v.cards, lands, k, after, 0) {
            assert(v.cards[c].land && meets(makes(v.cards[c]), any_colour()));
            let found = v.my_battlefield.filter(untapped_card(c));
            assert(lands[c] == found.len());
            assert(exists|i: int|
                0 <= i < v.my_battlefield.len() && !(#[trigger] v.my_battlefield[i]).tapped
                    && v.my_battlefield[i].card == c) by {
                broadcast use group_filter_ensures;

                let x = found[0];
                assert(untapped_card(c)(x));
                v.my_battlefield.lemma_filter_contains_rev(untapped_card(c), x);
                let i = choose|i: int|
                    0 <= i < v.my_battlefield.len() && v.my_battlefield[i] == x;
                assert(!v.my_battlefield[i].tapped && v.my_battlefield[i].card == c);
            }
            lemma_first_untapped(v.my_battlefield, c, 0);
            let place = first_untapped(v.my_battlefield, c, 0);
            assert(meets(makes(v.cards[c]), any_colour()));
            let colour = match k {
                Some(k) => k,
                None => first_made(makes(v.cards[c]), 0),
            };
            if k is None {
                let m = makes(v.cards[c]);
                assert(exists|j: int| 0 <= j < 5 && #[trigger] m.at(j)) by {
                    assert(m.at(0) || m.at(1) || m.at(2) || m.at(3) || m.at(4));
                }
                lemma_first_made(m, 0);
            }
            assert(makes(v.cards[c]).at(colour));
            lemma_tapping_cost();
            assert(ability(s, place, colour) == Some(tapping()));
            assert(pays_mana(s.me.pool, no_mana(), ManaCost::zero()));
        }
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: the program's choice is legal in any state that shows what it sees.
pub proof fn lemma_legal_choice(s: State)
    requires
        !(s.phase is Untap),
    ensures
        legal(s, choice(view(s))),
{
    let v = view(s);
    if v.phase is SecondMain {
        lemma_best_land(v, v.cards.len());
        if plan(v).len() > 0 {
            lemma_legal_casting(s);
        }
    }
}

// Spec: TURN-5, every action uses something up.
// Why: cards of different kinds are different cards of the hand.
pub proof fn lemma_copies_bound(cards: Seq<Face>, hand: Seq<HandCard<nat>>, order: Seq<nat>)
    requires
        order.no_duplicates(),
    ensures
        total(runs(cards, hand, order).map_values(|run: (nat, nat)| run.1)) <= hand.len(),
    decreases hand.len(),
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    let count = |h: Seq<HandCard<nat>>| runs(cards, h, order).map_values(|run: (nat, nat)| run.1);
    if hand.len() == 0 {
        assert(hand.to_multiset().len() == 0);
        assert forall|i: int| 0 <= i < order.len() implies #[trigger] count(hand)[i] == 0 by {}
        lemma_total_zero(count(hand));
    } else {
        let front = hand.drop_last();
        lemma_copies_bound(cards, front, order);
        assert(hand =~= front.push(hand.last()));
        let x = hand.last();
        if exists|r: int|
            0 <= r < order.len() && x == HandCard::Known(#[trigger] order[r]) && !cards[order[r] as int].land {
            let r = choose|r: int|
                0 <= r < order.len() && x == HandCard::Known(#[trigger] order[r])
                    && !cards[order[r] as int].land;
            assert(count(hand) =~= count(front).update(r, count(front)[r] + 1)) by {
                assert forall|i: int| 0 <= i < order.len() implies #[trigger] count(hand)[i]
                    == count(front).update(r, count(front)[r] + 1)[i] by {
                    if i != r {
                        assert(order[i] != order[r]);
                    }
                }
            }
            lemma_total_update(count(front), r, count(front)[r] + 1);
        } else {
            assert(count(hand) =~= count(front)) by {
                assert forall|i: int| 0 <= i < order.len() implies #[trigger] count(hand)[i]
                    == count(front)[i] by {
                    if !cards[order[i] as int].land {
                        assert(x != HandCard::Known(order[i]));
                    }
                }
            }
        }
    }
}

} // verus!
