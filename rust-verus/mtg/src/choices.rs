//! Facts about the orders and counts the strategy chooses by.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::deck_list::*;
#[cfg(verus_only)]
use crate::greedy::runs;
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

// Spec: PLAY-3, the choice depends only on what is seen.
// Why: creatures are considered in one order only.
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

/// The cards in the order creatures are considered.
pub open spec fn ranked(cards: Seq<Face>) -> Seq<nat> {
    Seq::new(cards.len(), |c: int| c as nat).sort_by(by_rank(cards))
}

// Spec: SAFE-1, no index is out of range.
// Why: the order names each card once.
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

// Spec: SAFE-1, no number overflows.
// Why: there are no more creatures to consider than cards held.
pub proof fn lemma_candidates_fit(cards: Seq<Face>, hand: Seq<HandCard<nat>>)
    ensures
        total(runs(cards, hand, ranked(cards)).map_values(|run: (nat, nat)| run.1)) <= hand.len(),
{
    lemma_ranked(cards);
    lemma_copies_bound(cards, hand, ranked(cards));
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
            0 <= r < order.len() && x == HandCard::Known(#[trigger] order[r]) && (cards[order[r] as int].kind is Creature) {
            let r = choose|r: int|
                0 <= r < order.len() && x == HandCard::Known(#[trigger] order[r])
                    && (cards[order[r] as int].kind is Creature);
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
                    if cards[order[i] as int].kind is Creature {
                        assert(x != HandCard::Known(order[i]));
                    }
                }
            }
        }
    }
}

// Spec: MANA-2.1, lands are untapped or tapped.
// Why: a permanent added to a battlefield counts if it matches.
pub proof fn lemma_filter_added<A>(v: Seq<A>, x: A, holds: spec_fn(A) -> bool)
    ensures
        v.push(x).filter(holds).len() == v.filter(holds).len() + (if holds(x) {
            1nat
        } else {
            0
        }),
{
    reveal(Seq::filter);
    assert(v.push(x).drop_last() =~= v);
}

} // verus!
