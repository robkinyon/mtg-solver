//! Facts about the moves of [`crate::rules`].

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::sums::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;
#[cfg(verus_only)]
use turn_game::spec::Step;

verus! {

// Spec: SAFE-1, no count goes wrong.
// Why: how many are of a kind is a total of ones.
pub proof fn lemma_filter_total<A>(v: Seq<A>, holds: spec_fn(A) -> bool)
    ensures
        v.filter(holds).len() == total(Seq::new(v.len(), |i: int| if holds(v[i]) { 1nat } else { 0 })),
    decreases v.len(),
{
    reveal(Seq::filter);
    let ones = |w: Seq<A>| Seq::new(w.len(), |i: int| if holds(w[i]) { 1nat } else { 0 });
    if v.len() > 0 {
        lemma_filter_total(v.drop_last(), holds);
        assert(ones(v).drop_last() =~= ones(v.drop_last()));
    }
}

// Spec: PLAY-2, every game ends.
// Why: changing one thing changes a count by at most one.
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
{
    let ones = |w: Seq<A>| Seq::new(w.len(), |j: int| if holds(w[j]) { 1nat } else { 0 });
    let one = if holds(x) { 1nat } else { 0 };
    lemma_filter_total(v, holds);
    lemma_filter_total(v.update(i, x), holds);
    assert(ones(v.update(i, x)) =~= ones(v).update(i, one));
    lemma_total_update(ones(v), i, one);
}

// Spec: PLAY-2, every game ends.
// Why: a card arriving adds at most one to a count.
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

// Spec: TURN-6, a card is played only if it is held.
// Why: a card held has a place in the hand.
pub proof fn lemma_place_of(hand: Seq<HandCard<nat>>, card: nat, from: int)
    requires
        0 <= from <= hand.len(),
        exists|i: int| from <= i < hand.len() && hand[i] == HandCard::Known(card),
    ensures
        from <= place_of(hand, card, from) < hand.len(),
        hand[place_of(hand, card, from)] == HandCard::Known(card),
    decreases hand.len() - from,
{
    if hand[from] != HandCard::Known(card) {
        lemma_place_of(hand, card, from + 1);
    }
}

// Spec: TURN-5, every action uses something up.
// Why: playing a card takes one copy of it from the hand.
pub proof fn lemma_without(hand: Seq<HandCard<nat>>, card: nat)
    requires
        copies_in(hand, card) > 0,
    ensures
        0 <= place_of(hand, card, 0) < hand.len(),
        hand[place_of(hand, card, 0)] == HandCard::Known(card),
        without(hand, card).len() + 1 == hand.len(),
        without(hand, card).to_multiset() == hand.to_multiset().remove(HandCard::Known(card)),
{
    broadcast use group_to_multiset_ensures;

    assert(hand.contains(HandCard::Known(card)));
    lemma_place_of(hand, card, 0);
    let i = place_of(hand, card, 0);
    assert(hand.remove(i).to_multiset() == hand.to_multiset().remove(hand[i]));
}

// Spec: PLAY-2, every game ends.
// Why: no more things are untapped than there are.
pub proof fn lemma_untapped_bound(p: Player)
    ensures
        untapped_things(p) <= p.battlefield.len(),
{
    p.battlefield.lemma_filter_len(|x: Permanent<nat>| !x.tapped);
}

// Spec: MANA-2, a cost is paid as it is written.
// Why: casting asks for the card's mana and nothing else.
pub proof fn lemma_casting_cost(c: Face)
    ensures
        mana_in(casting_cost(c)) == c.cost,
        taps_in(casting_cost(c)) == 0,
{
    reveal_with_fuel(mana_in, 2);
    reveal_with_fuel(taps_in, 2);
    assert(casting_cost(c).drop_last() =~= Seq::empty());
}

// Spec: MANA-4, a land is tapped at most once until it untaps.
// Why: a card file's ability asks for tapping and no mana.
pub proof fn lemma_tapping_cost()
    ensures
        mana_in(tapping()) == ManaCost::zero(),
        taps_in(tapping()) == 1,
{
    reveal_with_fuel(mana_in, 2);
    reveal_with_fuel(taps_in, 2);
    assert(tapping().drop_last() =~= Seq::empty());
}

// Spec: PLAY-2, every game ends.
// Why: what comes first in the count outweighs all that can follow it.
proof fn lemma_outweighs(a: nat, b: nat, bound: nat, x: nat, y: nat)
    requires
        a < b,
        x < bound,
    ensures
        a * bound + x < b * bound + y,
{
    assert((a + 1) * bound == a * bound + bound) by (nonlinear_arith);
    assert((a + 1) * bound <= b * bound) by (nonlinear_arith)
        requires
            a + 1 <= b,
    ;
}

// Spec: PLAY-2, every game ends.
// Why: passing uses up part of a turn, or one of the draws to come.
proof fn lemma_pass_counts(s: State)
    requires
        !(s.phase is Untap),
        s.turn >= 1,
    ensures
        pass(s) matches Step::Next(t) ==> count(t) < count(s) && t.cards == s.cards && !(
        t.phase is Untap) && t.turn >= 1,
{
    if let Step::Next(t) = pass(s) {
        lemma_untapped_bound(t.me);
        lemma_untapped_bound(t.them);
        let cards = owned(s.me) + owned(s.them);
        if s.phase is End {
            assert(owned(t.me) == owned(s.them));
            assert(owned(t.them) == owned(s.me));
        } else {
            assert(owned(t.me) == owned(s.me));
            assert(owned(t.them) == owned(s.them));
        }
        let before: nat = if s.phase is Upkeep && s.turn > 1 {
            1
        } else {
            0
        };
        let after: nat = if t.phase is Upkeep && t.turn > 1 {
            1
        } else {
            0
        };
        let a = (t.me.library.len() + t.them.library.len() + 1 - after) * 7 + phases_left(t.phase);
        let b = (s.me.library.len() + s.them.library.len() + 1 - before) * 7 + phases_left(s.phase);
        assert(a < b);
        let rest = 2 * (t.me.hand.len() + t.them.hand.len()) + untapped_things(t.me)
            + untapped_things(t.them);
        lemma_outweighs(
            a as nat,
            b as nat,
            4 * cards + 1,
            rest,
            2 * (s.me.hand.len() + s.them.hand.len()) + untapped_things(s.me) + untapped_things(
                s.them,
            ),
        );
    }
}

// Spec: PLAY-2, every game ends.
// Why: a pass moves on, and a move within a phase uses something up.
pub proof fn lemma_move_counts(s: State, m: Move)
    requires
        legal(s, m),
        every_ability_taps(s.cards),
        s.turn >= 1,
    ensures
        apply(s, m) matches Step::Next(t) ==> count(t) < count(s) && t.cards == s.cards && !(
        t.phase is Untap) && t.turn >= 1,
{
    let open = |x: Permanent<nat>| !x.tapped;
    match m {
        Move::PlayLand(card) => {
            lemma_without(s.me.hand, card);
            lemma_filter_added(s.me.battlefield, arriving(card), open);
        },
        Move::Activate(place, colour, spend) => {
            let cost = ability(s, place as int, colour as int)->0;
            let c = s.me.battlefield[place as int].card as int;
            assert(s.cards[c].mana.at(colour as int) == Some(cost));
            assert(taps_in(cost) > 0);
            let tapped = Permanent { tapped: true, ..s.me.battlefield[place as int] };
            lemma_filter_update(s.me.battlefield, place as int, tapped, open);
        },
        Move::Cast(card, spend) => {
            lemma_casting_cost(s.cards[card as int]);
            lemma_without(s.me.hand, card);
            lemma_filter_added(s.me.battlefield, arriving(card), open);
        },
        Move::Pass => lemma_pass_counts(s),
    }
}

// Spec: MANA-1, only mana that was there.
// Why: a card file's card can tap for exactly the colours it makes.
pub proof fn lemma_makes(row: Row)
    ensures
        makes(face(row)) == row.makes,
{
    assert forall|k: int| 0 <= k < 5 implies #[trigger] makes(face(row)).at(k) == row.makes.at(k) by {
        assert(tapping().len() == 1);
    }
    assert(makes(face(row)).at(0) == row.makes.at(0));
    assert(makes(face(row)).at(1) == row.makes.at(1));
    assert(makes(face(row)).at(2) == row.makes.at(2));
    assert(makes(face(row)).at(3) == row.makes.at(3));
    assert(makes(face(row)).at(4) == row.makes.at(4));
}

} // verus!
