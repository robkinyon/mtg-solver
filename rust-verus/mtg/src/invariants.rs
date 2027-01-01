//! What stays true of a state from move to move.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::sums::*;
#[cfg(verus_only)]
use turn_game::Side;
#[cfg(verus_only)]
use turn_game::spec::Step;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

// ---- Finding things. ----

// Spec: TURN-6, a move names a permanent there is.
// Why: what is found has the number asked for.
pub proof fn lemma_find(field: Seq<Permanent<nat>>, number: nat)
    ensures
        0 <= find(field, number) <= field.len(),
        find(field, number) < field.len() ==> field[find(field, number)].number == number,
        forall|j: int| 0 <= j < find(field, number) ==> (#[trigger] field[j]).number != number,
    decreases field.len(),
{
    if field.len() > 0 && field[0].number != number {
        let rest = field.drop_first();
        lemma_find(rest, number);
        assert forall|j: int| 0 <= j < find(field, number) implies (#[trigger] field[j]).number
            != number by {
            if j > 0 {
                assert(rest[j - 1] == field[j]);
            }
        }
    }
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
}

// ---- The dead leave. ----

// Spec: COMBAT-3, what dies goes to the graveyard.
// Why: the battlefield and the graveyard share what there was, and only the
// living stay.
pub proof fn lemma_bury(cards: Seq<Face>, p: Player)
    ensures
        bury(cards, p).battlefield.len() + bury(cards, p).graveyard.len() == p.battlefield.len()
            + p.graveyard.len(),
        bury(cards, p).graveyard.len() >= p.graveyard.len(),
        forall|i: int|
            0 <= i < bury(cards, p).battlefield.len() ==> p.battlefield.contains(
                #[trigger] bury(cards, p).battlefield[i],
            ) && !dies(cards, bury(cards, p).battlefield[i]),
{
    lemma_parted(p.battlefield, |x: Permanent<nat>| !dies(cards, x), |x: Permanent<nat>| dies(cards, x));
}

// Spec: COMBAT-3 and KEY-1.10, what leaves goes to the graveyard.
// Why: what stays and what goes share what there was.
pub proof fn lemma_parted(
    field: Seq<Permanent<nat>>,
    stays: spec_fn(Permanent<nat>) -> bool,
    goes: spec_fn(Permanent<nat>) -> bool,
)
    requires
        forall|x: Permanent<nat>| #[trigger] goes(x) == !stays(x),
    ensures
        field.filter(stays).len() + field.filter(goes).len() == field.len(),
        forall|i: int|
            0 <= i < field.filter(stays).len() ==> field.contains(#[trigger] field.filter(stays)[i])
                && stays(field.filter(stays)[i]),
    decreases field.len(),
{
    reveal(Seq::filter);
    if field.len() > 0 {
        lemma_parted(field.drop_last(), stays, goes);
        let x = field.last();
        assert(field =~= field.drop_last().push(x));
        if stays(x) {
            assert(!goes(x));
            assert(field.filter(stays) =~= field.drop_last().filter(stays).push(x));
            assert(field.filter(goes) =~= field.drop_last().filter(goes));
        } else {
            assert(goes(x));
            assert(field.filter(stays) =~= field.drop_last().filter(stays));
            assert(field.filter(goes) =~= field.drop_last().filter(goes).push(x));
        }
        assert forall|i: int| 0 <= i < field.filter(stays).len() implies field.contains(
            #[trigger] field.filter(stays)[i],
        ) && stays(field.filter(stays)[i]) by {
            let kept = field.drop_last().filter(stays);
            if i < kept.len() {
                let y = kept[i];
                assert(field.filter(stays)[i] == y);
                assert(field.drop_last().contains(y));
                let j = choose|j: int| 0 <= j < field.len() - 1 && field.drop_last()[j] == y;
                assert(field[j] == y);
            } else {
                assert(field.filter(stays)[i] == x);
                assert(field[field.len() - 1] == x);
            }
        }
    }
}

// Spec: PLAY-2, every game ends.
// Why: what stays keeps its order, so numbers stay apart.
proof fn lemma_kept_numbers(field: Seq<Permanent<nat>>, holds: spec_fn(Permanent<nat>) -> bool)
    requires
        numbers(field).no_duplicates(),
    ensures
        numbers(field.filter(holds)).no_duplicates(),
        forall|i: int|
            0 <= i < field.filter(holds).len() ==> numbers(field).contains(
                #[trigger] numbers(field.filter(holds))[i],
            ),
    decreases field.len(),
{
    reveal(Seq::filter);
    if field.len() > 0 {
        let front = field.drop_last();
        let x = field.last();
        assert(numbers(front) =~= numbers(field).drop_last());
        lemma_kept_numbers(front, holds);
        let kept = front.filter(holds);
        assert forall|i: int| 0 <= i < kept.len() implies numbers(field).contains(
            #[trigger] numbers(kept)[i],
        ) && numbers(kept)[i] != x.number by {
            assert(numbers(front).contains(numbers(kept)[i]));
            let j = choose|j: int| 0 <= j < front.len() && numbers(front)[j] == numbers(kept)[i];
            assert(numbers(field)[j] == numbers(kept)[i]);
            assert(numbers(field)[field.len() - 1] == x.number);
        }
        if holds(x) {
            assert(field.filter(holds) =~= kept.push(x));
            assert(numbers(kept.push(x)) =~= numbers(kept).push(x.number));
            assert(numbers(field)[field.len() - 1] == x.number);
        }
    }
}

// ---- Permanents' numbers stay apart. ----

/// What [`numbered`] says of each side.
pub open spec fn apart(s: State) -> bool {
    let a = numbers(s.a.battlefield);
    let b = numbers(s.b.battlefield);
    &&& a.no_duplicates() && b.no_duplicates()
    &&& forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() ==> #[trigger] a[i] != #[trigger] b[j]
    &&& forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] < s.next
    &&& forall|i: int| 0 <= i < b.len() ==> #[trigger] b[i] < s.next
}

// Spec: COMBAT-2, a number names one permanent.
// Why: numbers apart in all are apart on each side and between them.
pub proof fn lemma_parts(s: State)
    requires
        numbered(s),
    ensures
        apart(s),
{
    let a = numbers(s.a.battlefield);
    let b = numbers(s.b.battlefield);
    let all = a + b;
    assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() implies #[trigger] a[i]
        != #[trigger] b[j] by {
        assert(all[i] == a[i] && all[a.len() + j] == b[j]);
    }
    assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < a.len() && i != j implies a[i]
        != a[j] by {
        assert(all[i] == a[i] && all[j] == a[j]);
    }
    assert forall|i: int, j: int| 0 <= i < b.len() && 0 <= j < b.len() && i != j implies b[i]
        != b[j] by {
        assert(all[a.len() + i] == b[i] && all[a.len() + j] == b[j]);
    }
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] < s.next by {
        assert(all[i] == a[i]);
    }
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] < s.next by {
        assert(all[a.len() + i] == b[i]);
    }
}

// Spec: PLAY-2, every game ends.
// Why: numbers apart on each side and between them are apart in all.
proof fn lemma_together(s: State)
    requires
        apart(s),
    ensures
        numbered(s),
{
    let a = numbers(s.a.battlefield);
    let b = numbers(s.b.battlefield);
    let all = a + b;
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] < s.next by {
        if i < a.len() {
            assert(all[i] == a[i]);
        } else {
            assert(all[i] == b[i - a.len()]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() && i != j implies all[i]
        != all[j] by {
        if i < a.len() && j >= a.len() {
            assert(a[i] != b[j - a.len()]);
        } else if j < a.len() && i >= a.len() {
            assert(a[j] != b[i - a.len()]);
        } else if i >= a.len() {
            assert(b[i - a.len()] != b[j - a.len()]);
        }
    }
}

// Spec: PLAY-2, every game ends.
// Why: removing permanents keeps the numbers of the rest apart.
proof fn lemma_numbered_filter(t: State, u: State, holds: spec_fn(Permanent<nat>) -> bool)
    requires
        numbered(t),
        u.next == t.next,
        u.a.battlefield == t.a.battlefield.filter(holds) || u.a.battlefield == t.a.battlefield,
        u.b.battlefield == t.b.battlefield.filter(holds) || u.b.battlefield == t.b.battlefield,
    ensures
        numbered(u),
{
    lemma_parts(t);
    lemma_kept_numbers(t.a.battlefield, holds);
    lemma_kept_numbers(t.b.battlefield, holds);
    let a = numbers(u.a.battlefield);
    let b = numbers(u.b.battlefield);
    let ta = numbers(t.a.battlefield);
    let tb = numbers(t.b.battlefield);
    assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() implies #[trigger] a[i]
        != #[trigger] b[j] by {
        assert(ta.contains(a[i]));
        assert(tb.contains(b[j]));
        let m = choose|m: int| 0 <= m < ta.len() && ta[m] == a[i];
        let n = choose|n: int| 0 <= n < tb.len() && tb[n] == b[j];
        assert(ta[m] != tb[n]);
    }
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] < u.next by {
        assert(ta.contains(a[i]));
        let m = choose|m: int| 0 <= m < ta.len() && ta[m] == a[i];
        assert(ta[m] < t.next);
    }
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] < u.next by {
        assert(tb.contains(b[i]));
        let n = choose|n: int| 0 <= n < tb.len() && tb[n] == b[i];
        assert(tb[n] < t.next);
    }
    lemma_together(u);
}

// Spec: COMBAT-2, a number names one permanent.
// Why: a permanent found on one side is not on the other.
pub proof fn lemma_on_one_side(s: State, number: nat, side: Side)
    requires
        apart(s),
        on_field(s.player(side).battlefield, number),
    ensures
        !on_field(s.player(side.spec_other()).battlefield, number),
{
    let mine = s.player(side).battlefield;
    let other = s.player(side.spec_other()).battlefield;
    lemma_find(mine, number);
    lemma_find(other, number);
    if on_field(other, number) {
        let i = find(mine, number);
        let j = find(other, number);
        assert(numbers(mine)[i] == number);
        assert(numbers(other)[j] == number);
        if side is A {
            assert(numbers(s.a.battlefield)[i] != numbers(s.b.battlefield)[j]);
        } else {
            assert(numbers(s.a.battlefield)[j] != numbers(s.b.battlefield)[i]);
        }
    }
}

// ---- Every state play comes to is playable. ----

// Spec: TURN-5, damage is divided before it is dealt.
// Why: what is left to divide depends only on what is on the table.
pub proof fn lemma_same_to_give(s: State, t: State)
    requires
        s.a == t.a && s.b == t.b && s.active == t.active && s.cards == t.cards && s.phase == t.phase,
    ensures
        left_to_give(s) == left_to_give(t),
{
    let field = s.player(s.active).battlefield;
    assert(Seq::new(field.len(), |i: int| to_give(s, field[i].number)) =~= Seq::new(
        field.len(),
        |i: int| to_give(t, field[i].number),
    ));
}

/// The parts of [`playable`] that hold before state-based actions too.
pub open spec fn formed(s: State) -> bool {
    &&& cards_sound(s.cards)
    &&& !(s.phase is Untap) && s.turn >= 1
    &&& cards_known(s.cards.len(), s.a) && cards_known(s.cards.len(), s.b)
    &&& forall|i: int| 0 <= i < s.stack.len() ==> (#[trigger] s.stack[i]).card < s.cards.len()
    &&& numbered(s)
}

/// The same permanents in the same places, by number and card.
pub open spec fn same_field(a: Seq<Permanent<nat>>, b: Seq<Permanent<nat>>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int|
        0 <= i < a.len() ==> (#[trigger] b[i]).number == a[i].number && b[i].card == a[i].card
}

// Spec: PLAY-2, every game ends.
// Why: rearranged things are as well numbered and as well known as before.
pub proof fn lemma_rearranged(s: State, t: State)
    requires
        formed(s),
        t.cards == s.cards && t.next == s.next,
        !(t.phase is Untap) && t.turn >= 1,
        same_field(s.a.battlefield, t.a.battlefield),
        same_field(s.b.battlefield, t.b.battlefield),
        t.a.hand == s.a.hand && t.b.hand == s.b.hand,
        t.a.library == s.a.library && t.b.library == s.b.library,
        forall|i: int| 0 <= i < t.stack.len() ==> (#[trigger] t.stack[i]).card < s.cards.len(),
    ensures
        formed(t),
{
    assert(numbers(t.a.battlefield) =~= numbers(s.a.battlefield));
    assert(numbers(t.b.battlefield) =~= numbers(s.b.battlefield));
    assert forall|i: int| 0 <= i < t.a.battlefield.len() implies (
    #[trigger] t.a.battlefield[i]).card < s.cards.len() by {
        assert(s.a.battlefield[i].card < s.cards.len());
    }
    assert forall|i: int| 0 <= i < t.b.battlefield.len() implies (
    #[trigger] t.b.battlefield[i]).card < s.cards.len() by {
        assert(s.b.battlefield[i].card < s.cards.len());
    }
}

// Spec: PLAY-2, every game ends.
// Why: a card arriving gets a number no other has.
proof fn lemma_arrives(s: State, side: Side, card: nat)
    requires
        formed(s),
        card < s.cards.len(),
    ensures
        formed(arrive(s, side, card)),
{
    let t = arrive(s, side, card);
    lemma_parts(s);
    let p = s.player(side);
    let q = t.player(side);
    if q.battlefield != p.battlefield {
        assert(numbers(q.battlefield) =~= numbers(p.battlefield).push(s.next));
    }
    assert(apart(t));
    assert forall|i: int| 0 <= i < q.battlefield.len() implies (
    #[trigger] q.battlefield[i]).card < s.cards.len() by {
        if i < p.battlefield.len() {
            assert(q.battlefield[i] == p.battlefield[i]);
        }
    }
    lemma_together(t);
}

// Spec: PLAY-2, every game ends.
// Why: a permanent leaving for the graveyard leaves the rest as they were.
proof fn lemma_leaves(s: State, side: Side, i: int, t: State)
    requires
        formed(s),
        0 <= i < s.player(side).battlefield.len(),
        t.cards == s.cards && t.turn == s.turn && t.phase == s.phase && t.next == s.next,
        t.player(side).battlefield == s.player(side).battlefield.remove(i),
        t.player(side.spec_other()).battlefield == s.player(side.spec_other()).battlefield,
        t.a.hand == s.a.hand && t.b.hand == s.b.hand,
        t.a.library == s.a.library && t.b.library == s.b.library,
        forall|k: int| 0 <= k < t.stack.len() ==> (#[trigger] t.stack[k]).card < s.cards.len(),
    ensures
        formed(t),
{
    lemma_parts(s);
    let p = s.player(side);
    let q = t.player(side);
    assert(numbers(q.battlefield) =~= numbers(p.battlefield).remove(i));
    assert(apart(t));
    lemma_together(t);
    assert forall|k: int| 0 <= k < q.battlefield.len() implies (
    #[trigger] q.battlefield[k]).card < s.cards.len() by {
        let j = if k < i {
            k
        } else {
            k + 1
        };
        assert(q.battlefield[k] == p.battlefield[j]);
    }
}

// Spec: PLAY-2, every game ends.
// Why: a card leaving a hand leaves the rest known.
proof fn lemma_without_known(n: nat, p: Player, card: nat)
    requires
        cards_known(n, p),
        copies_in(p.hand, card) > 0,
    ensures
        cards_known(n, Player { hand: without(p.hand, card), ..p }),
        card < n,
{
    lemma_without(p.hand, card);
    let i = place_of(p.hand, card, 0);
    let q = without(p.hand, card);
    assert(p.hand[i] matches HandCard::Known(c) && c < n);
    assert forall|k: int| 0 <= k < q.len() implies (#[trigger] q[k] matches HandCard::Known(c) && c
        < n) by {
        let j = if k < i {
            k
        } else {
            k + 1
        };
        assert(q[k] == p.hand[j]);
    }
}

// Spec: PLAY-2, every game ends.
// Why: state-based actions leave a state anyone may move in.
proof fn lemma_settled(t: State)
    requires
        formed(t),
        t.priority is Some,
        !(t.phase is Cleanup),
    ensures
        settle(t) matches Step::Next(u) ==> playable(u),
{
    if settle(t) is Next {
        let u = settle(t)->Next_0;
        lemma_bury(t.cards, t.a);
        lemma_bury(t.cards, t.b);
        assert(cards_known(t.cards.len(), u.a)) by {
            assert forall|i: int| 0 <= i < u.a.battlefield.len() implies (
            #[trigger] u.a.battlefield[i]).card < t.cards.len() by {
                let x = u.a.battlefield[i];
                assert(t.a.battlefield.contains(x));
                let j = choose|j: int| 0 <= j < t.a.battlefield.len() && t.a.battlefield[j] == x;
                assert(t.a.battlefield[j].card < t.cards.len());
            }
        }
        assert(cards_known(t.cards.len(), u.b)) by {
            assert forall|i: int| 0 <= i < u.b.battlefield.len() implies (
            #[trigger] u.b.battlefield[i]).card < t.cards.len() by {
                let x = u.b.battlefield[i];
                assert(t.b.battlefield.contains(x));
                let j = choose|j: int| 0 <= j < t.b.battlefield.len() && t.b.battlefield[j] == x;
                assert(t.b.battlefield[j].card < t.cards.len());
            }
        }
        lemma_numbered_filter(t, u, |p: Permanent<nat>| !dies(t.cards, p));
    }
}

// Spec: PLAY-2, every game ends.
// Why: what an effect does keeps a state well formed.
proof fn lemma_affect_formed(s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>)
    requires
        formed(s),
        still_there(s, target),
    ensures
        formed(affect(s, item, effect, target)),
        affect(s, item, effect, target).phase == s.phase,
        affect(s, item, effect, target).priority == s.priority,
{
    let t = affect(s, item, effect, target);
    if t == s {
        return;
    }
    match (effect, target) {
        (Effect::Damage(_), Target::Player(_)) => lemma_rearranged(s, t),
        (Effect::Damage(_) | Effect::Pump(..) | Effect::Grant(_), Target::Creature(c)) => {
            lemma_find(s.a.battlefield, c);
            lemma_find(s.b.battlefield, c);
            lemma_rearranged(s, t);
        },
        (Effect::Destroy(..), Target::Creature(c)) => {
            lemma_find(s.a.battlefield, c);
            lemma_find(s.b.battlefield, c);
            if on_field(s.a.battlefield, c) {
                lemma_leaves(s, Side::A, find(s.a.battlefield, c), t);
            } else {
                lemma_leaves(s, Side::B, find(s.b.battlefield, c), t);
            }
        },
        _ => {},
    }
}

// Spec: SPELL-1.1
// Why: no effect of a list ends a step or a turn, draws, or touches the stack
// or the card list.
pub proof fn lemma_run_in_step(s: State, item: StackItem<nat>, effects: Seq<Effect>)
    ensures
        run_effects(s, item, effects).turn == s.turn,
        run_effects(s, item, effects).phase == s.phase,
        run_effects(s, item, effects).cards == s.cards,
        run_effects(s, item, effects).active == s.active,
        run_effects(s, item, effects).stack == s.stack,
        run_effects(s, item, effects).passed == s.passed,
        run_effects(s, item, effects).attacked == s.attacked,
        run_effects(s, item, effects).a.library == s.a.library,
        run_effects(s, item, effects).b.library == s.b.library,
    decreases effects.len(),
{
    if effects.len() > 0 {
        lemma_run_in_step(s, item, effects.drop_last());
    }
}

// Spec: PLAY-2, every game ends.
// Why: a list of effects keeps a state well formed, effect by effect.
pub proof fn lemma_run_formed(s: State, item: StackItem<nat>, effects: Seq<Effect>)
    requires
        formed(s),
    ensures
        formed(run_effects(s, item, effects)),
        run_effects(s, item, effects).phase == s.phase,
        run_effects(s, item, effects).priority == s.priority,
    decreases effects.len(),
{
    if effects.len() > 0 {
        lemma_run_formed(s, item, effects.drop_last());
        let x = run_effects(s, item, effects.drop_last());
        if effects.last() is AddMana {
            lemma_rearranged(x, act(x, item, effects.last()));
        } else if item.target is Some && still_there(x, item.target->0) {
            lemma_affect_formed(x, item, effects.last(), item.target->0);
        }
    }
}

// Spec: PLAY-2, every game ends.
// Why: ending the turn keeps a state well formed.
proof fn lemma_end_turn(s: State)
    requires
        formed(s),
        s.stack.len() == 0,
    ensures
        formed(end_turn(s)),
        end_turn(s).phase is Upkeep,
        end_turn(s).priority == Some(s.active.spec_other()),
{
    lemma_rearranged(s, end_turn(s));
}

// Spec: PLAY-2, every game ends.
// Why: moving on keeps a state well formed, and someone to move.
proof fn lemma_advance(s: State)
    requires
        playable(s),
        s.priority is Some,
        s.stack.len() == 0,
    ensures
        advance(s) matches Step::Next(t) ==> formed(t) && (t.priority is Some ==> !(t.phase is Cleanup))
            && (t.priority is None ==> standing(t)),
{
    if advance(s) is Next {
        let t = advance(s)->Next_0;
        match s.phase {
            Phase::End => {
                let e = enter(s, Phase::Cleanup);
                lemma_rearranged(s, e);
                if e.player(e.active).hand.len() > HAND_LIMIT {
                    lemma_rearranged(s, t);
                } else {
                    lemma_end_turn(e);
                }
            },
            Phase::Upkeep => {
                let u = give(enter(s, Phase::Draw), s.active);
                lemma_rearranged(s, u);
                if u.turn != 1 {
                    let p = u.player(s.active);
                    assert(p.library[0] < s.cards.len());
                    let q = draw(p);
                    assert forall|k: int| 0 <= k < q.hand.len() implies (#[trigger] q.hand[k]
                        matches HandCard::Known(c) && c < s.cards.len()) by {
                        if k < p.hand.len() {
                            assert(q.hand[k] == p.hand[k]);
                        }
                    }
                    assert forall|k: int| 0 <= k < q.library.len() implies #[trigger] q.library[k]
                        < s.cards.len() by {
                        assert(q.library[k] == p.library[k + 1]);
                    }
                }
            },
            Phase::DeclareBlockers | Phase::EarlyDamage => {
                lemma_rearranged(s, t);
                if t.priority is None {
                    lemma_same_to_give(t, enter_damage(s));
                }
            },
            _ => {
                lemma_rearranged(s, t);
            },
        }
    }
}

// Spec: PLAY-2, every game ends.
// Why: resolving keeps a state well formed.
proof fn lemma_resolve(s: State)
    requires
        playable(s),
        s.priority is Some,
        s.stack.len() > 0,
    ensures
        formed(resolve(s)),
        resolve(s).priority == Some(s.active),
        resolve(s).phase == s.phase,
{
    let item = s.stack.last();
    let u = give(State { stack: s.stack.drop_last(), ..s }, s.active);
    assert(s.stack[s.stack.len() - 1].card < s.cards.len());
    assert forall|k: int| 0 <= k < u.stack.len() implies (#[trigger] u.stack[k]).card
        < s.cards.len() by {
        assert(u.stack[k] == s.stack[k]);
    }
    lemma_rearranged(s, u);
    if creature_spell(s.cards, item) {
        lemma_arrives(u, item.controller, item.card);
    } else {
        let effects = effects_of_item(u.cards, item);
        let after = if mana_only(effects) || has_legal_target(u, item) {
            run_effects(u, item, effects)
        } else {
            u
        };
        lemma_run_formed(u, item, effects);
        if item.ability is None {
            lemma_rearranged(after, spent(after, item));
        }
    }
}

// Spec: PLAY-2, every game ends.
// Why: every state a legal move leads to is one a move can be made in.
pub proof fn lemma_keeps_playable(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
    ensures
        apply(s, m) matches Step::Next(t) ==> playable(t),
{
    lemma_keeps_formed(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        if t.priority is Some {
            lemma_settled(t);
        }
    }
}

// Spec: PLAY-2, every game ends.
// Why: before state-based actions a move leaves a state well formed, with
// someone to move.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_keeps_formed(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
    ensures
        effect_of_move(s, m) matches Step::Next(t) ==> formed(t) && (t.priority is Some ==> !(
        t.phase is Cleanup)) && (t.priority is None ==> standing(t)),
{
    if effect_of_move(s, m) is Won {
        return;
    }
    let side = s.actor();
    let me = s.player(side);
    let t = effect_of_move(s, m)->Next_0;
    match m {
        Move::PlayLand(card) => {
            let p = Player { hand: without(me.hand, card), lands_played: me.lands_played + 1, ..me };
            let u = State { passed: false, ..s }.with(side, p);
            lemma_without_known(s.cards.len(), me, card);
            assert(numbers(u.a.battlefield) =~= numbers(s.a.battlefield));
            assert(numbers(u.b.battlefield) =~= numbers(s.b.battlefield));
            assert(formed(u));
            lemma_arrives(u, side, card);
        },
        Move::Cast(card, spend, target) => {
            lemma_without_known(s.cards.len(), me, card);
            assert forall|k: int| 0 <= k < t.stack.len() implies (#[trigger] t.stack[k]).card
                < s.cards.len() by {
                if k < s.stack.len() {
                    assert(t.stack[k] == s.stack[k]);
                }
            }
            assert(numbers(t.a.battlefield) =~= numbers(s.a.battlefield));
            assert(numbers(t.b.battlefield) =~= numbers(s.b.battlefield));
            assert(formed(t));
        },
        Move::Activate(number, ability, spend, target) => {
            let i = find(me.battlefield, number);
            let card = me.battlefield[i].card;
            let used = s.cards[card as int].abilities[ability as int];
            lemma_find(me.battlefield, number);
            assert(me.battlefield[i].card < s.cards.len());
            assert forall|k: int| 0 <= k < t.stack.len() implies (#[trigger] t.stack[k]).card
                < s.cards.len() by {
                if k < s.stack.len() {
                    assert(t.stack[k] == s.stack[k]);
                }
            }
            if sacrifices_in(used.cost) > 0 {
                lemma_leaves(s, side, i, t);
            } else {
                lemma_rearranged(s, t);
            }
        },
        Move::Attack(number) => {
            lemma_find(me.battlefield, number);
            lemma_rearranged(s, t);
        },
        Move::Block(blocker, attacker) => {
            lemma_find(me.battlefield, blocker);
            let i = find(me.battlefield, blocker);
            let q = Permanent {
                combat: Combat::Blocking { attacker, assigned: 0 },
                ..me.battlefield[i]
            };
            let u = s.with(side, Player { battlefield: me.battlefield.update(i, q), ..me });
            lemma_rearranged(s, u);
            lemma_find(u.a.battlefield, attacker);
            lemma_find(u.b.battlefield, attacker);
            lemma_parts(u);
            assert(side == s.active.spec_other());
            lemma_on_one_side(u, attacker, s.active);
            lemma_rearranged(u, t);
        },
        Move::Assign(blocker) => {
            lemma_find(s.a.battlefield, blocker);
            lemma_find(s.b.battlefield, blocker);
            lemma_parts(s);
            lemma_on_one_side(s, blocker, side.spec_other());
            let u = on_creature(s, blocker, assign_one());
            lemma_rearranged(s, u);
            lemma_rearranged(u, t);
            if t.priority is None {
                lemma_same_to_give(u, t);
            }
        },
        Move::Discard(card) => {
            lemma_without_known(s.cards.len(), me, card);
            let p = Player {
                hand: without(me.hand, card),
                graveyard: me.graveyard.push(card),
                ..me
            };
            let u = s.with(side, p);
            assert(numbers(u.a.battlefield) =~= numbers(s.a.battlefield));
            assert(numbers(u.b.battlefield) =~= numbers(s.b.battlefield));
            assert(formed(u));
            if u.player(u.active).hand.len() <= HAND_LIMIT {
                lemma_end_turn(u);
            } else {
                lemma_rearranged(u, t);
            }
        },
        Move::Keep(number) => {
            lemma_find(me.battlefield, number);
            let card = me.battlefield[find(me.battlefield, number)].card;
            let stays = stays_with(card, number);
            lemma_parted(me.battlefield, stays, goes_with(card, number));
            lemma_numbered_filter(s, t, stays);
            assert forall|i: int| 0 <= i < t.player(side).battlefield.len() implies (
            #[trigger] t.player(side).battlefield[i]).card < s.cards.len() by {
                let x = t.player(side).battlefield[i];
                assert(me.battlefield.contains(x));
                let j = choose|j: int| 0 <= j < me.battlefield.len() && me.battlefield[j] == x;
                assert(me.battlefield[j].card < s.cards.len());
            }
        },
        Move::Pass => if !s.passed {
            lemma_rearranged(s, t);
        } else if s.stack.len() > 0 {
            lemma_resolve(s);
        } else {
            lemma_advance(s);
        },
        Move::Done => {
            lemma_rearranged(s, t);
        },
    }
}

} // verus!
