//! Why no card is made or lost (DECK-3.1): every move takes a card from one zone
//! and puts it in another.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::choices::lemma_filter_added;
#[cfg(verus_only)]
use crate::invariants::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::statements::{owned, spell_by, spells};
#[cfg(verus_only)]
use turn_game::Side;
#[cfg(verus_only)]
use turn_game::spec::Step;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

/// The cards of the permanents of `field`.
spec fn cards_on(field: Seq<Permanent<nat>>) -> Seq<nat> {
    field.map_values(|p: Permanent<nat>| p.card)
}

/// How many of a card a player has anywhere but on the stack.
spec fn kept_by(p: Player, card: nat) -> nat {
    copies_in(p.hand, card) + p.library.to_multiset().count(card) + cards_on(
        p.battlefield,
    ).to_multiset().count(card) + p.graveyard.to_multiset().count(card)
}

/// Every card count of each player, and each deck, is as it was.
spec fn same_cards(s: State, t: State) -> bool {
    &&& t.a.deck == s.a.deck && t.b.deck == s.b.deck
    &&& forall|side: Side, card: nat| #[trigger] owned(t, side, card) == owned(s, side, card)
}

// Spec: DECK-3.1
// Why: a count is one of what the player keeps and one of their spells.
proof fn lemma_owned_is(s: State, side: Side, card: nat)
    ensures
        owned(s, side, card) == kept_by(s.player(side), card) + spells(s.stack, side, card),
{
}

// Spec: DECK-3.1
// Why: with the stack as it was, a player's cards are counted by themselves.
proof fn lemma_same_players(s: State, t: State)
    requires
        t.stack == s.stack,
        t.a.deck == s.a.deck && t.b.deck == s.b.deck,
        forall|card: nat| #[trigger] kept_by(t.a, card) == kept_by(s.a, card),
        forall|card: nat| #[trigger] kept_by(t.b, card) == kept_by(s.b, card),
    ensures
        same_cards(s, t),
{
    assert forall|side: Side, card: nat| #[trigger] owned(t, side, card) == owned(s, side, card) by {
        lemma_owned_is(s, side, card);
        lemma_owned_is(t, side, card);
        assert(kept_by(t.player(side), card) == kept_by(s.player(side), card));
    }
}

// Spec: DECK-3.1
// Why: permanents changed in other ways are of the same cards.
proof fn lemma_changed(p: Player, q: Player)
    requires
        q.hand == p.hand,
        q.library == p.library,
        q.graveyard == p.graveyard,
        q.battlefield.len() == p.battlefield.len(),
        forall|i: int|
            0 <= i < p.battlefield.len() ==> (#[trigger] q.battlefield[i]).card
                == p.battlefield[i].card,
    ensures
        forall|card: nat| #[trigger] kept_by(q, card) == kept_by(p, card),
{
    assert(cards_on(q.battlefield) =~= cards_on(p.battlefield));
}

// Spec: DECK-3.1
// Why: what dies goes from the battlefield to the graveyard.
proof fn lemma_buried(
    field: Seq<Permanent<nat>>,
    lives: spec_fn(Permanent<nat>) -> bool,
    died: spec_fn(Permanent<nat>) -> bool,
    card: nat,
)
    requires
        forall|x: Permanent<nat>| #[trigger] died(x) == !lives(x),
    ensures
        cards_on(field.filter(lives)).to_multiset().count(card) + cards_on(
            field.filter(died),
        ).to_multiset().count(card) == cards_on(field).to_multiset().count(card),
    decreases field.len(),
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    reveal(Seq::filter);
    if field.len() > 0 {
        let front = field.drop_last();
        let x = field.last();
        lemma_buried(front, lives, died, card);
        assert(cards_on(field) =~= cards_on(front).push(x.card));
        if died(x) {
            assert(!lives(x));
            assert(field.filter(died) == front.filter(died).push(x));
            assert(field.filter(lives) == front.filter(lives));
            assert(cards_on(field.filter(died)) =~= cards_on(front.filter(died)).push(x.card));
        } else {
            assert(lives(x));
            assert(field.filter(lives) == front.filter(lives).push(x));
            assert(field.filter(died) == front.filter(died));
            assert(cards_on(field.filter(lives)) =~= cards_on(front.filter(lives)).push(x.card));
        }
    } else {
        assert(field.filter(lives) =~= Seq::empty());
        assert(field.filter(died) =~= Seq::empty());
        assert(field =~= Seq::empty());
        assert(cards_on(field) =~= Seq::empty());
        assert(cards_on(field.filter(lives)) =~= Seq::empty());
        assert(cards_on(field.filter(died)) =~= Seq::empty());
    }
}

// Spec: DECK-3.1
// Why: state-based actions only move the dead.
proof fn lemma_settled_cards(s: State)
    ensures
        settle(s) matches Step::Next(t) ==> same_cards(s, t),
{
    if let Step::Next(t) = settle(s) {
        lemma_bury_keeps(s.cards, s.a);
        lemma_bury_keeps(s.cards, s.b);
        lemma_same_players(s, t);
    }
}

// Spec: DECK-3.1
// Why: each permanent that leaves joins the graveyard.
proof fn lemma_bury_keeps(cards: Seq<Face>, p: Player)
    ensures
        forall|card: nat| #[trigger] kept_by(bury(cards, p), card) == kept_by(p, card),
        bury(cards, p).deck == p.deck,
{
    lemma_parted_keeps(
        p,
        bury(cards, p),
        |x: Permanent<nat>| !dies(cards, x),
        |x: Permanent<nat>| dies(cards, x),
    );
}

// Spec: DECK-3.1
// Why: what leaves the battlefield is in the graveyard.
proof fn lemma_parted_keeps(
    p: Player,
    q: Player,
    stays: spec_fn(Permanent<nat>) -> bool,
    goes: spec_fn(Permanent<nat>) -> bool,
)
    requires
        forall|x: Permanent<nat>| #[trigger] goes(x) == !stays(x),
        q == (Player {
            battlefield: p.battlefield.filter(stays),
            graveyard: p.graveyard + p.battlefield.filter(goes).map_values(
                |x: Permanent<nat>| x.card,
            ),
            ..p
        }),
    ensures
        forall|card: nat| #[trigger] kept_by(q, card) == kept_by(p, card),
        q.deck == p.deck,
{
    assert forall|card: nat| #[trigger] kept_by(q, card) == kept_by(p, card) by {
        lemma_buried(p.battlefield, stays, goes, card);
        let gone = p.battlefield.filter(goes);
        assert(gone.map_values(|x: Permanent<nat>| x.card) == cards_on(gone));
        lemma_multiset_commutative(p.graveyard, cards_on(gone));
    }
}

// Spec: DECK-3.1
// Why: a permanent put into the graveyard is counted there instead.
proof fn lemma_left(p: Player, i: int, q: Player)
    requires
        0 <= i < p.battlefield.len(),
        q.hand == p.hand,
        q.library == p.library,
        q.battlefield == p.battlefield.remove(i),
        q.graveyard == p.graveyard.push(p.battlefield[i].card),
    ensures
        forall|card: nat| #[trigger] kept_by(q, card) == kept_by(p, card),
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    let on = cards_on(p.battlefield);
    assert(cards_on(q.battlefield) =~= on.remove(i));
    on.to_multiset_ensures();
    assert(on.remove(i).to_multiset() =~= on.to_multiset().remove(on[i]));
    assert(on.to_multiset().count(on[i]) > 0);
}

// Spec: DECK-3.1
// Why: a permanent that arrives is of one more card on the battlefield.
proof fn lemma_joined(p: Player, x: Permanent<nat>, q: Player)
    requires
        q.library == p.library,
        (q.graveyard == p.graveyard && q.battlefield == p.battlefield.push(x))
            || (q.graveyard == p.graveyard.push(x.card) && q.battlefield == p.battlefield),
    ensures
        forall|card: nat| #[trigger]
            kept_by(q, card) + copies_in(p.hand, card) == kept_by(p, card) + copies_in(q.hand, card)
                + if card == x.card {
                1nat
            } else {
                0
            },
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    if q.battlefield != p.battlefield {
        assert(cards_on(q.battlefield) =~= cards_on(p.battlefield).push(x.card));
    }
}

// Spec: DECK-3.1
// Why: a card that leaves the hand is one fewer there.
proof fn lemma_out_of_hand(hand: Seq<HandCard<nat>>, card: nat)
    requires
        copies_in(hand, card) > 0,
    ensures
        forall|c: nat| #[trigger]
            copies_in(without(hand, card), c) + (if c == card {
                1nat
            } else {
                0
            }) == copies_in(hand, c),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    lemma_without(hand, card);
    assert forall|c: nat| #[trigger]
        copies_in(without(hand, card), c) + (if c == card {
            1nat
        } else {
            0
        }) == copies_in(hand, c) by {
        assert(c != card ==> HandCard::Known(c) != HandCard::Known(card));
    }
}

// Spec: DECK-3.1
// Why: a spell put on the stack is one more of its card there.
proof fn lemma_spells_pushed(
    stack: Seq<StackItem<nat>>,
    item: StackItem<nat>,
    side: Side,
    card: nat,
)
    ensures
        spells(stack.push(item), side, card) == spells(stack, side, card) + if item.ability is None
            && item.controller == side && item.card == card {
            1nat
        } else {
            0
        },
{
    lemma_filter_added(stack, item, spell_by(side, card));
}

// Spec: DECK-3.1
// Why: combat damage marks creatures and changes life.
proof fn lemma_fought(s: State, t: State)
    requires
        t == damage_step(s) || t == give(combat_damage(s), s.active),
    ensures
        same_cards(s, t),
{
    lemma_changed(s.a, t.a);
    lemma_changed(s.b, t.b);
    lemma_same_players(s, t);
}

// Spec: DECK-3.1
// Why: a turn's end mends and untaps.
proof fn lemma_cleaned(s: State)
    ensures
        same_cards(s, cleanup(s)),
{
    let t = cleanup(s);
    if s.player(s.active).hand.len() <= HAND_LIMIT {
        assert(t == end_turn(s));
        lemma_changed(s.a, t.a);
        lemma_changed(s.b, t.b);
    }
    lemma_same_players(s, t);
}

// Spec: DECK-3.1
// Why: a step draws at most, and a draw moves a card from library to hand.
proof fn lemma_advanced(s: State)
    ensures
        advance(s) matches Step::Next(t) ==> same_cards(s, t),
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    if let Step::Next(t) = advance(s) {
        match s.phase {
            Phase::DeclareBlockers | Phase::EarlyDamage => {
                let u = enter_damage(s);
                lemma_same_players(s, u);
                lemma_fought(u, damage_step(u));
            },
            Phase::End => {
                let u = enter(s, Phase::Cleanup);
                lemma_same_players(s, u);
                lemma_cleaned(u);
            },
            Phase::EndCombat => {
                lemma_changed(s.a, Player { pool: s.a.pool, ..t.a });
                lemma_changed(s.b, Player { pool: s.b.pool, ..t.b });
                assert forall|card: nat| #[trigger] kept_by(t.a, card) == kept_by(s.a, card) by {
                    assert(kept_by(Player { pool: s.a.pool, ..t.a }, card) == kept_by(t.a, card));
                }
                assert forall|card: nat| #[trigger] kept_by(t.b, card) == kept_by(s.b, card) by {
                    assert(kept_by(Player { pool: s.b.pool, ..t.b }, card) == kept_by(t.b, card));
                }
                lemma_same_players(s, t);
            },
            Phase::Upkeep => {
                let u = give(enter(s, Phase::Draw), s.active);
                let p = u.player(u.active);
                if u.turn != 1 {
                    let d = draw(p);
                    assert(p.library =~= seq![p.library[0]] + p.library.drop_first());
                    lemma_multiset_commutative(seq![p.library[0]], p.library.drop_first());
                    assert(seq![p.library[0]] =~= Seq::<nat>::empty().push(p.library[0]));
                    assert forall|card: nat| #[trigger] kept_by(d, card) == kept_by(p, card) by {
                        assert(HandCard::Known(card) == HandCard::Known(p.library[0]) <==> card
                            == p.library[0]);
                    }
                }
                lemma_same_players(s, t);
            },
            _ => {
                lemma_same_players(s, t);
            },
        }
    }
}

// Spec: DECK-3.1
// Why: an effect marks a creature or moves it to the graveyard.
proof fn lemma_affected(s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>)
    requires
        still_there(s, target),
    ensures
        same_cards(s, affect(s, item, effect, target)),
{
    let t = affect(s, item, effect, target);
    if t == s {
        lemma_same_players(s, t);
        return;
    }
    match (effect, target) {
        (Effect::Damage(_) | Effect::Pump(..) | Effect::Grant(_), Target::Creature(c)) => {
            lemma_changed(s.a, t.a);
            lemma_changed(s.b, t.b);
            lemma_same_players(s, t);
        },
        (Effect::Destroy(..), Target::Creature(c)) => {
            lemma_find(s.a.battlefield, c);
            lemma_find(s.b.battlefield, c);
            if on_field(s.a.battlefield, c) {
                lemma_left(s.a, find(s.a.battlefield, c), t.a);
            } else {
                lemma_left(s.b, find(s.b.battlefield, c), t.b);
            }
            lemma_same_players(s, t);
        },
        _ => {
            lemma_same_players(s, t);
        },
    }
}

// Spec: DECK-3.1
// Why: a list of effects moves no card to anyone else.
proof fn lemma_run_cards(s: State, item: StackItem<nat>, effects: Seq<Effect>)
    ensures
        same_cards(s, run_effects(s, item, effects)),
        run_effects(s, item, effects).stack == s.stack,
    decreases effects.len(),
{
    if effects.len() == 0 {
        lemma_same_players(s, s);
    } else {
        lemma_run_cards(s, item, effects.drop_last());
        let x = run_effects(s, item, effects.drop_last());
        let t = act(x, item, effects.last());
        if !(effects.last() is AddMana) && item.target is Some && still_there(x, item.target->0) {
            lemma_affected(x, item, effects.last(), item.target->0);
        } else {
            lemma_same_players(x, t);
        }
        assert(t.stack == x.stack);
    }
}

// Spec: DECK-3.1
// Why: a spell leaves the stack for the battlefield or the graveyard.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_resolved_cards(s: State)
    requires
        s.stack.len() > 0,
    ensures
        same_cards(s, resolve(s)),
{
    let item = s.stack.last();
    let popped = give(State { stack: s.stack.drop_last(), ..s }, s.active);
    assert(s.stack =~= popped.stack.push(item));
    let effects = effects_of_item(s.cards, item);
    let runs = !creature_spell(s.cards, item) && (mana_only(effects) || has_legal_target(popped, item));
    let after = if runs {
        run_effects(popped, item, effects)
    } else {
        popped
    };
    lemma_run_cards(popped, item, effects);
    if !runs {
        lemma_same_players(popped, popped);
    }
    assert(same_cards(popped, after));
    assert(after.stack == popped.stack);
    let t = resolve(s);
    assert forall|side: Side, card: nat| #[trigger] owned(t, side, card) == owned(s, side, card) by {
        lemma_spells_pushed(popped.stack, item, side, card);
        lemma_owned_is(s, side, card);
        lemma_owned_is(t, side, card);
        lemma_owned_is(popped, side, card);
        lemma_owned_is(after, side, card);
        assert(owned(after, side, card) == owned(popped, side, card));
        assert(popped.player(side) == s.player(side));
        if creature_spell(s.cards, item) {
            let p = popped.player(item.controller);
            let q = t.player(item.controller);
            lemma_joined(p, arriving(popped.next, item.card), q);
            assert(kept_by(q, card) + copies_in(p.hand, card) == kept_by(p, card) + copies_in(
                q.hand,
                card,
            ) + if card == item.card {
                1nat
            } else {
                0
            });
        } else if item.ability is None {
            broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

            let p = after.player(item.controller);
            let q = t.player(item.controller);
            assert(q.graveyard == p.graveyard.push(item.card));
        }
    }
}

// Spec: DECK-3.1
// Why: each move takes a card from one zone to another, or moves none.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_moved(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
    ensures
        effect_of_move(s, m) matches Step::Next(t) ==> same_cards(s, t),
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    let side = s.actor();
    let me = s.player(side);
    if let Step::Next(t) = effect_of_move(s, m) {
        match m {
            Move::PlayLand(card) => {
                lemma_out_of_hand(me.hand, card);
                lemma_joined(me, arriving(s.next, card), t.player(side));
                assert forall|who: Side, c: nat| #[trigger] owned(t, who, c) == owned(s, who, c) by {
                    lemma_owned_is(s, who, c);
                    lemma_owned_is(t, who, c);
                    if who == side {
                        assert(copies_in(without(me.hand, card), c) + (if c == card {
                            1nat
                        } else {
                            0
                        }) == copies_in(me.hand, c));
                        assert(kept_by(t.player(side), c) + copies_in(me.hand, c) == kept_by(me, c)
                            + copies_in(t.player(side).hand, c) + if c == card {
                            1nat
                        } else {
                            0
                        });
                    } else {
                        assert(t.player(who) == s.player(who));
                    }
                }
            },
            Move::Cast(card, spend, target) => {
                lemma_out_of_hand(me.hand, card);
                let item = StackItem { controller: side, card, ability: None, source: 0, target };
                assert forall|who: Side, c: nat| #[trigger] owned(t, who, c) == owned(s, who, c) by {
                    lemma_owned_is(s, who, c);
                    lemma_owned_is(t, who, c);
                    lemma_spells_pushed(s.stack, item, who, c);
                    if who == side {
                        assert(copies_in(without(me.hand, card), c) + (if c == card {
                            1nat
                        } else {
                            0
                        }) == copies_in(me.hand, c));
                    } else {
                        assert(t.player(who) == s.player(who));
                    }
                }
            },
            Move::Activate(number, ability, spend, target) => {
                let i = find(me.battlefield, number);
                lemma_find(me.battlefield, number);
                let card = me.battlefield[i].card;
                let used = s.cards[card as int].abilities[ability as int];
                let q = t.player(side);
                if sacrifices_in(used.cost) > 0 {
                    lemma_left(me, i, q);
                } else {
                    lemma_changed(me, q);
                }
                let item = StackItem { controller: side, card, ability: Some(ability), source: number, target };
                assert forall|who: Side, c: nat| #[trigger] owned(t, who, c) == owned(s, who, c) by {
                    lemma_owned_is(s, who, c);
                    lemma_owned_is(t, who, c);
                    lemma_spells_pushed(s.stack, item, who, c);
                    if who != side {
                        assert(t.player(who) == s.player(who));
                    } else {
                        assert(kept_by(q, c) == kept_by(me, c));
                    }
                }
            },
            Move::Attack(number) => {
                lemma_find(me.battlefield, number);
                lemma_changed(me, t.player(side));
                lemma_same_players(s, t);
            },
            Move::Block(blocker, attacker) => {
                lemma_find(me.battlefield, blocker);
                let i = find(me.battlefield, blocker);
                let q = Permanent {
                    combat: Combat::Blocking { attacker, assigned: 0 },
                    ..me.battlefield[i]
                };
                let u = s.with(side, Player { battlefield: me.battlefield.update(i, q), ..me });
                lemma_changed(me, u.player(side));
                lemma_same_players(s, u);
                lemma_find(u.a.battlefield, attacker);
                lemma_find(u.b.battlefield, attacker);
                lemma_changed(u.a, t.a);
                lemma_changed(u.b, t.b);
                lemma_same_players(u, t);
            },
            Move::Assign(blocker) => {
                let u = on_creature(s, blocker, assign_one());
                lemma_find(s.a.battlefield, blocker);
                lemma_find(s.b.battlefield, blocker);
                lemma_changed(s.a, u.a);
                lemma_changed(s.b, u.b);
                lemma_same_players(s, u);
                lemma_fought(u, damage_step(u));
            },
            Move::Keep(number) => {
                let chosen = me.battlefield[find(me.battlefield, number)].card;
                lemma_parted_keeps(
                    me,
                    t.player(side),
                    stays_with(chosen, number),
                    goes_with(chosen, number),
                );
                lemma_same_players(s, t);
            },
            Move::Discard(card) => {
                lemma_out_of_hand(me.hand, card);
                let u = s.with(
                    side,
                    Player {
                        hand: without(me.hand, card),
                        graveyard: me.graveyard.push(card),
                        ..me
                    },
                );
                assert forall|c: nat| #[trigger] kept_by(u.player(side), c) == kept_by(me, c) by {
                    assert(copies_in(without(me.hand, card), c) + (if c == card {
                        1nat
                    } else {
                        0
                    }) == copies_in(me.hand, c));
                }
                lemma_same_players(s, u);
                lemma_cleaned(u);
            },
            Move::Pass => {
                if !s.passed {
                    lemma_same_players(s, t);
                } else if s.stack.len() > 0 {
                    lemma_resolved_cards(s);
                } else {
                    lemma_advanced(s);
                }
            },
            Move::Done => {
                if s.phase is EarlyDamage || s.phase is CombatDamage {
                    lemma_fought(s, t);
                } else {
                    lemma_same_players(s, t);
                }
            },
        }
    }
}

// Spec: DECK-3.1
// Why: what a move leaves is what it did, less what state-based actions moved.
pub proof fn lemma_keeps_cards(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
    ensures
        apply(s, m) matches Step::Next(t) ==> {
            &&& t.a.deck == s.a.deck && t.b.deck == s.b.deck
            &&& forall|side: Side, card: nat| #[trigger] owned(t, side, card) == owned(s, side, card)
        },
{
    lemma_moved(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        lemma_settled_cards(t);
    }
}

} // verus!
