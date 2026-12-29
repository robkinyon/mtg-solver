//! HOLD-1: nothing the strategy does towards a spell or ability spends a land
//! that the cost held back needs.

#[cfg(verus_only)]
use crate::casting::*;
#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::greedy::{lemma_first, lemma_gives_tap, lemma_instant, lemma_least};
#[cfg(verus_only)]
use crate::invariants::*;
#[cfg(verus_only)]
use crate::legality::*;
#[cfg(verus_only)]
use crate::mana::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::statements::can_hold;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use turn_game::Step;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

/// The acting player's remaining sources, even if priority has changed.
pub open spec fn keeps(s: State, held: ManaCost, m: Move) -> bool {
    m is Cast || m is Activate ==> (apply(s, m) matches Step::Next(t) ==> payable(
        sources(Sight { me: s.actor(), game: t }, None),
        rest(held, t.player(s.actor()).pool),
    ))
}

// Spec: HOLD-1.1, MANA-1.3
// Why: casting, tapping and sacrificing affect only the permanent used,
// if any. Its mana abilities are unavailable after a tap or sacrifice.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_paid_sources(s: State, m: Move, source: Option<int>)
    requires
        playable(s),
        legal(s, m),
        s.priority is Some,
        m is Cast || m is Activate,
        match m {
            Move::Cast(_, _, _) => source is None,
            Move::Activate(number, _, _, _) => source == Some(find(s.player(s.actor()).battlefield, number)),
            _ => false,
        },
    ensures
        ({
            let side = s.actor();
            let from = sources(view(s), source);
            let t = apply(s, m)->Next_0;
            let after = sources(Sight { me: side, game: t }, None);
            &&& apply(s, m) is Next
            &&& if m is Activate && sacrifices_in(s.cards[s.player(side).battlefield[source->0].card as int].abilities[m->Activate_1 as int].cost) > 0 {
                after == from.remove(source->0)
            } else {
                &&& after == from
                &&& t.player(side).battlefield.map_values(|p: Permanent<nat>| p.card) ==
                    s.player(side).battlefield.map_values(|p: Permanent<nat>| p.card)
            }
        }),
{
    lemma_view(s);
    let side = s.actor();
    let me = s.player(side);
    let field = me.battlefield;
    let t = effect_of_move(s, m)->Next_0;
    let after = t.player(side).battlefield;
    let from = sources(view(s), source);
    let ready = sources(Sight { me: side, game: t }, None);
    assert(t.cards == s.cards);
    assert(t.player(side.spec_other()).battlefield == s.player(side.spec_other()).battlefield);
    if let Move::Activate(number, ability, _, _) = m {
        let i = find(field, number);
        let parts = s.cards[field[i].card as int].abilities[ability as int].cost;
        assert(0 <= i < field.len());
        assert(taps_in(parts) > 0 || sacrifices_in(parts) > 0);
        if sacrifices_in(parts) > 0 {
            assert(after == field.remove(i));
            assert forall|j: int| 0 <= j < after.len() implies !dies(s.cards, #[trigger] after[j]) by {
                assert(after[j] == field[if j < i { j } else { j + 1 }]);
            }
            assert(ready =~= from.remove(i)) by {
                assert forall|j: int| 0 <= j < after.len() implies #[trigger] ready[j] == from[if j < i { j } else { j + 1 }] by {
                    let k = if j < i { j } else { j + 1 };
                    assert(after[j] == field[k]);
                    lemma_gives_tap(s.cards, after, j);
                    lemma_gives_tap(s.cards, field, k);
                }
            }
        } else {
            let tapped = Permanent { tapped: true, ..field[i] };
            assert(after == field.update(i, tapped));
            assert(after.map_values(|p: Permanent<nat>| p.card) =~=
                field.map_values(|p: Permanent<nat>| p.card));
            assert forall|j: int| 0 <= j < after.len() implies !dies(s.cards, #[trigger] after[j]) by {
                assert(after[j].card == field[j].card);
                assert(after[j].damage == field[j].damage);
                assert(after[j].bonus_toughness == field[j].bonus_toughness);
            }
            assert(ready =~= from) by {
                assert forall|j: int| 0 <= j < after.len() implies #[trigger] ready[j] == from[j] by {
                    if j == i {
                        lemma_gives_tap(s.cards, after, j);
                        assert(ready[j].len() == 0);
                    } else {
                        assert(after[j] == field[j]);
                        lemma_gives_tap(s.cards, after, j);
                        lemma_gives_tap(s.cards, field, j);
                    }
                }
            }
        }
    } else {
        assert(after == field);
        assert(ready =~= from);
    }
    lemma_settled_alive(s, m, t);
}

// Spec: HOLD-1.1
// Why: a move towards a funded use either taps for a fitting ability or
// spends exactly what was set aside for that use.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_toward_holds(
    s: State,
    held: ManaCost,
    cost: ManaCost,
    later: ManaCost,
    used: Seq<nat>,
    source: Option<int>,
    deed: Use,
)
    requires
        playable(s),
        s.priority is Some,
        counts(held, view(s), cost.add(later), source),
        source matches Some(i) ==> 0 <= i < s.player(s.actor()).battlefield.len(),
        match deed {
            Use::Cast(_, _) => source is None,
            Use::Activate(number, _, _) => source == Some(find(s.player(s.actor()).battlefield, number)),
        },
        legal(s, toward(held, view(s), cost, later, used, source, deed)),
    ensures
        keeps(s, held, toward(held, view(s), cost, later, used, source, deed)),
{
    hide(set_aside);
    hide(rest);
    lemma_view(s);
    let v = view(s);
    let side = s.actor();
    let field = mine(v).battlefield;
    let pool = mine(v).pool;
    let from = sources(v, source);
    let other = later.add(held);
    let aside = set_aside(from, pool, cost, other);
    let short = rest(cost, aside);
    let m = toward(held, v, cost, later, used, source, deed);
    let t = apply(s, m)->Next_0;
    let after = sources(Sight { me: side, game: t }, None);
    if m is Cast || m is Activate {
        lemma_land_first(s, held, from, cost.add(later), used);
        assert(cost.add(later).add(held) == cost.add(other));
        if short.total() == 0 {
            lemma_reserve(from, pool, cost, other);
            let left = five(|i: int| (pool.at(i) - aside.at(i)) as nat);
            lemma_part(from, short, rest(other, left));
            lemma_rest_less(held, other, left);
            lemma_cheaper(from, rest(held, left), rest(other, left));
            lemma_paid_sources(s, m, source);
            if let Move::Activate(number, a, _, _) = m {
                let i = source->0;
                let ability = s.cards[field[i].card as int].abilities[a as int];
                if sacrifices_in(ability.cost) > 0 {
                    assert(from[i].len() == 0);
                    lemma_skip(from, rest(held, left), i);
                }
                if let Effect::AddMana(mana) = ability.effect {
                    lemma_more(after, held, left, mana);
                }
            }
        } else {
            let k = wanted_colour(short, 0);
            let keys = mana_keys(v, from, cost, other, k);
            lemma_least(keys);
            let i = least(keys)->0;
            let abilities = s.cards[field[i].card as int].abilities;
            let a = mana_ability(v, from, cost, other, k, i)->0;
            lemma_first(abilities.len(), |j: int| from[i].len() > 0 && taps_mana(abilities[j])
                && fits_payment(from, pool, cost, other, k, i, abilities[j].effect->AddMana_0));
            let mana = abilities[a].effect->AddMana_0;
            let filled = plus_mana(pool, mana);
            let remaining = from.update(i, Seq::empty());
            let reserved = set_aside(remaining, filled, cost, other);
            let surplus = five(|j: int| (filled.at(j) - reserved.at(j)) as nat);
            lemma_part(remaining, rest(cost, reserved), rest(other, surplus));
            lemma_rest_less(held, other, surplus);
            lemma_cheaper(remaining, rest(held, surplus), rest(other, surplus));
            lemma_aside(remaining, filled, cost, other);
            lemma_more(remaining, held, surplus, reserved);
            assert(plus_mana(surplus, reserved) =~= filled);
            lemma_found(s, side, i);
            assert(abilities[a].cost == seq![Part::Tap]);
            assert(abilities[a].cost.drop_last() =~= Seq::empty());
            reveal_with_fuel(sacrifices_in, 2);
            lemma_paid_sources(s, m, Some(i));
            assert(after == sources(v, Some(i)));
            if source is Some {
                let j = source->0;
                assert(remaining == after.update(j, Seq::empty()));
                lemma_restore(after, rest(held, filled), j);
            } else {
                assert(after == remaining);
            }
        }
    }
}

// Spec: PLAY-1, HOLD-1.1
// Why: an instant with a legal target is cast only after reserving the held mana.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn lemma_paid_instant(s: State, held: ManaCost, c: int, target: Option<Target<nat>>)
    requires
        playable(s),
        s.priority is Some,
        0 <= c < s.cards.len(),
        s.cards[c].kind is Instant,
        s.cards[c].effect is Some,
        copies_in(s.player(s.actor()).hand, c as nat) > 0,
        target_fits(s, s.cards[c].effect->0, target),
        counts(held, view(s), cast_price(s, c, target), None),
    ensures
        legal(s, casting(held, view(s), c, target)),
        keeps(s, held, casting(held, view(s), c, target)),
{
    lemma_view(s);
    lemma_casting(s, held, c, ManaCost::zero(), target);
    let price = cast_price(s, c, target);
    lemma_toward_holds(s, held, price, ManaCost::zero(), seq![c as nat], None,
        Use::Cast(c as nat, target));
}

// Spec: PLAY-1, HOLD-1.1
// Why: a mana spell is paid for keeping what `later` will cost.
pub proof fn lemma_paid_ritual(s: State, held: ManaCost, c: int, later: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        0 <= c < s.cards.len(),
        s.cards[c].kind is Instant,
        s.cards[c].effect matches Some(Effect::AddMana(_)),
        copies_in(s.player(s.actor()).hand, c as nat) > 0,
        counts(held, view(s), s.cards[c].cost.add(later), None),
    ensures
        ({
            let m = toward(held, view(s), s.cards[c].cost, later, seq![c as nat], None,
                Use::Cast(c as nat, None));
            legal(s, m) && keeps(s, held, m)
        }),
{
    lemma_view(s);
    lemma_casting(s, held, c, later, None);
    lemma_toward_holds(s, held, s.cards[c].cost, later, seq![c as nat], None,
        Use::Cast(c as nat, None));
}

// Spec: HOLD-1.1
// Why: an instant is wished for only if it can be paid with `held` left over.
proof fn lemma_casting_holds(
    s: State,
    held: ManaCost,
    suits: spec_fn(Effect) -> bool,
    target: Option<Target<nat>>,
)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, held),
        instant(held, view(s), suits) is Some,
        target_fits(s, s.cards[instant(held, view(s), suits)->0].effect->0, target),
    ensures
        keeps(s, held, casting(held, view(s), instant(held, view(s), suits)->0, target)),
{
    lemma_view(s);
    let v = view(s);
    let c = instant(held, v, suits)->0;
    lemma_instant(held, v, suits);
    lemma_paid_instant(s, held, c, target);
}

// Spec: HOLD-1.1
// Why: nothing is owed when nothing is held, whatever is left to pay with.
proof fn lemma_nothing_held(from: Seq<Seq<Five<nat>>>, cost: ManaCost)
    requires
        cost.total() == 0,
    ensures
        payable(from, cost),
    decreases from.len(),
{
    if from.len() > 0 {
        lemma_nothing_held(from.drop_first(), cost);
    }
}

// Spec: HOLD-1.1
// Why: an ability is used only if it can be paid with `held` left over, its
// source aside.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_using_holds(
    s: State,
    held: ManaCost,
    i: int,
    suits: spec_fn(int, Ability) -> bool,
    target: Target<nat>,
)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, held),
        0 <= i < s.player(s.actor()).battlefield.len(),
        s.player(s.actor()).battlefield[i].card < s.cards.len(),
        usable(held, view(s), i, suits) is Some,
        ({
            let e = s.cards[s.player(s.actor()).battlefield[i].card as int].abilities[usable(held, view(s), i, suits)->0].effect;
            !(e is AddMana) && targetable(s, s.actor(), e, target)
        }),
    ensures
        keeps(s, held, using(held, view(s), i, usable(held, view(s), i, suits)->0, target)),
{
    lemma_view(s);
    let v = view(s);
    let field = s.player(s.actor()).battlefield;
    let abilities = s.cards[field[i].card as int].abilities;
    let a = usable(held, v, i, suits)->0;
    lemma_first(
        abilities.len(),
        |a: int|
            suits(i, abilities[a]) && gives(s.cards, field, i, abilities[a].cost) && counts(
                held,
                v,
                mana_in(abilities[a].cost),
                own_source(held, abilities[a].cost, i),
            ),
    );
    lemma_found(s, s.actor(), i);
    let cost = mana_in(abilities[a].cost);
    lemma_using(s, held, i, a, suits, target);
    if held.total() == 0 {
        let m = using(held, v, i, a, target);
        let t = apply(s, m)->Next_0;
        lemma_nothing_held(
            sources(Sight { me: s.actor(), game: t }, None),
            rest(held, t.player(s.actor()).pool),
        );
    } else {
        lemma_toward_holds(
            s,
            held,
            cost,
            ManaCost::zero(),
            Seq::empty(),
            own_source(held, abilities[a].cost, i),
            Use::Activate(field[i].number, a as nat, Some(target)),
        );
    }
}

// Spec: HOLD-1.1
// Why: finishing casts an instant or uses an ability that damages.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_finish_holds(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, held),
    ensures
        finish(held, view(s)) matches Some(m) ==> keeps(s, held, m),
{
    lemma_view(s);
    let v = view(s);
    let life = theirs(v).life;
    let kills = |e: Effect| e matches Effect::Damage(n) && n >= life;
    let face = Target::<nat>::Player(v.me.spec_other());
    lemma_instant(held, v, Wish::Kills);
    if instant(held, v, Wish::Kills) is Some {
        lemma_paid_instant(s, held, instant(held, v, Wish::Kills)->0, Some(face));
    } else {
        let suits = |_: int, a: Ability| kills(a.effect);
        let field = mine(v).battlefield;
        lemma_least(
            Seq::new(
                field.len(),
                |i: int|
                    if field[i].card < v.game.cards.len() && usable(held, v, i, suits) is Some {
                        Some(by_card()(field[i]))
                    } else {
                        None
                    },
            ),
        );
        if let Some(i) = source(held, v, suits) {
            lemma_usable(held, v, i, suits);
            lemma_using_holds(s, held, i, suits, face);
        }
    }
}

// Spec: HOLD-1.1
// Why: removing casts an instant or sacrifices for damage.
proof fn lemma_remove_holds(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, held),
    ensures
        remove(held, view(s)) matches Some(m) ==> keeps(s, held, m),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    lemma_instant(held, v, Wish::Removes);
    if instant(held, v, Wish::Removes) is Some {
        let c = instant(held, v, Wish::Removes)->0;
        lemma_victim(s, cards[c].effect->0, false);
        lemma_paid_instant(
            s,
            held,
            c,
            Some(creature_at(theirs(v).battlefield, victim(v, cards[c].effect->0, false)->0)),
        );
    } else {
        let suits = throws(v);
        let field = mine(v).battlefield;
        let keys = Seq::new(
            field.len(),
            |i: int|
                if is_creature(cards, field[i]) && usable(held, v, i, suits) is Some {
                    Some(by_card()(field[i]))
                } else {
                    None
                },
        );
        lemma_least(keys);
        if let Some(i) = least(keys) {
            let a = usable(held, v, i, suits)->0;
            let effect = cards[field[i].card as int].abilities[a].effect;
            lemma_usable(held, v, i, suits);
            lemma_victim(s, effect, deadly(v, i));
            lemma_using_holds(
                s,
                held,
                i,
                suits,
                creature_at(theirs(v).battlefield, victim(v, effect, deadly(v, i))->0),
            );
        }
    }
}

// Spec: HOLD-1.1
// Why: a creature of the plan is paid for with the rest of the plan and `held`
// left over.
proof fn lemma_creatures_holds(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, held),
    ensures
        creatures(held, view(s)) matches Some(m) ==> keeps(s, held, m),
{
    lemma_view(s);
    let v = view(s);
    if creatures(held, v) is Some {
        let cards = s.cards;
        let p = plan(held, v);
        lemma_plan_funded(held, v);
        lemma_legal_choice_for_creatures(s, held);
        lemma_toward_holds(
            s,
            held,
            cards[p[0] as int].cost,
            together(cards, p.drop_first()),
            p,
            None,
            Use::Cast(p[0], None),
        );
    }
}

// Spec: HOLD-1.1
// Why: each thing done with priority leaves the cost held back payable.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_holds(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, held),
    ensures
        keeps(s, held, choice(held, view(s))),
{
    lemma_view(s);
    lemma_finish_holds(s, held);
    lemma_remove_holds(s, held);
    lemma_creatures_holds(s, held);
    lemma_instant_choices(s, held);
}

} // verus!
