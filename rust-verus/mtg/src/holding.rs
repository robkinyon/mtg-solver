//! HOLD-1: nothing the strategy does towards a spell or ability spends a land
//! that the cost held back needs.

#[cfg(verus_only)]
use crate::casting::*;
#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::greedy::{lemma_first, lemma_instant, lemma_least};
#[cfg(verus_only)]
use crate::deck::*;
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
use turn_game::{Side, Step};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

/// `held` is still payable after the move, if it casts or activates.
pub open spec fn keeps(s: State, held: ManaCost, m: Move) -> bool {
    m is Cast || m is Activate ==> (apply(s, m) matches Step::Next(t) ==> can_hold(
        t,
        s.actor(),
        held,
    ))
}

// Spec: HOLD-1.1
// Why: more lands pay for whatever fewer do.
proof fn lemma_lands_grow(colours: Seq<Five<bool>>, fewer: Seq<nat>, more: Seq<nat>, cost: ManaCost)
    requires
        fewer.len() == more.len(),
        forall|c: int| 0 <= c < fewer.len() ==> #[trigger] fewer[c] <= more[c],
        payable(colours, fewer, cost),
    ensures
        payable(colours, more, cost),
{
    let tap = choose|tap: Seq<nat>| within(tap, fewer) && #[trigger] lands_pay(colours, tap, cost);
    assert forall|d: int| 0 <= d < tap.len() implies #[trigger] tap[d] <= more[d] by {
        assert(tap[d] <= fewer[d]);
    }
    assert(within(tap, more));
}

// Spec: HOLD-1.1
// Why: a permanent that leaves takes no more untapped lands with it than one
// that is tapped.
proof fn lemma_gone(cards: Seq<Face>, field: Seq<Permanent<nat>>, i: int, card: int)
    requires
        0 <= i < field.len(),
    ensures
        field.update(i, Permanent { tapped: true, ..field[i] }).filter(untapped_card(card)).len()
            <= field.remove(i).filter(untapped_card(card)).len(),
{
    let holds = untapped_card(card);
    let tapped = Permanent { tapped: true, ..field[i] };
    let marked = field.update(i, tapped);
    let front = field.take(i);
    let back = field.skip(i + 1);
    assert(marked =~= front + seq![tapped] + back);
    assert(field.remove(i) =~= front + back);
    Seq::filter_distributes_over_add(front + seq![tapped], back, holds);
    Seq::filter_distributes_over_add(front, seq![tapped], holds);
    Seq::filter_distributes_over_add(front, back, holds);
    assert(seq![tapped].filter(holds).len() == 0) by {
        reveal_with_fuel(Seq::filter, 2);
    }
}

// Spec: HOLD-1.1
// Why: once the mana is there, casting or using it taps no land.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_spent_holds(
    s: State,
    held: ManaCost,
    cost: ManaCost,
    later: ManaCost,
    source: Option<int>,
    deed: Use,
)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, s.actor(), held),
        payable(
            colours_of(s.cards),
            lands_for(view(s), source),
            rest(cost, s.player(s.actor()).pool).add(later).add(held),
        ),
        match deed {
            Use::Cast(..) => source is None,
            Use::Activate(number, ability, _) => source matches Some(i) && {
                let field = s.player(s.actor()).battlefield;
                &&& 0 <= i < field.len() && field[i].number == number
                &&& field[i].card < s.cards.len()
                &&& ability < s.cards[field[i].card as int].abilities.len()
                &&& !(s.cards[field[i].card as int].abilities[ability as int].effect is AddMana)
                &&& gives(
                    s.cards,
                    field,
                    i,
                    s.cards[field[i].card as int].abilities[ability as int].cost,
                )
            },
        },
        rest(cost, s.player(s.actor()).pool).total() == 0,
    ensures
        keeps(s, held, toward(held, view(s), cost, later, source, deed)),
{
    lemma_view(s);
    let v = view(s);
    let side = s.actor();
    let me = s.player(side);
    let cards = s.cards;
    let colours = colours_of(cards);
    let field = me.battlefield;
    let lands = lands_for(v, source);
    let left = rest(cost, me.pool);
    let whole = left.add(later).add(held);
    assert forall|x: int| 0 <= x < 5 implies #[trigger] whole.pips.at(x) >= held.pips.at(x) by {}
    let m = toward(held, v, cost, later, source, deed);
    assert(standing(s));
    lemma_payable_less(colours, lands, whole, held);
    match deed {
        Use::Cast(card, target) => {
            let t = effect_of_move(s, m)->Next_0;
            assert(t.player(side).battlefield == field);
            assert(t.a.battlefield == s.a.battlefield && t.b.battlefield == s.b.battlefield);
            lemma_settled_alive(s, m, t);
            assert(lands == untapped_lands(cards, field));
        },
        Use::Activate(number, ability, target) => {
            let i = source->0;
            lemma_found(s, side, i);
            let used = cards[field[i].card as int].abilities[ability as int];
            let t = effect_of_move(s, m)->Next_0;
            let now = t.player(side).battlefield;
            assert(taps_in(used.cost) > 0 || sacrifices_in(used.cost) > 0);
            assert(t.player(side.spec_other()) == s.player(side.spec_other()));
            assert(now == if sacrifices_in(used.cost) > 0 {
                field.remove(i)
            } else {
                field.update(i, Permanent { tapped: true, ..field[i] })
            });
            assert(all_alive(cards, field));
            assert forall|x: int| 0 <= x < now.len() implies !dies(cards, #[trigger] now[x]) by {
                if sacrifices_in(used.cost) > 0 {
                    assert(now[x] == field[if x < i {
                        x
                    } else {
                        x + 1
                    }]);
                } else {
                    assert(!dies(cards, field[x]));
                }
            }
            lemma_settled_alive(s, m, t);
            assert forall|c: int| 0 <= c < lands.len() implies #[trigger] lands[c]
                <= untapped_lands(cards, now)[c] by {
                if sacrifices_in(used.cost) > 0 {
                    lemma_gone(cards, field, i, c);
                }
            }
            lemma_lands_grow(colours, lands, untapped_lands(cards, now), held);
        },
    }
}

// Spec: HOLD-1.1
// Why: a land tapped for mana is one the rest can do without.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_made_holds(
    s: State,
    held: ManaCost,
    cost: ManaCost,
    later: ManaCost,
    source: Option<int>,
    deed: Use,
)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, s.actor(), held),
        payable(
            colours_of(s.cards),
            lands_for(view(s), source),
            rest(cost, s.player(s.actor()).pool).add(later).add(held),
        ),
        match deed {
            Use::Cast(..) => source is None,
            Use::Activate(number, ability, _) => source matches Some(i) && {
                let field = s.player(s.actor()).battlefield;
                &&& 0 <= i < field.len() && field[i].number == number
                &&& field[i].card < s.cards.len()
                &&& ability < s.cards[field[i].card as int].abilities.len()
                &&& !(s.cards[field[i].card as int].abilities[ability as int].effect is AddMana)
                &&& gives(
                    s.cards,
                    field,
                    i,
                    s.cards[field[i].card as int].abilities[ability as int].cost,
                )
            },
        },
        rest(cost, s.player(s.actor()).pool).total() > 0,
    ensures
        keeps(s, held, toward(held, view(s), cost, later, source, deed)),
{
    lemma_view(s);
    let v = view(s);
    let side = s.actor();
    let me = s.player(side);
    let cards = s.cards;
    let colours = colours_of(cards);
    let field = me.battlefield;
    let lands = lands_for(v, source);
    let left = rest(cost, me.pool);
    let whole = left.add(later).add(held);
    assert forall|x: int| 0 <= x < 5 implies #[trigger] whole.pips.at(x) >= held.pips.at(x) by {}
    let m = toward(held, v, cost, later, source, deed);
    assert(standing(s));
    let k = wanted_colour(left, 0);
    reveal_with_fuel(wanted_colour, 6);
    assert(match k {
        Some(j) => 0 <= j < 5 && left.pips.at(j) > 0,
        None => left.generic > 0 && left.pips.at(0) == 0 && left.pips.at(1) == 0
            && left.pips.at(2) == 0 && left.pips.at(3) == 0 && left.pips.at(4) == 0,
    });
    let after = less(whole, k);
    let holds = |c: int| serves(colours, lands, k, after, c);
    lemma_first(cards.len(), holds);
    if first(cards.len(), holds) is Some {
        let (c, j, ability) = lemma_served(s, held, cost, later, source, deed);
        let used = cards[c].abilities[ability];
        assert(used.cost == seq![Part::Tap]);
        assert(used.cost.drop_last() =~= Seq::<Part>::empty());
        reveal_with_fuel(taps_in, 3);
        reveal_with_fuel(sacrifices_in, 3);
        let t = effect_of_move(s, m)->Next_0;
        let tapped = Permanent { tapped: true, ..field[j] };
        let now = t.player(side).battlefield;
        assert(now =~= field.update(j, tapped));
        assert(t.player(side.spec_other()) == s.player(side.spec_other()));
        assert forall|x: int| 0 <= x < now.len() implies !dies(cards, #[trigger] now[x]) by {
            assert(!dies(cards, field[x]));
        }
        lemma_settled_alive(s, m, t);
        let fewer = one_fewer(lands, c);
        let have = untapped_lands(cards, now);
        assert forall|d: int| 0 <= d < fewer.len() implies #[trigger] fewer[d] <= have[d] by {
            lemma_filter_update(field, j, tapped, untapped_card(d));
            if let Some(x) = source {
                if 0 <= x < field.len() {
                    lemma_filter_update(
                        field,
                        x,
                        Permanent { tapped: true, ..field[x] },
                        untapped_card(d),
                    );
                }
            }
        }
        assert(after.generic >= held.generic);
        assert forall|x: int| 0 <= x < 5 implies #[trigger] after.pips.at(x) >= held.pips.at(x)
        by {}
        lemma_payable_less(colours, fewer, after, held);
        lemma_lands_grow(colours, fewer, have, held);
    }
}

// Spec: HOLD-1.1
// Why: the move towards a cost that can be paid with `held` left over leaves
// `held` payable.
proof fn lemma_toward_holds(
    s: State,
    held: ManaCost,
    cost: ManaCost,
    later: ManaCost,
    source: Option<int>,
    deed: Use,
)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, s.actor(), held),
        payable(
            colours_of(s.cards),
            lands_for(view(s), source),
            rest(cost, s.player(s.actor()).pool).add(later).add(held),
        ),
        match deed {
            Use::Cast(..) => source is None,
            Use::Activate(number, ability, _) => source matches Some(i) && {
                let field = s.player(s.actor()).battlefield;
                &&& 0 <= i < field.len() && field[i].number == number
                &&& field[i].card < s.cards.len()
                &&& ability < s.cards[field[i].card as int].abilities.len()
                &&& !(s.cards[field[i].card as int].abilities[ability as int].effect is AddMana)
                &&& gives(
                    s.cards,
                    field,
                    i,
                    s.cards[field[i].card as int].abilities[ability as int].cost,
                )
            },
        },
    ensures
        keeps(s, held, toward(held, view(s), cost, later, source, deed)),
{
    if rest(cost, s.player(s.actor()).pool).total() == 0 {
        lemma_spent_holds(s, held, cost, later, source, deed);
    } else {
        lemma_made_holds(s, held, cost, later, source, deed);
    }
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
        can_hold(s, s.actor(), held),
        instant(held, view(s), suits) is Some,
    ensures
        keeps(s, held, casting(held, view(s), instant(held, view(s), suits)->0, target)),
{
    lemma_view(s);
    let v = view(s);
    let c = instant(held, v, suits)->0;
    lemma_instant(held, v, suits);
    let cost = s.cards[c].cost;
    let left = rest(cost, s.player(s.actor()).pool);
    assert(left.add(ManaCost::zero()).add(held) == left.add(held));
    lemma_toward_holds(s, held, cost, ManaCost::zero(), None, Use::Cast(c as nat, target));
}

// Spec: HOLD-1.1
// Why: an ability is used only if it can be paid with `held` left over, its
// source aside.
proof fn lemma_using_holds(
    s: State,
    held: ManaCost,
    i: int,
    suits: spec_fn(Ability) -> bool,
    target: Target<nat>,
)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, s.actor(), held),
        0 <= i < s.player(s.actor()).battlefield.len(),
        s.player(s.actor()).battlefield[i].card < s.cards.len(),
        usable(held, view(s), i, suits) is Some,
        forall|a: Ability| #[trigger] suits(a) ==> !(a.effect is AddMana),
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
            suits(abilities[a]) && gives(s.cards, field, i, abilities[a].cost) && can_pay(
                held,
                v,
                mana_in(abilities[a].cost),
                Some(i),
            ),
    );
    lemma_found(s, s.actor(), i);
    let cost = mana_in(abilities[a].cost);
    let left = rest(cost, s.player(s.actor()).pool);
    assert(left.add(ManaCost::zero()).add(held) == left.add(held));
    lemma_toward_holds(
        s,
        held,
        cost,
        ManaCost::zero(),
        Some(i),
        Use::Activate(field[i].number, a as nat, Some(target)),
    );
}

// Spec: HOLD-1.1
// Why: finishing casts an instant or uses an ability that damages.
proof fn lemma_finish_holds(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, s.actor(), held),
    ensures
        finish(held, view(s)) matches Some(m) ==> keeps(s, held, m),
{
    lemma_view(s);
    let v = view(s);
    let life = theirs(v).life;
    let kills = |e: Effect| e matches Effect::Damage(n) && n >= life;
    let face = Target::<nat>::Player(v.me.spec_other());
    if instant(held, v, kills) is Some {
        lemma_casting_holds(s, held, kills, Some(face));
    } else {
        let suits = |a: Ability| kills(a.effect);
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
        can_hold(s, s.actor(), held),
    ensures
        remove(held, view(s)) matches Some(m) ==> keeps(s, held, m),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    let wished = |e: Effect| victim(v, e) is Some;
    if instant(held, v, wished) is Some {
        let c = instant(held, v, wished)->0;
        lemma_casting_holds(
            s,
            held,
            wished,
            Some(creature_at(theirs(v).battlefield, victim(v, cards[c].effect->0)->0)),
        );
    } else {
        let suits = |a: Ability|
            a.cost.contains(Part::Sacrifice) && a.effect is Damage && victim(v, a.effect) is Some;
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
            lemma_using_holds(
                s,
                held,
                i,
                suits,
                creature_at(theirs(v).battlefield, victim(v, effect)->0),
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
        can_hold(s, s.actor(), held),
    ensures
        creatures(held, view(s)) matches Some(m) ==> keeps(s, held, m),
{
    lemma_view(s);
    let v = view(s);
    if creatures(held, v) is Some {
        let cards = s.cards;
        let me = s.player(s.active);
        let p = plan(held, v);
        lemma_plan_reads(held, s);
        lemma_walk_extends(
            cards,
            untapped_lands(cards, me.battlefield),
            me.pool,
            held,
            candidates(cards, me.hand),
            Seq::empty(),
        );
        assert(lands_for(v, None) == untapped_lands(cards, me.battlefield));
        lemma_toward_holds(
            s,
            held,
            cards[p[0] as int].cost,
            together(cards, p.drop_first()),
            None,
            Use::Cast(p[0], None),
        );
    }
}

// Spec: HOLD-1.1
// Why: each thing done with priority leaves the cost held back payable.
pub proof fn lemma_holds(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        can_hold(s, s.actor(), held),
    ensures
        keeps(s, held, choice(held, view(s))),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    lemma_finish_holds(s, held);
    lemma_remove_holds(s, held);
    lemma_creatures_holds(s, held);
    if pump(held, v) is Some {
        let pumps = |e: Effect| e is Pump;
        let field = mine(v).battlefield;
        let fighting = pick(
            field,
            |p: Permanent<nat>|
                is_creature(cards, p) && if v.game.active == v.me {
                    p.combat is Attacking
                } else {
                    p.combat is Blocking
                },
            by_card(),
        );
        lemma_casting_holds(s, held, pumps, Some(creature_at(field, fighting->0)));
    }
    if burn(held, v) is Some {
        let damages = |e: Effect| e is Damage;
        let c = instant(held, v, damages)->0;
        let target = match victim(v, cards[c].effect->0) {
            Some(i) => creature_at(theirs(v).battlefield, i),
            None => Target::Player(v.me.spec_other()),
        };
        lemma_casting_holds(s, held, damages, Some(target));
    }
}

} // verus!
