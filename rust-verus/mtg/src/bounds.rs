//! How large the numbers of a game can grow, so that the program's arithmetic
//! is exact.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::counting::*;
#[cfg(verus_only)]
use crate::invariants::*;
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

/// The sizes a card file keeps its effects to.
pub open spec fn small(e: Effect) -> bool {
    match e {
        Effect::AddMana(m) => mana_total(m) <= 20,
        Effect::Damage(n) => n <= 20,
        Effect::Pump(p, t) => p <= 20 && t <= 20,
        Effect::Grant(_) | Effect::Destroy(..) => true,
    }
}

/// The sizes a card file keeps a list of effects to.
pub open spec fn small_list(effects: Seq<Effect>) -> bool {
    &&& effects.len() <= MOST_PARTS
    &&& forall|j: int| 0 <= j < effects.len() ==> small(#[trigger] effects[j])
}

/// The sizes a card file keeps its cards to.
pub open spec fn tame(cards: Seq<Face>) -> bool {
    forall|c: int|
        #![trigger cards[c]]
        0 <= c < cards.len() ==> {
            &&& cards[c].power <= 20 && cards[c].toughness <= 20
            &&& cards[c].cost.total() <= MOST_COST
            &&& forall|a: int|
                0 <= a < cards[c].abilities.len() ==> {
                    &&& small_list((#[trigger] cards[c].abilities[a]).effects)
                    &&& mana_in(cards[c].abilities[a].cost).total() <= 1_000_000_000
                }
            &&& small_list(cards[c].effects)
        }
}

/// The most one spell or ability adds: each of its effects at most 20.
#[cfg(verus_only)]
pub const MOST_ADDED: usize = 20 * MOST_PARTS;

/// No creature's power passes this, so no point of damage divided does.
#[cfg(verus_only)]
pub const MOST_POWER: usize = 7_200_020;

pub open spec fn tapped_one() -> spec_fn(Permanent<nat>) -> nat {
    |p: Permanent<nat>|
        if p.tapped {
            1
        } else {
            0
        }
}

pub open spec fn spell_one() -> spec_fn(StackItem<nat>) -> nat {
    |x: StackItem<nat>|
        if x.ability is None {
            1
        } else {
            0
        }
}

pub open spec fn spell_of(side: Side) -> spec_fn(StackItem<nat>) -> nat {
    |x: StackItem<nat>|
        if x.ability is None && x.controller == side {
            1
        } else {
            0
        }
}

/// What a player has put to use this turn and before: it never falls within a
/// turn, and rises with every ability used and card cast.
pub open spec fn used(p: Player) -> nat {
    3 * p.graveyard.len() + p.battlefield.len() + total(p.battlefield.map_values(tapped_one()))
}

pub open spec fn budget(s: State) -> nat {
    used(s.a) + used(s.b) + total(s.stack.map_values(spell_one()))
}

/// The cards of one player, wherever they are.
pub open spec fn zones(s: State, side: Side) -> nat {
    let p = s.player(side);
    p.hand.len() + p.library.len() + p.battlefield.len() + p.graveyard.len() + total(
        s.stack.map_values(spell_of(side)),
    )
}

/// At most one battlefield of creatures can deal damage to one permanent in a step.
#[cfg(verus_only)]
pub const STEP_DAMAGE: usize = MOST_CARDS * MOST_POWER;

/// In addition to combat, each spell or activation can mark at most
/// `MOST_ADDED` damage.
#[cfg(verus_only)]
pub const MOST_DAMAGE: usize = 2 * STEP_DAMAGE + MOST_ADDED * 6 * MOST_CARDS;

/// Reserve one field of damage per step, only after damage is dealt.
pub open spec fn combat_limit(s: State) -> nat {
    if (s.phase is CombatDamage && s.priority is Some) || s.phase is EndCombat
        || s.phase is SecondMain || s.phase is End || s.phase is Cleanup {
        2 * STEP_DAMAGE as nat
    } else if s.phase is CombatDamage || (s.phase is EarlyDamage && s.priority is Some) {
        STEP_DAMAGE as nat
    } else {
        0
    }
}

/// Leave room for simultaneous life gain before subtracting damage.
#[cfg(verus_only)]
pub const MOST_LIFE: usize = usize::MAX / 2;

/// Each completed turn allows combat and ability damage. This turn, reserve
/// `MOST_ADDED` life for each activation or spell still waiting to resolve.
pub open spec fn life_limit(s: State) -> nat {
    (STARTING_LIFE + s.turn * MOST_DAMAGE + combat_limit(s)
        + MOST_ADDED * budget(s) - MOST_ADDED * s.stack.len()) as nat
}

pub open spec fn permanent_bounded(cards: Seq<Face>, cap: nat, p: Permanent<nat>, b: nat, waiting: nat) -> bool {
    &&& p.damage + MOST_ADDED * waiting <= cap + MOST_ADDED * b
    &&& p.bonus_power + MOST_ADDED * waiting <= MOST_ADDED * b
    &&& p.bonus_toughness + MOST_ADDED * waiting <= MOST_ADDED * b
    &&& assigned(p) <= MOST_POWER
    &&& !is_creature(cards, p) ==> p.damage == 0 && p.combat is Idle
}

/// An object on the stack is one of its card's effects.
pub open spec fn item_ok(cards: Seq<Face>, x: StackItem<nat>) -> bool {
    &&& x.card < cards.len()
    &&& match x.ability {
        Some(a) => a < cards[x.card as int].abilities.len()
            && !mana_only(cards[x.card as int].abilities[a as int].effects),
        None => cards[x.card as int].kind is Creature || cards[x.card as int].kind is Instant,
    }
}

/// Limits on state and the effects still waiting to resolve.
pub open spec fn bounded(s: State) -> bool {
    &&& zones(s, Side::A) <= MOST_CARDS && zones(s, Side::B) <= MOST_CARDS
    &&& s.next <= s.a.battlefield.len() + s.a.graveyard.len() + s.b.battlefield.len()
        + s.b.graveyard.len()
    &&& s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + if s.phase is Upkeep
        && s.turn > 1 {
        1int
    } else {
        0
    }
    &&& s.a.life <= life_limit(s) && s.b.life <= life_limit(s)
    &&& s.a.land_allowance == 1 && s.b.land_allowance == 1
    &&& s.a.lands_played <= 1 && s.b.lands_played <= 1
    &&& s.stack.len() <= budget(s)
    &&& forall|i: int| 0 <= i < s.stack.len() ==> item_ok(s.cards, #[trigger] s.stack[i])
    &&& mana_total(s.a.pool) + MOST_ADDED * s.stack.len() <= MOST_ADDED * budget(s)
    &&& mana_total(s.b.pool) + MOST_ADDED * s.stack.len() <= MOST_ADDED * budget(s)
    &&& forall|i: int|
        0 <= i < s.a.battlefield.len() ==> permanent_bounded(
            s.cards, combat_limit(s),
            #[trigger] s.a.battlefield[i],
            budget(s),
            s.stack.len(),
        )
    &&& forall|i: int|
        0 <= i < s.b.battlefield.len() ==> permanent_bounded(
            s.cards, combat_limit(s),
            #[trigger] s.b.battlefield[i],
            budget(s),
            s.stack.len(),
        )
}

// Spec: SAFE-1, no number overflows.
// Why: a count of marked things is no more than the things.
proof fn lemma_ones<A>(v: Seq<A>, f: spec_fn(A) -> nat)
    requires
        forall|x: A| #[trigger] f(x) <= 1,
    ensures
        total(v.map_values(f)) <= v.len(),
    decreases v.len(),
{
    if v.len() > 0 {
        lemma_ones(v.drop_last(), f);
        assert(v.map_values(f).drop_last() =~= v.drop_last().map_values(f));
    }
}

// Spec: SAFE-1, no number overflows.
// Why: every spell on the stack is one player's.
proof fn lemma_spells(stack: Seq<StackItem<nat>>)
    ensures
        total(stack.map_values(spell_one())) == total(stack.map_values(spell_of(Side::A))) + total(
            stack.map_values(spell_of(Side::B)),
        ),
{
    lemma_total_add(
        stack.map_values(spell_of(Side::A)),
        stack.map_values(spell_of(Side::B)),
        stack.map_values(spell_one()),
    );
}

// Spec: SAFE-1, no number overflows.
// Why: there are only so many cards, so only so much can have been used.
pub proof fn lemma_budget(s: State)
    requires
        bounded(s),
    ensures
        budget(s) <= 6 * MOST_CARDS,
        life_limit(s) <= MOST_LIFE,
{
    lemma_ones(s.a.battlefield, tapped_one());
    lemma_ones(s.b.battlefield, tapped_one());
    lemma_spells(s.stack);
    assert(budget(s) <= 6 * MOST_CARDS);
    assert(s.turn <= 2 * MOST_CARDS + 2);
    assert(combat_limit(s) <= 2 * STEP_DAMAGE);
    assert(MOST_ADDED == 120) by (compute);
    assert(s.turn * MOST_DAMAGE <= (2 * MOST_CARDS + 2) * MOST_DAMAGE) by (nonlinear_arith)
        requires
            s.turn <= 2 * MOST_CARDS + 2,
    ;
}

// Spec: SAFE-1, no number overflows.
// Why: removing creatures never increases marked damage or reduces the budget.
proof fn lemma_settle_bounded(t: State)
    requires
        bounded(t),
        t.priority is Some,
    ensures
        settle(t) matches Step::Next(u) ==> bounded(u),
{
    if settle(t) is Next {
        let u = settle(t)->Next_0;
        let lives = |x: Permanent<nat>| !dies(t.cards, x);
        let died = |x: Permanent<nat>| dies(t.cards, x);
        lemma_parted_used(t.a, bury(t.cards, t.a), lives, died);
        lemma_parted_used(t.b, bury(t.cards, t.b), lives, died);
        lemma_culled_bounded(t, u);
    }
}

/// What has only moved some of a player's permanents to their graveyard.
pub open spec fn culled(p: Player, q: Player) -> bool {
    &&& q.hand == p.hand && q.library == p.library && q.life == p.life && q.pool == p.pool
    &&& q.land_allowance == p.land_allowance && q.lands_played == p.lands_played
    &&& q.battlefield.len() + q.graveyard.len() == p.battlefield.len() + p.graveyard.len()
    &&& used(q) >= used(p)
    &&& forall|i: int|
        0 <= i < q.battlefield.len() ==> p.battlefield.contains(#[trigger] q.battlefield[i])
}

// Spec: SAFE-1, no number overflows.
// Why: removing permanents never increases marked damage or reduces the budget.
proof fn lemma_culled_bounded(t: State, u: State)
    requires
        bounded(t),
        u.cards == t.cards && u.turn == t.turn && u.phase == t.phase && u.stack == t.stack
            && u.next == t.next,
        u.priority is Some && t.priority is Some,
        culled(t.a, u.a) && culled(t.b, u.b),
    ensures
        bounded(u),
{
    assert(budget(u) >= budget(t));
    assert forall|i: int| 0 <= i < u.a.battlefield.len() implies permanent_bounded(
        u.cards, combat_limit(u),
        #[trigger] u.a.battlefield[i],
        budget(u),
        u.stack.len(),
    ) by {
        let x = u.a.battlefield[i];
        assert(t.a.battlefield.contains(x));
        let j = choose|j: int| 0 <= j < t.a.battlefield.len() && t.a.battlefield[j] == x;
        assert(permanent_bounded(t.cards, combat_limit(t), t.a.battlefield[j], budget(t), t.stack.len()));
    }
    assert forall|i: int| 0 <= i < u.b.battlefield.len() implies permanent_bounded(
        u.cards, combat_limit(u),
        #[trigger] u.b.battlefield[i],
        budget(u),
        u.stack.len(),
    ) by {
        let x = u.b.battlefield[i];
        assert(t.b.battlefield.contains(x));
        let j = choose|j: int| 0 <= j < t.b.battlefield.len() && t.b.battlefield[j] == x;
        assert(permanent_bounded(t.cards, combat_limit(t), t.b.battlefield[j], budget(t), t.stack.len()));
    }
}

// Spec: SAFE-1, no number overflows.
// Why: a card dying counts for more in the graveyard than it did in play.
proof fn lemma_parted_used(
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
        culled(p, q),
    decreases p.battlefield.len(),
{
    lemma_parted(p.battlefield, stays, goes);
    lemma_tapped_after(p.battlefield, stays, goes);
}

// Spec: SAFE-1, no number overflows.
// Why: a permanent counts for more in the graveyard than tapped in play.
proof fn lemma_tapped_after(
    field: Seq<Permanent<nat>>,
    stays: spec_fn(Permanent<nat>) -> bool,
    goes: spec_fn(Permanent<nat>) -> bool,
)
    requires
        forall|x: Permanent<nat>| #[trigger] goes(x) == !stays(x),
    ensures
        3 * field.filter(goes).len() + field.filter(stays).len() + total(
            field.filter(stays).map_values(tapped_one()),
        ) >= field.len() + total(field.map_values(tapped_one())),
    decreases field.len(),
{
    reveal(Seq::filter);
    if field.len() > 0 {
        lemma_tapped_after(field.drop_last(), stays, goes);
        let x = field.last();
        assert(field =~= field.drop_last().push(x));
        lemma_sum_push(field.drop_last(), x, tapped_one());
        if stays(x) {
            assert(!goes(x));
            assert(field.filter(stays) =~= field.drop_last().filter(stays).push(x));
            assert(field.filter(goes) =~= field.drop_last().filter(goes));
            lemma_sum_push(field.drop_last().filter(stays), x, tapped_one());
        } else {
            assert(goes(x));
            assert(field.filter(stays) =~= field.drop_last().filter(stays));
            assert(field.filter(goes) =~= field.drop_last().filter(goes).push(x));
        }
    } else {
        assert(field.filter(stays) =~= field);
    }
}

// Spec: SAFE-1, no number overflows.
// Why: this move keeps the numbers within bounds.
proof fn lemma_bounded_keep(s: State, number: nat)
    requires
        bounded(s),
        playable(s),
        legal(s, Move::Keep(number)),
        effect_of_move(s, Move::Keep(number)) is Next,
    ensures
        bounded(effect_of_move(s, Move::Keep(number))->Next_0),
{
    let t = effect_of_move(s, Move::Keep(number))->Next_0;
    let side = s.actor();
    let me = s.player(side);
    let card = me.battlefield[find(me.battlefield, number)].card;
    lemma_parted_used(me, t.player(side), stays_with(card, number), goes_with(card, number));
    let other = s.player(side.spec_other());
    assert(t.player(side.spec_other()) == other);
    assert(culled(other, other)) by {
        assert forall|i: int| 0 <= i < other.battlefield.len() implies other.battlefield.contains(
            #[trigger] other.battlefield[i],
        ) by {}
    }
    lemma_culled_bounded(s, t);
}

/// The permanents of `b` are those of `a` in place, no number of them larger.
pub open spec fn no_larger(a: Seq<Permanent<nat>>, b: Seq<Permanent<nat>>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int|
        0 <= i < a.len() ==> {
            let p = a[i];
            let q = #[trigger] b[i];
            &&& q.card == p.card
            &&& q.bonus_power <= p.bonus_power && q.bonus_toughness <= p.bonus_toughness
            &&& assigned(q) <= assigned(p)
            &&& q.damage <= p.damage
            &&& p.combat is Idle ==> q.combat is Idle
        }
}

// Spec: SAFE-1, no number overflows.
// Why: what is bounded stays so while nothing grows and the budget does not
// fall.
proof fn lemma_carried(
    cards: Seq<Face>,
    cap: nat,
    a: Seq<Permanent<nat>>,
    b: Seq<Permanent<nat>>,
    had: nat,
    waited: nat,
    has: nat,
    waits: nat,
)
    requires
        forall|i: int|
            0 <= i < a.len() ==> permanent_bounded(cards, cap, #[trigger] a[i], had, waited),
        no_larger(a, b),
        has >= had,
        has - waits >= had - waited,
    ensures
        forall|i: int| 0 <= i < b.len() ==> permanent_bounded(cards, cap, #[trigger] b[i], has, waits),
{
    assert forall|i: int| 0 <= i < b.len() implies permanent_bounded(
        cards, cap,
        #[trigger] b[i],
        has,
        waits,
    ) by {
        assert(permanent_bounded(cards, cap, a[i], had, waited));
    }
}

// Spec: SAFE-1, no number overflows.
// Why: a permanent leaving takes its bounds with it.
proof fn lemma_without_one(
    cards: Seq<Face>,
    cap: nat,
    a: Seq<Permanent<nat>>,
    i: int,
    had: nat,
    has: nat,
    waited: nat,
    waits: nat,
)
    requires
        0 <= i < a.len(),
        forall|k: int|
            0 <= k < a.len() ==> permanent_bounded(cards, cap, #[trigger] a[k], had, waited),
        has >= had,
        has - waits >= had - waited,
    ensures
        forall|k: int|
            0 <= k < a.remove(i).len() ==> permanent_bounded(
                cards, cap,
                #[trigger] a.remove(i)[k],
                has,
                waits,
            ),
{
    let b = a.remove(i);
    assert forall|k: int| 0 <= k < b.len() implies permanent_bounded(cards, cap, #[trigger] b[k], has, waits) by {
        let j = if k < i {
            k
        } else {
            k + 1
        };
        assert(b[k] == a[j]);
        assert(permanent_bounded(cards, cap, a[j], had, waited));
    }
}

/// A permanent with room for `extra` more damage and bonus.
pub open spec fn roomy(cap: nat, p: Permanent<nat>, b: nat, waiting: nat, extra: nat) -> bool {
    &&& p.damage + MOST_ADDED * waiting + extra <= cap + MOST_ADDED * b
    &&& p.bonus_power + MOST_ADDED * waiting + extra <= MOST_ADDED * b
    &&& p.bonus_toughness + MOST_ADDED * waiting + extra <= MOST_ADDED * b
}

/// Within the bounds, with room for `left` effects more: what an object that is
/// part way through resolving may still add.
pub open spec fn spare(s: State, left: nat) -> bool {
    &&& bounded(s)
    &&& s.a.life + 20 * left <= life_limit(s) && s.b.life + 20 * left <= life_limit(s)
    &&& mana_total(s.a.pool) + MOST_ADDED * s.stack.len() + 20 * left <= MOST_ADDED * budget(s)
    &&& mana_total(s.b.pool) + MOST_ADDED * s.stack.len() + 20 * left <= MOST_ADDED * budget(s)
    &&& forall|i: int|
        0 <= i < s.a.battlefield.len() ==> roomy(
            combat_limit(s), #[trigger] s.a.battlefield[i], budget(s), s.stack.len(), 20 * left)
    &&& forall|i: int|
        0 <= i < s.b.battlefield.len() ==> roomy(
            combat_limit(s), #[trigger] s.b.battlefield[i], budget(s), s.stack.len(), 20 * left)
}

/// Every permanent the target names is a creature.
pub open spec fn names_creature(s: State, target: Target<nat>) -> bool {
    target matches Target::Creature(c) ==> {
        &&& forall|i: int|
            0 <= i < s.a.battlefield.len() && (#[trigger] s.a.battlefield[i]).number == c
                ==> is_creature(s.cards, s.a.battlefield[i])
        &&& forall|i: int|
            0 <= i < s.b.battlefield.len() && (#[trigger] s.b.battlefield[i]).number == c
                ==> is_creature(s.cards, s.b.battlefield[i])
    }
}

// Spec: SAFE-1, no number overflows.
// Why: a target legal for an effect names only creatures.
proof fn lemma_names_creature(s: State, effect: Effect, target: Target<nat>)
    requires
        legal_target(s, effect, target),
        apart(s),
    ensures
        names_creature(s, target),
{
    if let Target::Creature(c) = target {
        lemma_find(s.a.battlefield, c);
        lemma_find(s.b.battlefield, c);
        let side = if on_field(s.a.battlefield, c) && can_target(
            s.cards,
            effect,
            s.a.battlefield[find(s.a.battlefield, c)],
        ) {
            Side::A
        } else {
            Side::B
        };
        let field = s.player(side).battlefield;
        lemma_on_one_side(s, c, side);
        lemma_find(s.player(side.spec_other()).battlefield, c);
        // A number names one permanent of a side.
        assert forall|i: int| 0 <= i < field.len() && (#[trigger] field[i]).number == c implies i
            == find(field, c) by {
            assert(numbers(field)[i] == c);
            assert(numbers(field)[find(field, c)] == c);
        }
    }
}

// Spec: SAFE-1, no number overflows.
// Why: an effect adds no more than a card file allows one to.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_affect_bounded(s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>, left: nat)
    requires
        spare(s, left + 1),
        still_there(s, target),
        names_creature(s, target),
        apart(s),
        small(effect),
    ensures
        spare(affect(s, item, effect, target), left),
        forall|t: Target<nat>|
            #[trigger] names_creature(s, t) ==> names_creature(affect(s, item, effect, target), t),
{
    let t = affect(s, item, effect, target);
    if t == s {
        return;
    }
    let n = s.stack.len();
    let b = budget(s);
    match target {
        Target::Player(_) => {},
        Target::Creature(c) => {
            lemma_find(s.a.battlefield, c);
            lemma_find(s.b.battlefield, c);
            let in_a = on_field(s.a.battlefield, c);
            let field = if in_a {
                s.a.battlefield
            } else {
                s.b.battlefield
            };
            let i = find(field, c);
            if in_a {
                lemma_on_one_side(s, c, Side::A);
            } else {
                lemma_on_one_side(s, c, Side::B);
            }
            match effect {
                Effect::Destroy(..) => {
                    let p = if in_a {
                        s.a
                    } else {
                        s.b
                    };
                    lemma_sum_remove(field, i, tapped_one());
                    assert(used(destroyed(p, c)) >= used(p));
                    assert(budget(t) >= b);
                    assert forall|k: int| 0 <= k < t.a.battlefield.len() implies exists|j: int|
                        0 <= j < s.a.battlefield.len() && #[trigger] s.a.battlefield[j]
                            == #[trigger] t.a.battlefield[k] by {
                        let j = if t.a.battlefield == s.a.battlefield || k < i {
                            k
                        } else {
                            k + 1
                        };
                        assert(s.a.battlefield[j] == t.a.battlefield[k]);
                    }
                    assert forall|k: int| 0 <= k < t.b.battlefield.len() implies exists|j: int|
                        0 <= j < s.b.battlefield.len() && #[trigger] s.b.battlefield[j]
                            == #[trigger] t.b.battlefield[k] by {
                        let j = if t.b.battlefield == s.b.battlefield || k < i {
                            k
                        } else {
                            k + 1
                        };
                        assert(s.b.battlefield[j] == t.b.battlefield[k]);
                    }
                },
                _ => {
                    let after = if in_a {
                        t.a.battlefield
                    } else {
                        t.b.battlefield
                    };
                    lemma_sum_same(field, after, tapped_one());
                    assert(budget(t) == b);
                    assert(is_creature(s.cards, field[i]));
                },
            }
        },
    }
    assert forall|k: int| 0 <= k < t.a.battlefield.len() implies {
        &&& permanent_bounded(t.cards, combat_limit(t), #[trigger] t.a.battlefield[k], budget(t), n)
        &&& roomy(combat_limit(t), t.a.battlefield[k], budget(t), n, 20 * left)
    } by {
        if effect is Destroy {
            let j = choose|j: int|
                0 <= j < s.a.battlefield.len() && #[trigger] s.a.battlefield[j] == t.a.battlefield[k];
            assert(roomy(combat_limit(s), s.a.battlefield[j], b, n, 20 * (left + 1)));
            assert(permanent_bounded(s.cards, combat_limit(s), s.a.battlefield[j], b, n));
        } else {
            assert(roomy(combat_limit(s), s.a.battlefield[k], b, n, 20 * (left + 1)));
            assert(permanent_bounded(s.cards, combat_limit(s), s.a.battlefield[k], b, n));
        }
    }
    assert forall|k: int| 0 <= k < t.b.battlefield.len() implies {
        &&& permanent_bounded(t.cards, combat_limit(t), #[trigger] t.b.battlefield[k], budget(t), n)
        &&& roomy(combat_limit(t), t.b.battlefield[k], budget(t), n, 20 * left)
    } by {
        if effect is Destroy {
            let j = choose|j: int|
                0 <= j < s.b.battlefield.len() && #[trigger] s.b.battlefield[j] == t.b.battlefield[k];
            assert(roomy(combat_limit(s), s.b.battlefield[j], b, n, 20 * (left + 1)));
            assert(permanent_bounded(s.cards, combat_limit(s), s.b.battlefield[j], b, n));
        } else {
            assert(roomy(combat_limit(s), s.b.battlefield[k], b, n, 20 * (left + 1)));
            assert(permanent_bounded(s.cards, combat_limit(s), s.b.battlefield[k], b, n));
        }
    }
}

// Spec: SAFE-1, no number overflows.
// Why: one effect of a list uses up one share of the room.
proof fn lemma_act_bounded(s: State, item: StackItem<nat>, effect: Effect, left: nat)
    requires
        spare(s, left + 1),
        apart(s),
        small(effect),
        targeted(effect) && item.target is Some ==> names_creature(s, item.target->0),
    ensures
        spare(act(s, item, effect), left),
        forall|t: Target<nat>|
            #[trigger] names_creature(s, t) ==> names_creature(act(s, item, effect), t),
{
    if let Effect::AddMana(mana) = effect {
        let t = add_mana(s, item.controller, mana);
        assert(mana_total(t.a.pool) <= mana_total(s.a.pool) + mana_total(mana));
        assert(mana_total(t.b.pool) <= mana_total(s.b.pool) + mana_total(mana));
        assert(t.a.battlefield == s.a.battlefield && t.b.battlefield == s.b.battlefield);
        assert(budget(t) == budget(s));
    } else if item.target is Some && still_there(s, item.target->0) {
        lemma_affect_bounded(s, item, effect, item.target->0, left);
    }
}

// Spec: SAFE-1, no number overflows.
// Why: resolving turns a waiting effect into what it adds.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_resolve_bounded(s: State)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        s.priority is Some,
        s.stack.len() > 0,
    ensures
        bounded(resolve(s)),
{
    let item = s.stack.last();
    let u = give(State { stack: s.stack.drop_last(), ..s }, s.active);
    let rest = s.stack.drop_last();
    assert(s.stack =~= rest.push(item));
    lemma_sum_push(rest, item, spell_one());
    lemma_sum_push(rest, item, spell_of(Side::A));
    lemma_sum_push(rest, item, spell_of(Side::B));
    assert(budget(u) + spell_one()(item) == budget(s));
    assert(s.stack[s.stack.len() - 1].card < s.cards.len());
    let t = resolve(s);
    if creature_spell(s.cards, item) {
        let p = u.player(item.controller);
        let x = arriving(u.next, item.card);
        lemma_sum_push(p.battlefield, x, tapped_one());
        assert(budget(t) >= budget(s));
        let had = budget(t);
        let n = s.stack.len();
        lemma_carried(s.cards, combat_limit(s), s.a.battlefield, s.a.battlefield, budget(s), n, had, (n - 1) as nat);
        lemma_carried(s.cards, combat_limit(s), s.b.battlefield, s.b.battlefield, budget(s), n, had, (n - 1) as nat);
        let q = t.player(item.controller);
        assert forall|k: int| 0 <= k < q.battlefield.len() implies permanent_bounded(
            t.cards, combat_limit(t),
            #[trigger] q.battlefield[k],
            had,
            t.stack.len(),
        ) by {
            if k < p.battlefield.len() {
                assert(q.battlefield[k] == p.battlefield[k]);
            } else {
                assert(q.battlefield[k] == x);
                assert(n <= had);
            }
        }
    } else {
        lemma_ready_to_run(s);
        let effects = effects_of_item(s.cards, item);
        if mana_only(effects) || has_legal_target(u, item) {
            lemma_run_bounded(u, item, effects, MOST_PARTS as nat);
        }
    }
}

// Spec: SAFE-1, no number overflows.
// Why: what is spent raises the budget by what leaving the stack lowered it,
// which makes room for a whole list.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ready_to_run(s: State)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        s.stack.len() > 0,
        !creature_spell(s.cards, s.stack.last()),
    ensures
        ({
            let item = s.stack.last();
            let u = give(State { stack: s.stack.drop_last(), ..s }, s.active);
            let effects = effects_of_item(s.cards, item);
            &&& item.card < s.cards.len()
            &&& item.ability matches Some(a) ==> a < s.cards[item.card as int].abilities.len()
            &&& formed(u)
            &&& small_list(effects)
            &&& spare(spent(u, item), MOST_PARTS as nat)
            &&& (mana_only(effects) || has_legal_target(u, item)) ==> forall|j: int|
                0 <= j < effects.len() && targeted(#[trigger] effects[j]) && item.target is Some
                    ==> names_creature(u, item.target->0)
        }),
{
    let item = s.stack.last();
    let u = give(State { stack: s.stack.drop_last(), ..s }, s.active);
    let rest = s.stack.drop_last();
    assert(s.stack =~= rest.push(item));
    lemma_sum_push(rest, item, spell_one());
    lemma_sum_push(rest, item, spell_of(Side::A));
    lemma_sum_push(rest, item, spell_of(Side::B));
    assert(budget(u) + spell_one()(item) == budget(s));
    let effects = effects_of_item(s.cards, item);
    assert(item_ok(s.cards, s.stack[s.stack.len() - 1]));
    assert(s.cards[item.card as int].power <= 20);
    assert(small_list(effects));
    assert forall|i: int| 0 <= i < u.stack.len() implies item_ok(u.cards, #[trigger] u.stack[i]) by {
        assert(u.stack[i] == s.stack[i]);
    }
    // Count the spell in its graveyard first.
    let v = spent(u, item);
    assert(budget(v) >= budget(s));
    let has = budget(v);
    let n = s.stack.len();
    lemma_carried(s.cards, combat_limit(s), s.a.battlefield, s.a.battlefield, budget(s), n, has, n);
    lemma_carried(s.cards, combat_limit(s), s.b.battlefield, s.b.battlefield, budget(s), n, has, n);
    assert(bounded(v));
    assert forall|i: int| 0 <= i < v.a.battlefield.len() implies roomy(
        combat_limit(v), #[trigger] v.a.battlefield[i], budget(v), v.stack.len(), 20 * MOST_PARTS as nat) by {
        assert(permanent_bounded(s.cards, combat_limit(s), s.a.battlefield[i], budget(s), n));
    }
    assert forall|i: int| 0 <= i < v.b.battlefield.len() implies roomy(
        combat_limit(v), #[trigger] v.b.battlefield[i], budget(v), v.stack.len(), 20 * MOST_PARTS as nat) by {
        assert(permanent_bounded(s.cards, combat_limit(s), s.b.battlefield[i], budget(s), n));
    }
    assert(spare(v, MOST_PARTS as nat));
    lemma_rearranged(s, u);
    lemma_parts(s);
    assert(apart(u));
    if has_legal_target(u, item) && exists|j: int|
        0 <= j < effects.len() && targeted(#[trigger] effects[j]) {
        let j = choose|j: int| 0 <= j < effects.len() && targeted(#[trigger] effects[j]);
        assert(targetable(u, item.controller, effects[j], item.target->0));
        lemma_names_creature(u, effects[j], item.target->0);
    }
}

/// The same player, but for the order of the graveyard.
pub open spec fn but_order(p: Player, q: Player) -> bool {
    q == (Player { graveyard: q.graveyard, ..p }) && q.graveyard.len() == p.graveyard.len()
}

// Spec: SPELL-4, a spell that resolves goes to the graveyard.
// Why: the bounds ask how many cards are there, not their order.
proof fn lemma_reordered(x: State, y: State, left: nat)
    requires
        spare(x, left),
        but_order(x.a, y.a),
        but_order(x.b, y.b),
        y == (State { a: y.a, b: y.b, ..x }),
    ensures
        spare(y, left),
{
}

// Spec: SPELL-4, a spell that resolves goes to the graveyard.
// Why: it gets there before or after its effects, and either way does the same.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_spent_order(u: State, item: StackItem<nat>, effect: Effect, left: nat)
    requires
        spare(act(spent(u, item), item, effect), left),
    ensures
        spare(spent(act(u, item, effect), item), left),
{
    // What the bounds ask is the other lemma's business.
    hide(spare);
    let x = act(spent(u, item), item, effect);
    let y = spent(act(u, item, effect), item);
    assert(but_order(x.a, y.a));
    assert(but_order(x.b, y.b));
    assert(y == (State { a: y.a, b: y.b, ..x }));
    lemma_reordered(x, y, left);
}

// Spec: SAFE-1, no number overflows.
// Why: a list adds its effects' shares one after another. The spell is counted
// in its graveyard from the start.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_run_bounded(u: State, item: StackItem<nat>, effects: Seq<Effect>, room: nat)
    requires
        formed(u),
        spare(spent(u, item), room),
        effects.len() <= room,
        forall|j: int| 0 <= j < effects.len() ==> small(#[trigger] effects[j]),
        forall|j: int|
            0 <= j < effects.len() && targeted(#[trigger] effects[j]) && item.target is Some
                ==> names_creature(u, item.target->0),
    ensures
        spare(spent(run_effects(u, item, effects), item), (room - effects.len()) as nat),
        forall|t: Target<nat>|
            #[trigger] names_creature(u, t) ==> names_creature(run_effects(u, item, effects), t),
    decreases effects.len(),
{
    // The room is handed from lemma to lemma without being opened.
    hide(spare);
    if effects.len() > 0 {
        let before = effects.drop_last();
        let e = effects.last();
        assert forall|j: int| 0 <= j < before.len() implies #[trigger] before[j] == effects[j] by {}
        lemma_run_bounded(u, item, before, room);
        let x = run_effects(u, item, before);
        let y = spent(x, item);
        let left = (room - effects.len()) as nat;
        lemma_run_formed(u, item, before);
        lemma_parts(x);
        assert(apart(y));
        assert(small(effects[effects.len() - 1]));
        if targeted(e) && item.target is Some {
            assert(targeted(effects[effects.len() - 1]));
            assert(names_creature(x, item.target->0));
            assert(names_creature(y, item.target->0));
        }
        lemma_act_bounded(y, item, e, left);
        lemma_spent_order(x, item, e, left);
        assert forall|t: Target<nat>| #[trigger] names_creature(u, t) implies names_creature(
            run_effects(u, item, effects),
            t,
        ) by {
            assert(names_creature(x, t));
            assert(names_creature(y, t));
            assert(names_creature(act(y, item, e), t));
            assert(act(x, item, e).a.battlefield == act(y, item, e).a.battlefield);
            assert(act(x, item, e).b.battlefield == act(y, item, e).b.battlefield);
        }
    }
}

// Spec: SAFE-1, no number overflows.
// Why: with the stack as it was and nothing used up undone, what only changes
// the permanents' flags keeps the bounds.
proof fn lemma_kept(s: State, t: State)
    requires
        bounded(s),
        t.turn == s.turn,
        combat_limit(t) >= combat_limit(s),
        t.cards == s.cards && t.stack == s.stack && t.next == s.next,
        t.turn + t.a.library.len() + t.b.library.len() <= 1 + 2 * MOST_CARDS + if t.phase is Upkeep
            && t.turn > 1 {
            1int
        } else {
            0
        },
        t.a.life <= s.a.life && t.b.life <= s.b.life,
        t.a.land_allowance == s.a.land_allowance && t.b.land_allowance == s.b.land_allowance,
        t.a.lands_played == s.a.lands_played && t.b.lands_played == s.b.lands_played,
        t.a.hand.len() + t.a.library.len() == s.a.hand.len() + s.a.library.len(),
        t.b.hand.len() + t.b.library.len() == s.b.hand.len() + s.b.library.len(),
        t.a.graveyard == s.a.graveyard && t.b.graveyard == s.b.graveyard,
        mana_total(t.a.pool) <= mana_total(s.a.pool) && mana_total(t.b.pool) <= mana_total(
            s.b.pool,
        ),
        no_larger(s.a.battlefield, t.a.battlefield),
        no_larger(s.b.battlefield, t.b.battlefield),
        total(t.a.battlefield.map_values(tapped_one())) >= total(
            s.a.battlefield.map_values(tapped_one()),
        ),
        total(t.b.battlefield.map_values(tapped_one())) >= total(
            s.b.battlefield.map_values(tapped_one()),
        ),
    ensures
        bounded(t),
        budget(t) >= budget(s),
{
    let n = s.stack.len();
    lemma_carried(s.cards, combat_limit(s), s.a.battlefield, t.a.battlefield, budget(s), n, budget(t), n);
    lemma_carried(s.cards, combat_limit(s), s.b.battlefield, t.b.battlefield, budget(s), n, budget(t), n);
}

// Spec: SAFE-1, no number overflows.
// Why: a new turn starts with nothing added, divided or unspent.
proof fn lemma_end_turn_bounded(s: State)
    requires
        bounded(s),
        s.stack.len() == 0,
        s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS,
    ensures
        bounded(end_turn(s)),
{
    lemma_budget(s);
    let t = end_turn(s);
    assert(combat_limit(s) + MOST_ADDED * budget(s) <= MOST_DAMAGE);
    assert(t.stack.len() == 0 && t.turn == s.turn + 1);
    assert(t.turn * MOST_DAMAGE == s.turn * MOST_DAMAGE + MOST_DAMAGE) by (nonlinear_arith)
        requires
            t.turn == s.turn + 1,
    ;
    assert(life_limit(s) <= life_limit(t));
    assert forall|i: int| 0 <= i < t.a.battlefield.len() implies permanent_bounded(
        t.cards, combat_limit(t),
        #[trigger] t.a.battlefield[i],
        budget(t),
        0,
    ) && t.a.battlefield[i].damage == 0 by {
        assert(permanent_bounded(s.cards, combat_limit(s), s.a.battlefield[i], budget(s), 0));
    }
    assert forall|i: int| 0 <= i < t.b.battlefield.len() implies permanent_bounded(
        t.cards, combat_limit(t),
        #[trigger] t.b.battlefield[i],
        budget(t),
        0,
    ) && t.b.battlefield[i].damage == 0 by {
        assert(permanent_bounded(s.cards, combat_limit(s), s.b.battlefield[i], budget(s), 0));
    }
}

// Spec: SAFE-1, no number overflows.
// Why: each blocker contributes at most one creature's power.
proof fn lemma_damage_sum(v: Seq<nat>)
    requires
        forall|i: int| 0 <= i < v.len() ==> #[trigger] v[i] <= MOST_POWER,
    ensures
        total(v) <= v.len() * MOST_POWER,
    decreases v.len(),
{
    if v.len() > 0 {
        assert forall|i: int| 0 <= i < v.len() - 1 implies
            #[trigger] v.drop_last()[i] <= MOST_POWER by {
            assert(v.drop_last()[i] == v[i]);
        }
        lemma_damage_sum(v.drop_last());
        assert(v[v.len() - 1] <= MOST_POWER);
    }
}

// Spec: SAFE-1, no number overflows.
// Why: the attacker receives at most the whole defending field's power;
// each blocker receives at most one attacker's power or its assigned share.
#[verifier::spinoff_prover]
proof fn lemma_damage_room(s: State)
    requires
        bounded(s),
        tame(s.cards),
        cards_known(s.cards.len(), s.a),
        cards_known(s.cards.len(), s.b),
    ensures
        forall|side: Side| #[trigger] gain(s, side) <= STEP_DAMAGE,
        forall|side: Side, i: int| 0 <= i < s.player(side).battlefield.len() ==>
            (#[trigger] combat_damage(s).player(side).battlefield[i]).damage <=
                s.player(side).battlefield[i].damage + STEP_DAMAGE,
{
    lemma_budget(s);
    let attackers = s.player(s.active).battlefield;
    let field = s.player(s.active.spec_other()).battlefield;
    let each = |p: Permanent<nat>| combat_power(s.cards, p, s.phase);
    assert forall|side: Side, i: int| 0 <= i < s.player(side).battlefield.len()
        implies power(s.cards, #[trigger] s.player(side).battlefield[i]) <= MOST_POWER by {
        let p = s.player(side).battlefield[i];
        assert(permanent_bounded(s.cards, combat_limit(s), p, budget(s), s.stack.len()));
        assert(cards_known(s.cards.len(), s.player(side)));
        assert(s.cards[p.card as int].power <= 20);
    }
    assert forall|side: Side| #[trigger] gain(s, side) <= STEP_DAMAGE by {
        let own = s.player(side).battlefield;
        let linked = |p: Permanent<nat>| linked_power(s, side, p);
        assert forall|j: int| 0 <= j < own.len() implies
            #[trigger] own.map_values(linked)[j] <= MOST_POWER by {
            assert(power(s.cards, own[j]) <= MOST_POWER);
        }
        lemma_damage_sum(own.map_values(linked));
        assert(own.len() <= zones(s, side));
    }
    assert forall|j: int| 0 <= j < field.len() implies
        #[trigger] field.map_values(each)[j] <= MOST_POWER by {
        assert(power(s.cards, field[j]) <= MOST_POWER);
    }
    lemma_damage_sum(field.map_values(each));
    assert(field.len() <= zones(s, s.active.spec_other()));
    assert forall|side: Side, i: int| 0 <= i < s.player(side).battlefield.len() implies
        (#[trigger] combat_damage(s).player(side).battlefield[i]).damage <=
            s.player(side).battlefield[i].damage + STEP_DAMAGE by {
        if side == s.active {
            let p = attackers[i];
            lemma_sum_filtered(field, |q: Permanent<nat>| blocks(q, p.number), each);
            assert(blocking_power(s.phase, s.cards, field, p) <= STEP_DAMAGE);
        } else {
            let q = field[i];
            assert(permanent_bounded(s.cards, combat_limit(s), q, budget(s), s.stack.len()));
            if let Combat::Blocking { attacker, .. } = q.combat {
                lemma_find(attackers, attacker);
                let j = find(attackers, attacker);
                if j < attackers.len() {
                    assert(power(s.cards, attackers[j]) <= MOST_POWER);
                }
            }
            assert(dealt_to(s.phase, s.cards, attackers, field, q) <= MOST_POWER);
        }
    }
}

// Spec: SAFE-1, no number overflows.
// Why: combat damage changes damage and life alone.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_damage_step_bounded(s: State, finish: bool)
    requires
        bounded(s),
        s.phase is CombatDamage || s.phase is EarlyDamage,
        s.priority is None,
        tame(s.cards),
        cards_known(s.cards.len(), s.a),
        cards_known(s.cards.len(), s.b),
        s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS,
    ensures
        bounded(if finish { give(combat_damage(s), s.active) } else { damage_step(s) }),
{
    let t = if finish { give(combat_damage(s), s.active) } else { damage_step(s) };
    let n = s.stack.len();
    let b = budget(s);
    if !finish && left_to_give(s) > 0 {
        lemma_kept(s, t);
    } else {
        lemma_damage_room(s);
        assert(combat_limit(t) == combat_limit(s) + STEP_DAMAGE);
        lemma_sum_same(s.a.battlefield, t.a.battlefield, tapped_one());
        lemma_sum_same(s.b.battlefield, t.b.battlefield, tapped_one());
        assert(budget(t) == b);
        assert forall|i: int| 0 <= i < t.a.battlefield.len() implies permanent_bounded(
            t.cards, combat_limit(t),
            #[trigger] t.a.battlefield[i],
            b,
            n,
        ) by {
            assert(combat_damage(s).player(Side::A).battlefield[i].damage <=
                s.a.battlefield[i].damage + STEP_DAMAGE);
            assert(permanent_bounded(s.cards, combat_limit(s), s.a.battlefield[i], b, n));
        }
        assert forall|i: int| 0 <= i < t.b.battlefield.len() implies permanent_bounded(
            t.cards, combat_limit(t),
            #[trigger] t.b.battlefield[i],
            b,
            n,
        ) by {
            assert(combat_damage(s).player(Side::B).battlefield[i].damage <=
                s.b.battlefield[i].damage + STEP_DAMAGE);
            assert(permanent_bounded(s.cards, combat_limit(s), s.b.battlefield[i], b, n));
        }
    }
}

// Spec: SAFE-1, no number overflows.
// Why: moving on empties the pools, draws a card or starts a turn.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_advance_bounded(s: State)
    requires
        bounded(s),
        tame(s.cards),
        playable(s),
        s.priority is Some,
        s.stack.len() == 0,
    ensures
        advance(s) matches Step::Next(t) ==> bounded(t),
{
    if advance(s) is Next {
        let t = advance(s)->Next_0;
        match s.phase {
            Phase::End => {
                let e = enter(s, Phase::Cleanup);
                lemma_kept(s, e);
                if e.player(e.active).hand.len() > HAND_LIMIT {
                    lemma_kept(s, t);
                } else {
                    lemma_end_turn_bounded(e);
                }
            },
            Phase::Upkeep => {
                lemma_kept(s, t);
            },
            Phase::DeclareBlockers | Phase::EarlyDamage => {
                let e = enter_damage(s);
                assert(t == damage_step(e));
                lemma_kept(s, e);
                lemma_damage_step_bounded(e, false);
            },
            Phase::EndCombat => {
                lemma_sum_same(s.a.battlefield, t.a.battlefield, tapped_one());
                lemma_sum_same(s.b.battlefield, t.b.battlefield, tapped_one());
                lemma_kept(s, t);
            },
            _ => {
                lemma_kept(s, t);
            },
        }
    }
}

// Spec: SAFE-1, no number overflows.
// Why: a point is divided only while the attacker has more power than it has
// given.
pub proof fn lemma_assign_bounded(s: State, blocker: nat, t: State)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        legal(s, Move::Assign(blocker)),
        t == on_creature(s, blocker, assign_one()),
    ensures
        cards_known(s.cards.len(), t.a),
        cards_known(s.cards.len(), t.b),
        bounded(t),
{
    let side = s.actor();
    let other = side.spec_other();
    lemma_budget(s);
    lemma_parts(s);
    assert(side == s.active);
    lemma_on_one_side(s, blocker, other);
    let theirs = s.player(other).battlefield;
    let mine = s.player(side).battlefield;
    let j = find(theirs, blocker);
    lemma_find(theirs, blocker);
    let q = theirs[j];
    let attacker = q.combat->Blocking_attacker;
    let given = q.combat->Blocking_assigned;
    lemma_find(mine, attacker);
    let i = find(mine, attacker);
    let holds = |p: Permanent<nat>| blocks(p, attacker);
    let each = |p: Permanent<nat>| assigned(p);
    lemma_sum_filtered(theirs, holds, each);
    let shares = theirs.map_values(
        |p: Permanent<nat>|
            if holds(p) {
                each(p)
            } else {
                0
            },
    );
    lemma_total_has(shares, j);
    assert(blockers(theirs, attacker).map_values(|p: Permanent<nat>| assigned(p))
        =~= theirs.filter(holds).map_values(each)) by {
        assert(holds =~= (|p: Permanent<nat>| blocks(p, attacker)));
    }
    assert(given < power(s.cards, mine[i]));
    assert(mine[i].card < s.cards.len()) by {
        assert(cards_known(s.cards.len(), s.player(side)));
    }
    assert(s.cards[mine[i].card as int].power <= 20);
    assert(permanent_bounded(s.cards, combat_limit(s), mine[i], budget(s), s.stack.len()));
    let after = t.player(other).battlefield;
    assert(t.player(side) == s.player(side));
    lemma_sum_same(theirs, after, tapped_one());
    assert(budget(t) == budget(s));
    assert forall|k: int| 0 <= k < after.len() implies permanent_bounded(
        t.cards, combat_limit(t),
        #[trigger] after[k],
        budget(t),
        t.stack.len(),
    ) by {
        assert(permanent_bounded(s.cards, combat_limit(s), theirs[k], budget(s), s.stack.len()));
        assert(after[k].card == theirs[k].card);
    }
}

// Spec: SAFE-1, no number overflows.
// Why: this move keeps the numbers within bounds.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_bounded_land(s: State, card: nat)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        legal(s, Move::PlayLand(card)),
        effect_of_move(s, Move::PlayLand(card)) is Next,
    ensures
        ({
            let t = effect_of_move(s, Move::PlayLand(card))->Next_0;
            bounded(t)
        }),
{
    let m = Move::PlayLand(card);
    let side = s.actor();
    let me = s.player(side);
    let t = effect_of_move(s, m)->Next_0;
    let n = s.stack.len();
    let b = budget(s);
    lemma_keeps_formed(s, m);
    lemma_without(me.hand, card);
    let x = arriving(s.next, card);
    lemma_sum_push(me.battlefield, x, tapped_one());
    assert(budget(t) >= b + 1);
    lemma_carried(s.cards, combat_limit(s), s.a.battlefield, s.a.battlefield, b, n, budget(t), n);
    lemma_carried(s.cards, combat_limit(s), s.b.battlefield, s.b.battlefield, b, n, budget(t), n);
    let mine = t.player(side).battlefield;
    assert forall|k: int| 0 <= k < mine.len() implies permanent_bounded(
        t.cards, combat_limit(t),
        #[trigger] mine[k],
        budget(t),
        n,
    ) by {
        if k < me.battlefield.len() {
            assert(mine[k] == me.battlefield[k]);
            assert(permanent_bounded(s.cards, combat_limit(s), me.battlefield[k], b, n));
        } else {
            assert(mine[k] == x);
            assert(n <= b);
        }
    }
        
}

// Spec: SAFE-1, no number overflows.
// Why: this move keeps the numbers within bounds.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_bounded_cast(s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        legal(s, Move::Cast(card, spend, target)),
        effect_of_move(s, Move::Cast(card, spend, target)) is Next,
    ensures
        ({
            let t = effect_of_move(s, Move::Cast(card, spend, target))->Next_0;
            bounded(t)
        }),
{
    let m = Move::Cast(card, spend, target);
    let side = s.actor();
    let me = s.player(side);
    let t = effect_of_move(s, m)->Next_0;
    let n = s.stack.len();
    let b = budget(s);
    lemma_keeps_formed(s, m);
    lemma_without(me.hand, card);
    let item = StackItem { controller: side, card, ability: None, source: 0, target };
    lemma_sum_push(s.stack, item, spell_one());
    lemma_sum_push(s.stack, item, spell_of(Side::A));
    lemma_sum_push(s.stack, item, spell_of(Side::B));
    assert(budget(t) == b + 1);
    lemma_carried(s.cards, combat_limit(s), s.a.battlefield, s.a.battlefield, b, n, b + 1, n + 1);
    lemma_carried(s.cards, combat_limit(s), s.b.battlefield, s.b.battlefield, b, n, b + 1, n + 1);
    assert(item_ok(s.cards, item));
    assert forall|k: int| 0 <= k < t.stack.len() implies item_ok(t.cards, #[trigger] t.stack[k]) by {
        if k < s.stack.len() {
            assert(t.stack[k] == s.stack[k]);
        }
    }
    assert(t.a.battlefield == s.a.battlefield && t.b.battlefield == s.b.battlefield);
        
}

// Spec: SAFE-1, no number overflows.
// Why: a list adds at most 20 mana an effect.
pub proof fn lemma_added(effects: Seq<Effect>)
    requires
        forall|j: int| 0 <= j < effects.len() ==> small(#[trigger] effects[j]),
    ensures
        mana_total(added(effects)) <= 20 * effects.len(),
    decreases effects.len(),
{
    if effects.len() > 0 {
        let before = effects.drop_last();
        assert forall|j: int| 0 <= j < before.len() implies small(#[trigger] before[j]) by {
            assert(before[j] == effects[j]);
        }
        lemma_added(before);
        assert(small(effects[effects.len() - 1]));
    }
}

// Spec: TURN-5, every action uses something up.
// Why: tapping or sacrificing is a use, and paying only takes from the pool.
#[verifier::spinoff_prover]
proof fn lemma_activation_pays(me: Player, cost: Seq<Part>, i: int, spend: Five<nat>)
    requires
        0 <= i < me.battlefield.len(),
        taps_in(cost) > 0 || sacrifices_in(cost) > 0,
        taps_in(cost) > 0 ==> !me.battlefield[i].tapped,
        pays_mana(me.pool, spend, mana_in(cost)),
    ensures
        used(pay(me, cost, i, spend)) >= used(me) + 1,
        mana_total(pay(me, cost, i, spend).pool) <= mana_total(me.pool),
{
    let p = pay(me, cost, i, spend);
    if sacrifices_in(cost) > 0 {
        lemma_sum_remove(me.battlefield, i, tapped_one());
    } else {
        lemma_sum_update(me.battlefield, i, Permanent { tapped: true, ..me.battlefield[i] }, tapped_one());
    }
}

// Spec: SAFE-1, no number overflows.
// Why: an ability put on the stack is one more item, no spell and well formed.
#[verifier::spinoff_prover]
proof fn lemma_activation_waits(s: State, t: State, item: StackItem<nat>)
    requires
        bounded(s),
        item.ability is Some,
        item_ok(s.cards, item),
        t.cards == s.cards,
        t.stack == s.stack.push(item),
    ensures
        total(t.stack.map_values(spell_one())) == total(s.stack.map_values(spell_one())),
        total(t.stack.map_values(spell_of(Side::A))) == total(s.stack.map_values(spell_of(Side::A))),
        total(t.stack.map_values(spell_of(Side::B))) == total(s.stack.map_values(spell_of(Side::B))),
        forall|k: int| 0 <= k < t.stack.len() ==> item_ok(t.cards, #[trigger] t.stack[k]),
{
    lemma_sum_push(s.stack, item, spell_one());
    lemma_sum_push(s.stack, item, spell_of(Side::A));
    lemma_sum_push(s.stack, item, spell_of(Side::B));
    assert forall|k: int| 0 <= k < t.stack.len() implies item_ok(t.cards, #[trigger] t.stack[k]) by {
        if k < s.stack.len() {
            assert(t.stack[k] == s.stack[k]);
        }
    }
}

// Spec: SAFE-1, no number overflows.
// Why: this move keeps the numbers within bounds.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_bounded_activate(s: State, number: nat, ability: nat, spend: Five<nat>, target: Option<Target<nat>>)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        legal(s, Move::Activate(number, ability, spend, target)),
        effect_of_move(s, Move::Activate(number, ability, spend, target)) is Next,
    ensures
        ({
            let t = effect_of_move(s, Move::Activate(number, ability, spend, target))->Next_0;
            bounded(t)
        }),
{
    let m = Move::Activate(number, ability, spend, target);
    let side = s.actor();
    let me = s.player(side);
    let t = effect_of_move(s, m)->Next_0;
    let n = s.stack.len();
    let b = budget(s);
    lemma_keeps_formed(s, m);
    let i = find(me.battlefield, number);
    lemma_find(me.battlefield, number);
    let card = me.battlefield[i].card;
    assert(cards_known(s.cards.len(), me));
    let used_ability = s.cards[card as int].abilities[ability as int];
    assert(taps_in(used_ability.cost) > 0 || sacrifices_in(used_ability.cost) > 0);
    assert(s.cards[card as int].power <= 20);
    assert(small_list(used_ability.effects));
    lemma_added(used_ability.effects);
    let p = pay(me, used_ability.cost, i, spend);
    lemma_activation_pays(me, used_ability.cost, i, spend);
    let waits: nat = if mana_only(used_ability.effects) {
        n
    } else {
        n + 1
    };
    let item = StackItem { controller: side, card, ability: Some(ability), source: number, target };
    if !mana_only(used_ability.effects) {
        lemma_activation_waits(s, t, item);
    }
    let has = budget(t);
    assert(has >= b + 1);
    let other = s.player(side.spec_other()).battlefield;
    assert(t.player(side.spec_other()).battlefield == other);
    lemma_carried(s.cards, combat_limit(s), other, other, b, n, has, waits);
    if sacrifices_in(used_ability.cost) > 0 {
        lemma_without_one(s.cards, combat_limit(s), me.battlefield, i, b, has, n, waits);
    } else {
        lemma_carried(
            s.cards, combat_limit(s),
            me.battlefield,
            t.player(side).battlefield,
            b,
            n,
            has,
            waits,
        );
    }
    assert(zones(t, Side::A) <= MOST_CARDS && zones(t, Side::B) <= MOST_CARDS);
    assert(t.stack.len() == waits && waits <= has);
    assert forall|k: int| 0 <= k < t.stack.len() implies item_ok(t.cards, #[trigger] t.stack[k]) by {
        if k < s.stack.len() {
            assert(t.stack[k] == s.stack[k]);
        }
    }
    assert(mana_total(t.a.pool) + MOST_ADDED * waits <= MOST_ADDED * has);
    assert(mana_total(t.b.pool) + MOST_ADDED * waits <= MOST_ADDED * has);
}

// Spec: SAFE-1, no number overflows.
// Why: this move keeps the numbers within bounds.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_bounded_attack(s: State, number: nat)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        legal(s, Move::Attack(number)),
        effect_of_move(s, Move::Attack(number)) is Next,
    ensures
        ({
            let t = effect_of_move(s, Move::Attack(number))->Next_0;
            bounded(t)
        }),
{
    let m = Move::Attack(number);
    let side = s.actor();
    let me = s.player(side);
    let t = effect_of_move(s, m)->Next_0;
    let n = s.stack.len();
    let b = budget(s);
    lemma_keeps_formed(s, m);
    let i = find(me.battlefield, number);
    lemma_find(me.battlefield, number);
    let p = declared_attacker(s.cards, me.battlefield[i]);
    lemma_sum_update(me.battlefield, i, p, tapped_one());
    assert(budget(t) >= b);
    let other = s.player(side.spec_other()).battlefield;
    lemma_carried(s.cards, combat_limit(s), other, other, b, n, budget(t), n);
    let mine = t.player(side).battlefield;
    assert forall|k: int| 0 <= k < mine.len() implies permanent_bounded(
        t.cards, combat_limit(t),
        #[trigger] mine[k],
        budget(t),
        n,
    ) by {
        assert(permanent_bounded(s.cards, combat_limit(s), me.battlefield[k], b, n));
    }
}

// Spec: SAFE-1, no number overflows.
// Why: this move keeps the numbers within bounds.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_bounded_block(s: State, blocker: nat, attacker: nat)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        legal(s, Move::Block(blocker, attacker)),
        effect_of_move(s, Move::Block(blocker, attacker)) is Next,
    ensures
        ({
            let t = effect_of_move(s, Move::Block(blocker, attacker))->Next_0;
            bounded(t)
        }),
{
    let m = Move::Block(blocker, attacker);
    let side = s.actor();
    let me = s.player(side);
    let t = effect_of_move(s, m)->Next_0;
    let n = s.stack.len();
    let b = budget(s);
    lemma_keeps_formed(s, m);
    let i = find(me.battlefield, blocker);
    lemma_find(me.battlefield, blocker);
    let q = Permanent {
        combat: Combat::Blocking { attacker, assigned: 0 },
        ..me.battlefield[i]
    };
    let u = s.with(side, Player { battlefield: me.battlefield.update(i, q), ..me });
    lemma_parts(s);
    assert(numbers(u.a.battlefield) =~= numbers(s.a.battlefield));
    assert(numbers(u.b.battlefield) =~= numbers(s.b.battlefield));
    assert(apart(u));
    assert(side == s.active.spec_other());
    let theirs = u.player(s.active).battlefield;
    lemma_find(theirs, attacker);
    lemma_on_one_side(u, attacker, s.active);
    let k = find(theirs, attacker);
    let hit = Permanent { combat: Combat::Attacking { blocked: true }, ..theirs[k] };
    assert(t.player(s.active).battlefield == theirs.update(k, hit));
    assert(t.player(side) == u.player(side));
    lemma_sum_same(theirs, theirs.update(k, hit), tapped_one());
    lemma_sum_same(me.battlefield, me.battlefield.update(i, q), tapped_one());
    assert(budget(t) == b);
    assert(permanent_bounded(s.cards, combat_limit(s), theirs[k], b, n));
    assert(permanent_bounded(s.cards, combat_limit(s), me.battlefield[i], b, n));
    let mine = t.player(side).battlefield;
    let struck = t.player(s.active).battlefield;
    assert forall|x: int| 0 <= x < mine.len() implies permanent_bounded(
        t.cards, combat_limit(t),
        #[trigger] mine[x],
        b,
        n,
    ) by {
        assert(permanent_bounded(s.cards, combat_limit(s), me.battlefield[x], b, n));
    }
    assert forall|x: int| 0 <= x < struck.len() implies permanent_bounded(
        t.cards, combat_limit(t),
        #[trigger] struck[x],
        b,
        n,
    ) by {
        assert(permanent_bounded(s.cards, combat_limit(s), theirs[x], b, n));
    }
        
}

// Spec: SAFE-1, no number overflows.
// Why: this move keeps the numbers within bounds.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_bounded_assign_move(s: State, blocker: nat)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        legal(s, Move::Assign(blocker)),
        effect_of_move(s, Move::Assign(blocker)) is Next,
    ensures
        ({
            let t = effect_of_move(s, Move::Assign(blocker))->Next_0;
            bounded(t)
        }),
{
    let m = Move::Assign(blocker);
    let side = s.actor();
    lemma_keeps_formed(s, m);
    let u = on_creature(s, blocker, assign_one());
    lemma_assign_bounded(s, blocker, u);
    lemma_damage_step_bounded(u, false);
}

// Spec: SAFE-1, no number overflows.
// Why: this move keeps the numbers within bounds.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_bounded_discard(s: State, card: nat)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        legal(s, Move::Discard(card)),
        effect_of_move(s, Move::Discard(card)) is Next,
    ensures
        ({
            let t = effect_of_move(s, Move::Discard(card))->Next_0;
            bounded(t)
        }),
{
    let m = Move::Discard(card);
    let side = s.actor();
    let me = s.player(side);
    let t = effect_of_move(s, m)->Next_0;
    let n = s.stack.len();
    let b = budget(s);
    lemma_keeps_formed(s, m);
    lemma_without(me.hand, card);
    let p = Player {
        hand: without(me.hand, card),
        graveyard: me.graveyard.push(card),
        ..me
    };
    let u = s.with(side, p);
    assert(budget(u) == b + 3);
    lemma_carried(s.cards, combat_limit(s), s.a.battlefield, s.a.battlefield, b, n, b + 3, n);
    lemma_carried(s.cards, combat_limit(s), s.b.battlefield, s.b.battlefield, b, n, b + 3, n);
    assert(bounded(u));
    if u.player(u.active).hand.len() <= HAND_LIMIT {
        lemma_end_turn_bounded(u);
    } else {
        lemma_kept(u, t);
    }
        
}

// Spec: SAFE-1, no number overflows.
// Why: this move keeps the numbers within bounds.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_bounded_pass(s: State)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        legal(s, Move::Pass),
        effect_of_move(s, Move::Pass) is Next,
    ensures
        ({
            let t = effect_of_move(s, Move::Pass)->Next_0;
            bounded(t) && t.cards == s.cards
        }),
{
    let m = Move::Pass;
    let side = s.actor();
    let t = effect_of_move(s, m)->Next_0;
    let n = s.stack.len();
    lemma_keeps_formed(s, m);
    if !s.passed {
        lemma_kept(s, t);
    } else if n > 0 {
        let item = s.stack.last();
        let u = give(State { stack: s.stack.drop_last(), ..s }, s.active);
        lemma_run_in_step(u, item, effects_of_item(s.cards, item));
        lemma_resolve_bounded(s);
    } else {
        lemma_advance_bounded(s);
    }
}

// Spec: SAFE-1, no number overflows.
// Why: this move keeps the numbers within bounds.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_bounded_done(s: State)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        legal(s, Move::Done),
        effect_of_move(s, Move::Done) is Next,
    ensures
        ({
            let t = effect_of_move(s, Move::Done)->Next_0;
            bounded(t)
        }),
{
    if s.phase is EarlyDamage || s.phase is CombatDamage {
        lemma_damage_step_bounded(s, true);
    } else {
        lemma_kept(s, effect_of_move(s, Move::Done)->Next_0);
    }
}

// Spec: SAFE-1, no number overflows.
// Why: from a state within bounds, play stays within them.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_keeps_bounded(s: State, m: Move)
    requires
        bounded(s),
        playable(s),
        tame(s.cards),
        legal(s, m),
    ensures
        effect_of_move(s, m) matches Step::Next(t) ==> bounded(t) && t.cards == s.cards,
        apply(s, m) matches Step::Next(t) ==> bounded(t),
{
    if effect_of_move(s, m) is Won {
        return;
    }
    match m {
        Move::PlayLand(card) => lemma_bounded_land(s, card),
        Move::Cast(card, spend, target) => lemma_bounded_cast(s, card, spend, target),
        Move::Activate(number, ability, spend, target) => lemma_bounded_activate(s, number, ability, spend, target),
        Move::Attack(number) => lemma_bounded_attack(s, number),
        Move::Block(blocker, attacker) => lemma_bounded_block(s, blocker, attacker),
        Move::Assign(blocker) => lemma_bounded_assign_move(s, blocker),
        Move::Discard(card) => lemma_bounded_discard(s, card),
        Move::Keep(number) => lemma_bounded_keep(s, number),
        Move::Pass => lemma_bounded_pass(s),
        Move::Done => lemma_bounded_done(s),
    }
    lemma_keeps_formed(s, m);
    let t = effect_of_move(s, m)->Next_0;
    if t.priority is Some {
        lemma_settle_bounded(t);
    }
}

} // verus!
