//! Every move lowers the count, so every game ends.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::invariants::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::sums::*;
#[cfg(verus_only)]
use turn_game::Side;
#[cfg(verus_only)]
use turn_game::spec::{Step, lower};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

// ---- Sums over a battlefield. ----

// Spec: TURN-5, every action uses something up.
// Why: changing one thing changes a sum over all by as much.
pub proof fn lemma_sum_update<A>(v: Seq<A>, i: int, x: A, f: spec_fn(A) -> nat)
    requires
        0 <= i < v.len(),
    ensures
        total(v.update(i, x).map_values(f)) + f(v[i]) == total(v.map_values(f)) + f(x),
{
    assert(v.update(i, x).map_values(f) =~= v.map_values(f).update(i, f(x)));
    lemma_total_update(v.map_values(f), i, f(x));
}

// Spec: TURN-5, every action uses something up.
// Why: a thing added adds its own share.
pub proof fn lemma_sum_push<A>(v: Seq<A>, x: A, f: spec_fn(A) -> nat)
    ensures
        total(v.push(x).map_values(f)) == total(v.map_values(f)) + f(x),
{
    assert(v.push(x).map_values(f).drop_last() =~= v.map_values(f));
}

// Spec: TURN-5, every action uses something up.
// Why: a thing removed takes its own share.
pub proof fn lemma_sum_remove<A>(v: Seq<A>, i: int, f: spec_fn(A) -> nat)
    requires
        0 <= i < v.len(),
    ensures
        total(v.remove(i).map_values(f)) + f(v[i]) == total(v.map_values(f)),
    decreases v.len(),
{
    if i == v.len() - 1 {
        assert(v.remove(i) =~= v.drop_last());
        assert(v.map_values(f).drop_last() =~= v.drop_last().map_values(f));
    } else {
        lemma_sum_remove(v.drop_last(), i, f);
        assert(v.remove(i) =~= v.drop_last().remove(i).push(v.last()));
        lemma_sum_push(v.drop_last().remove(i), v.last(), f);
        assert(v.map_values(f).drop_last() =~= v.drop_last().map_values(f));
    }
}

// Spec: PLAY-2, every game ends.
// Why: what gives the same shares has the same sum.
pub proof fn lemma_sum_same<A>(v: Seq<A>, w: Seq<A>, f: spec_fn(A) -> nat)
    requires
        v.len() == w.len(),
        forall|i: int| 0 <= i < v.len() ==> f(#[trigger] v[i]) == f(w[i]),
    ensures
        total(v.map_values(f)) == total(w.map_values(f)),
{
    assert(v.map_values(f) =~= w.map_values(f));
}

// Spec: PLAY-2, every game ends.
// Why: a sum over some of the things is a sum over all, with nothing for the
// rest.
pub proof fn lemma_sum_filtered<A>(v: Seq<A>, holds: spec_fn(A) -> bool, f: spec_fn(A) -> nat)
    ensures
        total(v.filter(holds).map_values(f)) == total(
            v.map_values(
                |x: A|
                    if holds(x) {
                        f(x)
                    } else {
                        0
                    },
            ),
        ),
        total(v.filter(holds).map_values(f)) <= total(v.map_values(f)),
    decreases v.len(),
{
    reveal(Seq::filter);
    let g = |x: A|
        if holds(x) {
            f(x)
        } else {
            0nat
        };
    if v.len() > 0 {
        let front = v.drop_last();
        let x = v.last();
        lemma_sum_filtered(front, holds, f);
        assert(v =~= front.push(x));
        lemma_sum_push(front, x, f);
        lemma_sum_push(front, x, g);
        if holds(x) {
            assert(v.filter(holds) =~= front.filter(holds).push(x));
            lemma_sum_push(front.filter(holds), x, f);
        } else {
            assert(v.filter(holds) =~= front.filter(holds));
        }
    }
}

// ---- What a move uses up. ----

pub open spec fn weights() -> spec_fn(Permanent<nat>) -> nat {
    |p: Permanent<nat>| weight(p)
}

pub open spec fn stack_weights() -> spec_fn(StackItem<nat>) -> nat {
    |x: StackItem<nat>| stack_weight(x)
}

// Spec: PLAY-2, every game ends.
// Why: a sum over what stays is less by at least what one that goes weighed.
proof fn lemma_filtered_loses<A>(v: Seq<A>, j: int, holds: spec_fn(A) -> bool, f: spec_fn(A) -> nat)
    requires
        0 <= j < v.len(),
        !holds(v[j]),
    ensures
        total(v.filter(holds).map_values(f)) + f(v[j]) <= total(v.map_values(f)),
{
    let g = |x: A|
        if holds(x) {
            f(x)
        } else {
            0nat
        };
    lemma_sum_filtered(v, holds, f);
    lemma_sum_filtered(v.remove(j), holds, f);
    lemma_sum_remove(v, j, f);
    lemma_sum_remove(v, j, g);
    assert(total(v.filter(holds).map_values(f)) == total(v.map_values(g)));
    assert(total(v.remove(j).filter(holds).map_values(f)) == total(v.remove(j).map_values(g)));
}

// Spec: PLAY-2, every game ends.
// Why: state-based actions add nothing to what there is to use up.
proof fn lemma_settle_counts(t: State)
    requires
        t.priority is Some,
    ensures
        settle(t) matches Step::Next(u) ==> count(u).0 == count(t).0 && count(u).1 <= count(t).1,
{
    let lives = |p: Permanent<nat>| !dies(t.cards, p);
    lemma_sum_filtered(t.a.battlefield, lives, weights());
    lemma_sum_filtered(t.b.battlefield, lives, weights());
}

// Spec: TURN-5, a point of damage once divided stays divided.
// Why: the sum still to divide falls by the point given.
proof fn lemma_assign_counts(s: State, blocker: nat, t: State)
    requires
        playable(s),
        legal(s, Move::Assign(blocker)),
        t == on_creature(s, blocker, assign_one()),
    ensures
        left_to_give(t) + 1 == left_to_give(s),
        resources(t) + 1 == resources(s),
        t.phase == s.phase && t.turn == s.turn && t.priority == s.priority && t.passed == s.passed,
        t.a.library == s.a.library && t.b.library == s.b.library,
{
    let other = s.active.spec_other();
    lemma_parts(s);
    lemma_on_one_side(s, blocker, other);
    let theirs = s.player(other).battlefield;
    let mine = s.player(s.active).battlefield;
    let j = find(theirs, blocker);
    lemma_find(theirs, blocker);
    let q = theirs[j];
    let attacker = q.combat->Blocking_attacker;
    let given = q.combat->Blocking_assigned;
    let q2 = Permanent { combat: Combat::Blocking { attacker, assigned: given + 1 }, ..q };
    let theirs2 = theirs.update(j, q2);
    assert(t.player(other).battlefield == theirs2);
    assert(t.player(s.active) == s.player(s.active));
    let i = find(mine, attacker);
    lemma_find(mine, attacker);
    let sums = Seq::new(mine.len(), |k: int| to_give(s, mine[k].number));
    let sums2 = Seq::new(mine.len(), |k: int| to_give(t, mine[k].number));
    let each = |p: Permanent<nat>| assigned(p);
    assert(sums2 =~= sums.update(i, (sums[i] - 1) as nat)) by {
        assert forall|k: int| 0 <= k < mine.len() implies #[trigger] sums2[k] == sums.update(
            i,
            (sums[i] - 1) as nat,
        )[k] by {
            let n = mine[k].number;
            let holds = |p: Permanent<nat>| blocks(p, n);
            let f = |p: Permanent<nat>|
                if holds(p) {
                    each(p)
                } else {
                    0
                };
            lemma_sum_filtered(theirs, holds, each);
            lemma_sum_filtered(theirs2, holds, each);
            lemma_sum_update(theirs, j, q2, f);
            lemma_filter_len(theirs, theirs2, holds);
            assert(blockers(theirs, n).map_values(|p: Permanent<nat>| assigned(p))
                =~= theirs.filter(holds).map_values(each)) by {
                assert(holds =~= (|p: Permanent<nat>| blocks(p, n)));
            }
            assert(blockers(theirs2, n).map_values(|p: Permanent<nat>| assigned(p))
                =~= theirs2.filter(holds).map_values(each)) by {
                assert(holds =~= (|p: Permanent<nat>| blocks(p, n)));
            }
            if n == attacker {
                assert(numbers(mine)[k] == n);
                assert(numbers(mine)[i] == n);
                assert(numbers(mine).no_duplicates());
                assert(k == i);
            } else {
                assert(k != i);
            }
        }
    }
    assert(sums[i] == to_give(s, attacker));
    lemma_total_update(sums, i, (sums[i] - 1) as nat);
    lemma_sum_update(theirs, j, q2, weights());
}

// Spec: PLAY-2, every game ends.
// Why: changes that keep what each thing is filtered by keep how many are.
proof fn lemma_filter_len<A>(v: Seq<A>, w: Seq<A>, holds: spec_fn(A) -> bool)
    requires
        v.len() == w.len(),
        forall|i: int| 0 <= i < v.len() ==> holds(#[trigger] v[i]) == holds(w[i]),
    ensures
        v.filter(holds).len() == w.filter(holds).len(),
    decreases v.len(),
{
    reveal(Seq::filter);
    if v.len() > 0 {
        assert forall|i: int| 0 <= i < v.len() - 1 implies holds(#[trigger] v.drop_last()[i])
            == holds(w.drop_last()[i]) by {
            assert(holds(v[i]) == holds(w[i]));
        }
        lemma_filter_len(v.drop_last(), w.drop_last(), holds);
        assert(holds(v[v.len() - 1]) == holds(w[v.len() - 1]));
    }
}

// Spec: PLAY-2, every game ends.
// Why: what an effect does adds nothing to what there is to use up.
proof fn lemma_affect_counts(s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>)
    requires
        still_there(s, target),
        s.priority is Some,
    ensures
        resources(affect(s, item, effect, target)) <= resources(s),
        affect(s, item, effect, target).phase == s.phase,
        affect(s, item, effect, target).turn == s.turn,
        affect(s, item, effect, target).priority == s.priority,
        affect(s, item, effect, target).passed == s.passed,
        affect(s, item, effect, target).stack == s.stack,
        affect(s, item, effect, target).a.library == s.a.library,
        affect(s, item, effect, target).b.library == s.b.library,
{
    let t = affect(s, item, effect, target);
    if t == s {
        return;
    }
    match target {
        Target::Player(_) => {},
        Target::Creature(c) => {
            lemma_find(s.a.battlefield, c);
            lemma_find(s.b.battlefield, c);
            let (field, after) = if on_field(s.a.battlefield, c) {
                (s.a.battlefield, t.a.battlefield)
            } else {
                (s.b.battlefield, t.b.battlefield)
            };
            let i = find(field, c);
            match effect {
                Effect::Destroy(..) => {
                    lemma_sum_remove(field, i, weights());
                },
                Effect::AddMana(_) => {},
                _ => {
                    lemma_sum_same(field, after, weights());
                },
            }
        },
    }
}

// Spec: PLAY-2, every game ends.
// Why: nor does a list of effects.
proof fn lemma_run_counts(s: State, item: StackItem<nat>, effects: Seq<Effect>)
    requires
        s.priority is Some,
    ensures
        resources(run_effects(s, item, effects)) <= resources(s),
        run_effects(s, item, effects).phase == s.phase,
        run_effects(s, item, effects).turn == s.turn,
        run_effects(s, item, effects).priority == s.priority,
        run_effects(s, item, effects).passed == s.passed,
        run_effects(s, item, effects).stack == s.stack,
        run_effects(s, item, effects).a.library == s.a.library,
        run_effects(s, item, effects).b.library == s.b.library,
    decreases effects.len(),
{
    if effects.len() > 0 {
        lemma_run_counts(s, item, effects.drop_last());
        let x = run_effects(s, item, effects.drop_last());
        if !(effects.last() is AddMana) && item.target is Some && still_there(x, item.target->0) {
            lemma_affect_counts(x, item, effects.last(), item.target->0);
        }
    }
}

// Spec: PLAY-2, every game ends.
// Why: resolving takes an object off the stack, which outweighs what it leaves.
proof fn lemma_resolve_counts(s: State)
    requires
        playable(s),
        s.priority is Some,
        s.passed,
        s.stack.len() > 0,
    ensures
        lower(count(resolve(s)), count(s)),
{
    let item = s.stack.last();
    let u = give(State { stack: s.stack.drop_last(), ..s }, s.active);
    assert(s.stack =~= s.stack.drop_last().push(item));
    lemma_sum_push(s.stack.drop_last(), item, stack_weights());
    assert(s.stack.map_values(|x: StackItem<nat>| stack_weight(x)) =~= s.stack.map_values(
        stack_weights(),
    ));
    assert(u.stack.map_values(|x: StackItem<nat>| stack_weight(x)) =~= u.stack.map_values(
        stack_weights(),
    ));
    assert(resources(u) + stack_weight(item) == resources(s));
    let t = resolve(s);
    if creature_spell(s.cards, item) {
        let p = u.player(item.controller);
        lemma_sum_push(p.battlefield, arriving(u.next, item.card), weights());
        assert(resources(t) <= resources(u) + 5);
    } else {
        let effects = effects_of_item(u.cards, item);
        let after = if mana_only(effects) || has_legal_target(u, item) {
            run_effects(u, item, effects)
        } else {
            u
        };
        lemma_run_counts(u, item, effects);
        assert(resources(t) == resources(after));
    }
}

// Spec: PLAY-2, every game ends.
// Why: moving on goes to a later step, or to a turn with a draw fewer to come.
proof fn lemma_advance_counts(s: State)
    requires
        playable(s),
        s.priority is Some,
    ensures
        advance(s) matches Step::Next(t) ==> count(t).0 < count(s).0,
{
}

// Spec: PLAY-2, every game ends.
// Why: each legal move moves on, or uses something up within a step.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_move_counts(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
    ensures
        apply(s, m) matches Step::Next(t) ==> lower(count(t), count(s)),
{
    if apply(s, m) is Won {
        return;
    }
    let side = s.actor();
    let me = s.player(side);
    let t = effect_of_move(s, m)->Next_0;
    let weigh = |p: Permanent<nat>| weight(p);
    assert(weigh =~= weights());
    assert(me.battlefield.map_values(|p: Permanent<nat>| weight(p)) =~= me.battlefield.map_values(
        weights(),
    ));
    match m {
        Move::PlayLand(card) => {
            lemma_without(me.hand, card);
            lemma_sum_push(me.battlefield, arriving(s.next, card), weights());
            assert(resources(t) + 2 <= resources(s));
        },
        Move::Cast(card, spend, target) => {
            lemma_without(me.hand, card);
            let item = StackItem { controller: side, card, ability: None, source: 0, target };
            lemma_sum_push(s.stack, item, stack_weights());
            assert(t.stack.map_values(|x: StackItem<nat>| stack_weight(x)) =~= t.stack.map_values(
                stack_weights(),
            ));
            assert(s.stack.map_values(|x: StackItem<nat>| stack_weight(x)) =~= s.stack.map_values(
                stack_weights(),
            ));
            assert(resources(t) + 1 == resources(s));
        },
        Move::Activate(number, ability, spend, target) => {
            let i = find(me.battlefield, number);
            let card = me.battlefield[i].card;
            let used = s.cards[card as int].abilities[ability as int];
            lemma_find(me.battlefield, number);
            assert(taps_in(used.cost) > 0 || sacrifices_in(used.cost) > 0);
            let p = pay(me, used.cost, i, spend);
            if sacrifices_in(used.cost) > 0 {
                lemma_sum_remove(me.battlefield, i, weights());
            } else {
                lemma_sum_update(
                    me.battlefield,
                    i,
                    Permanent { tapped: true, ..me.battlefield[i] },
                    weights(),
                );
            }
            assert(total(p.battlefield.map_values(weights())) + 2 <= total(
                me.battlefield.map_values(weights()),
            ));
            assert(p.battlefield.map_values(|p: Permanent<nat>| weight(p))
                =~= p.battlefield.map_values(weights()));
            if !mana_only(used.effects) {
                let item = StackItem { controller: side, card, ability: Some(ability), source: number, target };
                lemma_sum_push(s.stack, item, stack_weights());
                assert(t.stack.map_values(|x: StackItem<nat>| stack_weight(x))
                    =~= t.stack.map_values(stack_weights()));
                assert(s.stack.map_values(|x: StackItem<nat>| stack_weight(x))
                    =~= s.stack.map_values(stack_weights()));
            }
            assert(resources(t) < resources(s));
        },
        Move::Attack(number) => {
            let i = find(me.battlefield, number);
            lemma_find(me.battlefield, number);
            let p = declared_attacker(s.cards, me.battlefield[i]);
            lemma_sum_update(me.battlefield, i, p, weights());
            assert(t.player(side).battlefield.map_values(|p: Permanent<nat>| weight(p))
                =~= t.player(side).battlefield.map_values(weights()));
        },
        Move::Block(blocker, attacker) => {
            let i = find(me.battlefield, blocker);
            lemma_find(me.battlefield, blocker);
            let q = Permanent {
                combat: Combat::Blocking { attacker, assigned: 0 },
                ..me.battlefield[i]
            };
            let u = s.with(side, Player { battlefield: me.battlefield.update(i, q), ..me });
            lemma_sum_update(me.battlefield, i, q, weights());
            assert(u.player(side).battlefield.map_values(|p: Permanent<nat>| weight(p))
                =~= u.player(side).battlefield.map_values(weights()));
            assert(resources(u) + 1 == resources(s));
            assert(numbers(u.a.battlefield) =~= numbers(s.a.battlefield));
            assert(numbers(u.b.battlefield) =~= numbers(s.b.battlefield));
            lemma_parts(s);
            assert(apart(u));
            assert(side == s.active.spec_other());
            let theirs = u.player(s.active).battlefield;
            lemma_find(theirs, attacker);
            lemma_on_one_side(u, attacker, s.active);
            let k = find(theirs, attacker);
            let hit = Permanent { combat: Combat::Attacking { blocked: true }, ..theirs[k] };
            lemma_sum_same(theirs, theirs.update(k, hit), weights());
            assert(t.player(s.active).battlefield == theirs.update(k, hit));
            assert(t.player(side) == u.player(side));
            assert(theirs.map_values(|p: Permanent<nat>| weight(p)) =~= theirs.map_values(
                weights(),
            ));
            assert(theirs.update(k, hit).map_values(|p: Permanent<nat>| weight(p))
                =~= theirs.update(k, hit).map_values(weights()));
            assert(resources(t) == resources(u));
        },
        Move::Assign(blocker) => {
            let u = on_creature(s, blocker, assign_one());
            lemma_assign_counts(s, blocker, u);
            if left_to_give(u) > 0 {
                lemma_same_to_give(u, t);
            }
        },
        Move::Keep(number) => {
            lemma_find(me.battlefield, number);
            let i = find(me.battlefield, number);
            let card = me.battlefield[i].card;
            // Another of the name leaves.
            let j = choose|j: int|
                0 <= j < me.battlefield.len() && j != i && (#[trigger] me.battlefield[j]).card
                    == card;
            lemma_parts(s);
            assert(numbers(me.battlefield)[i] == number);
            assert(numbers(me.battlefield)[j] == me.battlefield[j].number);
            let stays = stays_with(card, number);
            assert(!stays(me.battlefield[j]));
            lemma_filtered_loses(me.battlefield, j, stays, weights());
            assert(t.player(side).battlefield == me.battlefield.filter(stays));
            assert(me.battlefield.filter(stays).map_values(|p: Permanent<nat>| weight(p))
                =~= me.battlefield.filter(stays).map_values(weights()));
            assert(me.battlefield.map_values(|p: Permanent<nat>| weight(p))
                =~= me.battlefield.map_values(weights()));
            assert(t.player(side.spec_other()) == s.player(side.spec_other()));
            assert(resources(t) < resources(s));
        },
        Move::Discard(card) => {
            lemma_without(me.hand, card);
        },
        Move::Pass => if !s.passed {
        } else if s.stack.len() > 0 {
            lemma_resolve_counts(s);
        } else {
            lemma_advance_counts(s);
        },
        Move::Done => {},
    }
    if t.priority is Some {
        lemma_settle_counts(t);
    }
}

} // verus!
