//! Why the strategy's choice is always a legal move (PLAY-1).

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::choices::{lemma_ranked, ranked};
#[cfg(verus_only)]
use crate::deck::listing;
#[cfg(verus_only)]
use crate::greedy::{lemma_first, lemma_instant, lemma_least};
#[cfg(verus_only)]
use crate::holding::{keeps, lemma_paid_instant, lemma_paid_ritual};
#[cfg(verus_only)]
use crate::invariants::*;
#[cfg(verus_only)]
use crate::mana::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use turn_game::Side;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

// Spec: PLAY-1, only legal moves are made.
// Why: what the strategy reads of the state is as it is.
pub proof fn lemma_view(s: State)
    ensures
        view(s).me == s.actor(),
        view(s).game.cards == s.cards,
        view(s).game.stack == s.stack,
        view(s).game.phase == s.phase,
        view(s).game.active == s.active,
        view(s).game.priority == s.priority,
        mine(view(s)).battlefield == s.player(s.actor()).battlefield,
        mine(view(s)).hand == s.player(s.actor()).hand,
        mine(view(s)).pool == s.player(s.actor()).pool,
        mine(view(s)).lands_played == s.player(s.actor()).lands_played,
        mine(view(s)).land_allowance == s.player(s.actor()).land_allowance,
        theirs(view(s)).battlefield == s.player(s.actor().spec_other()).battlefield,
        view(s).game.player(s.active).battlefield == s.player(s.active).battlefield,
        view(s).game.player(s.active.spec_other()).battlefield == s.player(
            s.active.spec_other(),
        ).battlefield,
        own_main(view(s).game, view(s).me) == own_main(s, s.actor()),
        forall|a: nat| #[trigger] to_give(view(s).game, a) == to_give(s, a),
{
    let v = view(s);
    assert(v.game.player(Side::A).battlefield == s.a.battlefield);
    assert(v.game.player(Side::B).battlefield == s.b.battlefield);
}

// Spec: PLAY-1, only legal moves are made.
// Why: a permanent is found again by its number.
pub proof fn lemma_found(s: State, side: Side, i: int)
    requires
        numbered(s),
        0 <= i < s.player(side).battlefield.len(),
    ensures
        find(s.player(side).battlefield, s.player(side).battlefield[i].number) == i,
        on_field(s.player(side).battlefield, s.player(side).battlefield[i].number),
{
    lemma_parts(s);
    let field = s.player(side).battlefield;
    let number = field[i].number;
    lemma_find(field, number);
    let at = find(field, number);
    assert(numbers(field).no_duplicates());
    if at != i {
        assert(at < i);
        assert(numbers(field)[at] != numbers(field)[i]);
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: mana that leaves nothing of a cost to make pays it.
pub proof fn lemma_spending(pool: Five<nat>, cost: ManaCost)
    requires
        rest(cost, pool).total() == 0,
    ensures
        pays_mana(pool, spending(pool, cost), cost),
{
    let left = rest(cost, pool);
    assert forall|k: int| 0 <= k < 5 implies #[trigger] cost.pips.at(k) <= pool.at(k) by {
        assert(left.pips.at(k) == 0);
    }
    assert(cost.pips.at(0) <= pool.at(0) && cost.pips.at(1) <= pool.at(1));
    assert(cost.pips.at(2) <= pool.at(2) && cost.pips.at(3) <= pool.at(3));
    assert(cost.pips.at(4) <= pool.at(4));
    let spend = spending(pool, cost);
    assert forall|k: int| 0 <= k < 5 implies cost.pips.at(k) <= #[trigger] spend.at(k)
        <= pool.at(k) by {}
}

/// The move a use of mana ends in.
pub open spec fn made(deed: Use, spend: Five<nat>) -> Move {
    match deed {
        Use::Cast(card, target) => Move::Cast(card, spend, target),
        Use::Activate(number, ability, target) => Move::Activate(number, ability, spend, target),
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: each land among the combinations comes from the original list.
pub proof fn lemma_taken(list: Seq<nat>, n: nat)
    ensures
        takings(list, n).len() > 0 ==> n <= list.len(),
        forall|j: int| 0 <= j < takings(list, n).len() ==> {
            let row = #[trigger] takings(list, n)[j];
            row.len() == n && forall|i: int| 0 <= i < row.len() ==> list.contains(#[trigger] row[i])
        },
    decreases list.len(),
{
    let all = takings(list, n);
    if n > 0 && list.len() > 0 {
        let tail = list.drop_first();
        let shorter = takings(tail, (n - 1) as nat);
        lemma_taken(tail, (n - 1) as nat);
        lemma_taken(tail, n);
        assert forall|j: int| 0 <= j < all.len() implies {
            let row = #[trigger] all[j];
            row.len() == n && forall|i: int| 0 <= i < row.len() ==> list.contains(#[trigger] row[i])
        } by {
            let row = all[j];
            if j < shorter.len() {
                assert(row == seq![list[0]] + shorter[j]);
            } else {
                assert(row == takings(tail, n)[j - shorter.len()]);
            }
            assert forall|i: int| 0 <= i < row.len() implies list.contains(#[trigger] row[i]) by {
                if j < shorter.len() && i == 0 {
                    assert(row[i] == list[0]);
                } else {
                    assert(tail.contains(row[i]));
                    let k = choose|k: int| 0 <= k < tail.len() && tail[k] == row[i];
                    assert(list[k + 1] == row[i]);
                }
            }
        }
    }
}

// Spec: PLAY-1, MANA-1.3
// Why: the minimum identifies a payable row within the remaining land allowance.
pub proof fn lemma_fewest_row(v: Sight, from: Seq<Seq<Five<nat>>>, demand: ManaCost) -> (j: int)
    requires
        fewest(v, from, demand) is Some,
    ensures
        ({
            let n = fewest(v, from, demand)->0;
            let rows = takings(playable_lands(v), n as nat);
            &&& 0 <= n <= plays_left(mine(v))
            &&& 0 <= j < rows.len()
            &&& rows[j].len() == n
            &&& pays(v.game.cards, from, rows[j], demand)
        }),
{
    let list = playable_lands(v);
    let n = fewest(v, from, demand)->0;
    let enough = |k: int| funded_by(v.game.cards, from, takings(list, k as nat), demand);
    lemma_first(smaller(plays_left(mine(v)), list.len()) + 1, enough);
    let rows = takings(list, n as nat);
    let j = choose|i: int| 0 <= i < rows.len() && pays(v.game.cards, from, #[trigger] rows[i], demand);
    lemma_taken(list, n as nat);
    j
}

// Spec: PLAY-1, only legal moves are made.
// Why: the selected combination uses only lands held and fits the allowance.
pub proof fn lemma_land_first(s: State, held: ManaCost, from: Seq<Seq<Five<nat>>>, cost: ManaCost, used: Seq<nat>)
    requires
        s.priority is Some,
        !choosing(s),
    ensures
        land_first(held, view(s), from, cost, used) matches Some(m) ==> legal(s, m),
        fewest(view(s), from, due(held, view(s), cost)) is Some ==> {
            let lands = lands_needed(held, view(s), from, cost, used)->0;
            &&& lands.len() <= plays_left(mine(view(s)))
            &&& takings(playable_lands(view(s)), lands.len()).contains(lands)
            &&& pays(s.cards, from, lands, due(held, view(s), cost))
            &&& land_first(held, view(s), from, cost, used) is None ==> payable(
                from, due(held, view(s), cost))
        },
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    let list = playable_lands(v);
    let due = due(held, v, cost);
    if let Some(n) = fewest(v, from, due) {
        let all = takings(list, n as nat);
        let j = lemma_fewest_row(v, from, due);
        let keys = Seq::new(all.len(), |j: int| if pays(cards, from, all[j], due) {
            Some(seq![-(others(held, v, from, used, all[j]) as int)])
        } else {
            None
        });
        lemma_least_some(keys, j);
        lemma_least(keys);
        let chosen = all[least(keys)->0];
        lemma_taken(list, n as nat);
        assert(all.contains(chosen));
        if chosen.len() == 0 {
            assert(from + land_yields(cards, chosen) =~= from);
        } else {
            let c = chosen[0];
            assert(list.contains(c));
            assert(own_main(v.game, v.me));
            let runs = land_runs(v);
            let holds = |x: nat| is_land(cards, x) && copies_in(mine(v).hand, x) > 0;
            lemma_listed(runs, holds);
            let i = choose|i: int| 0 <= i < list.len() && list[i] == c;
            assert(holds(list[i]));
        }
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: a source found for mana can be tapped, and a completed payment covers
// the full cost without spending anything outside the pool.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_toward(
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
        !choosing(s),
        forall|spend: Five<nat>|
            pays_mana(s.player(s.actor()).pool, spend, cost) ==> legal(
                s,
                #[trigger] made(deed, spend),
            ),
    ensures
        legal(s, toward(held, view(s), cost, later, used, source, deed)),
{
    lemma_view(s);
    let v = view(s);
    let me = mine(v);
    let field = me.battlefield;
    let from = sources(v, source);
    let other = later.add(held);
    let aside = set_aside(from, me.pool, cost, other);
    let short = rest(cost, aside);
    lemma_land_first(s, held, from, cost.add(later), used);
    if land_first(held, v, from, cost.add(later), used) is None {
        if short.total() == 0 {
            lemma_aside(from, me.pool, cost, other);
            assert(legal(s, made(deed, aside)));
        } else {
            let k = wanted_colour(short, 0);
            let keys = mana_keys(v, from, cost, other, k);
            lemma_least(keys);
            if let Some(i) = least(keys) {
                let abilities = s.cards[field[i].card as int].abilities;
                let a = mana_ability(v, from, cost, other, k, i)->0;
                lemma_first(abilities.len(), |j: int| from[i].len() > 0 && taps_mana(abilities[j])
                    && fits_payment(from, me.pool, cost, other, k, i, added(abilities[j].effects)));
                assert(from[i].len() > 0);
                assert(gives(s.cards, field, i, seq![Part::Tap]));
                lemma_found(s, s.actor(), i);
                let parts = abilities[a].cost;
                assert(parts == seq![Part::Tap]);
                assert(parts.drop_last() =~= Seq::empty());
                reveal_with_fuel(mana_in, 2);
                assert(pays_mana(me.pool, no_mana(), mana_in(parts)));
            }
        }
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: if something holds, a first does.
pub proof fn lemma_first_some(n: nat, holds: spec_fn(int) -> bool, j: int)
    requires
        0 <= j < n,
        holds(j),
    ensures
        first(n, holds) is Some,
{
    let keys = Seq::new(
        n,
        |i: int|
            if holds(i) {
                Some(Seq::<int>::empty())
            } else {
                None
            },
    );
    lemma_least_some(keys, j);
}

// Spec: PLAY-1, only legal moves are made.
// Why: a key that is there is no later than the least.
pub proof fn lemma_least_some(keys: Seq<Option<Seq<int>>>, j: int)
    requires
        0 <= j < keys.len(),
        keys[j] is Some,
    ensures
        least(keys) is Some,
    decreases keys.len(),
{
    if j < keys.len() - 1 {
        lemma_least_some(keys.drop_last(), j);
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: what the walk chooses it takes from its queue.
proof fn lemma_walk(
    held: ManaCost,
    v: Sight,
    queue: Seq<nat>,
    chosen: Seq<nat>,
    holds: spec_fn(nat) -> bool,
)
    requires
        forall|i: int| 0 <= i < queue.len() ==> holds(#[trigger] queue[i]),
        forall|i: int| 0 <= i < chosen.len() ==> holds(#[trigger] chosen[i]),
    ensures
        forall|i: int|
            0 <= i < walk(held, v, queue, chosen).len() ==> holds(
                #[trigger] walk(held, v, queue, chosen)[i],
            ),
    decreases queue.len(),
{
    let out = walk(held, v, queue, chosen);
    if queue.len() == 0 {
        assert(out == chosen);
        assert forall|i: int| 0 <= i < out.len() implies holds(#[trigger] out[i]) by {
            assert(holds(chosen[i]));
        }
    } else {
        let rest = queue.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies holds(#[trigger] rest[i]) by {
            assert(rest[i] == queue[i + 1]);
        }
        assert(holds(queue[0]));
        let more = chosen.push(queue[0]);
        if counts(held, v, together(v.game.cards, more), None) {
            lemma_walk(held, v, rest, more, holds);
            assert(out == walk(held, v, rest, more));
        } else {
            lemma_walk(held, v, rest, chosen, holds);
            assert(out == walk(held, v, rest, chosen));
        }
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: a card is listed only as often as its run says.
proof fn lemma_listed(runs: Seq<(nat, nat)>, holds: spec_fn(nat) -> bool)
    requires
        forall|i: int| 0 <= i < runs.len() && (#[trigger] runs[i]).1 > 0 ==> holds(runs[i].0),
    ensures
        forall|i: int| 0 <= i < listing(runs).len() ==> holds(#[trigger] listing(runs)[i]),
    decreases runs.len(),
{
    if runs.len() > 0 {
        let front = runs.drop_last();
        assert forall|i: int| 0 <= i < front.len() && (#[trigger] front[i]).1 > 0 implies holds(
            front[i].0,
        ) by {
            assert(front[i] == runs[i]);
        }
        lemma_listed(front, holds);
        assert(runs.last() == runs[runs.len() - 1]);
        let (card, count) = runs.last();
        let tail = Seq::new(count, |i: int| card);
        assert(listing(runs) == listing(front) + tail);
        assert forall|i: int| 0 <= i < listing(runs).len() implies holds(
            #[trigger] listing(runs)[i],
        ) by {
            if i < listing(front).len() {
                assert(listing(runs)[i] == listing(front)[i]);
            } else {
                assert(listing(runs)[i] == card);
                assert(runs[runs.len() - 1].1 > 0);
            }
        }
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: the creatures chosen are creatures held.
pub proof fn lemma_planned(held: ManaCost, v: Sight)
    ensures
        plan(held, v).len() > 0 ==> {
            let c = plan(held, v)[0];
            &&& c < v.game.cards.len() && v.game.cards[c as int].kind is Creature
            &&& available(v, c) > 0
        },
{
    let cards = v.game.cards;
    let holds = |c: nat|
        c < cards.len() && cards[c as int].kind is Creature && available(v, c) > 0;
    lemma_ranked(cards);
    let order = Seq::new(cards.len(), |c: int| c as nat).sort_by(by_rank(cards));
    assert(order == ranked(cards));
    let runs = creature_runs(v, order);
    assert forall|i: int| 0 <= i < runs.len() && (#[trigger] runs[i]).1 > 0 implies holds(
        runs[i].0,
    ) by {
        assert(order[i] < cards.len());
    }
    lemma_listed(runs, holds);
    assert(candidates(v) == listing(runs));
    lemma_walk(
        held,
        v,
        candidates(v),
        Seq::empty(),
        holds,
    );
}

// Spec: PLAY-1, only legal moves are made.
// Why: an instant held may be cast at any time its target stands.
pub proof fn lemma_casting(
    s: State,
    held: ManaCost,
    c: int,
    later: ManaCost,
    target: Option<Target<nat>>,
)
    requires
        playable(s),
        s.priority is Some,
        !choosing(s),
        0 <= c < s.cards.len(),
        s.cards[c].kind is Instant,
        copies_in(s.player(s.actor()).hand, c as nat) > 0,
        target_fits(s, s.cards[c].effects, target),
    ensures
        legal(s, toward(held, view(s), cast_price(s, c, target), later, seq![c as nat], None, Use::Cast(c as nat, target))),
{
    lemma_view(s);
    lemma_toward(s, held, cast_price(s, c, target), later, seq![c as nat], None, Use::Cast(c as nat, target));
}

// Spec: PLAY-1, only legal moves are made.
// Why: an ability found usable can give its cost, and be paid for.
pub proof fn lemma_using(
    s: State,
    held: ManaCost,
    i: int,
    a: int,
    suits: spec_fn(int, Ability) -> bool,
    target: Target<nat>,
)
    requires
        playable(s),
        s.priority is Some,
        !choosing(s),
        0 <= i < s.player(s.actor()).battlefield.len(),
        s.player(s.actor()).battlefield[i].card < s.cards.len(),
        usable(held, view(s), i, suits) == Some(a),
        ({
            let es = s.cards[s.player(s.actor()).battlefield[i].card as int].abilities[a].effects;
            !mana_only(es) && legal_aim(s, s.actor(), es, target)
        }),
    ensures
        legal(s, using(held, view(s), i, a, target)),
{
    lemma_view(s);
    let v = view(s);
    let field = s.player(s.actor()).battlefield;
    let p = field[i];
    let abilities = s.cards[p.card as int].abilities;
    lemma_first(
        abilities.len(),
        |a: int|
            suits(i, abilities[a]) && gives(v.game.cards, field, i, abilities[a].cost) && counts(
                held,
                v,
                mana_in(abilities[a].cost),
                own_source(held, abilities[a].cost, i),
            ),
    );
    lemma_found(s, s.actor(), i);
    let cost = mana_in(abilities[a].cost);
    let deed = Use::Activate(p.number, a as nat, Some(target));
    assert forall|spend: Five<nat>| pays_mana(s.player(s.actor()).pool, spend, cost) implies legal(
        s,
        #[trigger] made(deed, spend),
    ) by {}
    lemma_toward(
        s,
        held,
        cost,
        ManaCost::zero(),
        Seq::empty(),
        own_source(held, abilities[a].cost, i),
        deed,
    );
}

// Spec: PLAY-1, only legal moves are made.
// Why: the creature an effect hits is a legal target of it.
pub proof fn lemma_victim(s: State, effects: Seq<Effect>, touch: bool)
    requires
        playable(s),
        victim(view(s), effects, touch) is Some,
    ensures
        ({
            let field = theirs(view(s)).battlefield;
            let t = creature_at(field, victim(view(s), effects, touch)->0);
            !mana_only(effects) && legal_aim(s, s.actor(), effects, t)
        }),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    let holds = |p: Permanent<nat>| hits(cards, effects, p, touch);
    lemma_picked(theirs(v).battlefield, holds, strongest_first(cards));
    lemma_hit(s, effects, victim(v, effects, touch)->0);
}

// Spec: PLAY-1, only legal moves are made.
// Why: a creature exposed to a list that destroys or damages is a legal target of it.
proof fn lemma_hit(s: State, effects: Seq<Effect>, i: int)
    requires
        playable(s),
        0 <= i < theirs(view(s)).battlefield.len(),
        exposed(view(s).game.cards, effects, theirs(view(s)).battlefield[i]),
        destroys(effects) || damage_total(effects) > 0,
    ensures
        !mana_only(effects),
        legal_aim(s, s.actor(), effects, creature_at(theirs(view(s)).battlefield, i)),
{
    lemma_view(s);
    lemma_found(s, s.actor().spec_other(), i);
    if destroys(effects) {
        let j = choose|j: int| 0 <= j < effects.len() && #[trigger] effects[j] is Destroy;
        assert(targeted(effects[j]));
    } else {
        lemma_damages(effects);
        let j = choose|j: int| 0 <= j < effects.len() && #[trigger] effects[j] is Damage;
        assert(targeted(effects[j]));
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: a list that does damage has an effect that is damage.
proof fn lemma_damages(effects: Seq<Effect>)
    requires
        damage_total(effects) > 0,
    ensures
        has_damage(effects),
    decreases effects.len(),
{
    let n = effects.len() - 1;
    if effects.last() is Damage {
        assert(effects[n] is Damage);
    } else {
        lemma_damages(effects.drop_last());
        let j = choose|j: int|
            0 <= j < effects.drop_last().len() && #[trigger] effects.drop_last()[j] is Damage;
        assert(effects[j] is Damage);
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: the opponent is a legal target of a list that damages, since a list that
// names one target then has no effect wanting a creature.
pub proof fn lemma_face(s: State, effects: Seq<Effect>)
    ensures
        damage_total(effects) > 0 && !two_targets(effects) ==> !mana_only(effects) && legal_aim(
            s,
            s.actor(),
            effects,
            Target::Player(s.actor().spec_other()),
        ),
{
    if damage_total(effects) > 0 && !two_targets(effects) {
        lemma_damages(effects);
        let d = choose|j: int| 0 <= j < effects.len() && #[trigger] effects[j] is Damage;
        assert(targeted(effects[d]));
        assert forall|j: int| 0 <= j < effects.len() && targeted(#[trigger] effects[j]) implies
            effects[j] is Damage by {
            if !(effects[j] is Damage) {
                assert(has_creature_effect(effects));
            }
        }
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: what a pump list is aimed at is a legal target of it.
pub proof fn lemma_pumped(s: State, effects: Seq<Effect>)
    requires
        playable(s),
        boosts(effects),
        !boosts_and_destroys(effects),
        pumped(view(s)) is Some,
    ensures
        !mana_only(effects),
        legal_aim(s, s.actor(), effects, pumped(view(s))->0),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    let b = choose|j: int|
        0 <= j < effects.len() && (#[trigger] effects[j] is Pump || effects[j] is Grant);
    assert(targeted(effects[b]));
    let field = mine(v).battlefield;
    let holds = |p: Permanent<nat>|
        is_creature(cards, p) && if v.game.active == v.me {
            p.combat is Attacking
        } else {
            p.combat is Blocking
        };
    lemma_picked(field, holds, by_card());
    let i = fighter(v)->0;
    lemma_found(s, s.actor(), i);
    lemma_parts(s);
    lemma_on_one_side(s, field[i].number, s.actor());
}

// Spec: PLAY-1, only legal moves are made.
// Why: what is picked holds.
pub proof fn lemma_picked(
    field: Seq<Permanent<nat>>,
    holds: spec_fn(Permanent<nat>) -> bool,
    key: spec_fn(Permanent<nat>) -> Seq<int>,
)
    ensures
        pick(field, holds, key) matches Some(i) ==> 0 <= i < field.len() && holds(field[i]),
{
    lemma_least(
        Seq::new(
            field.len(),
            |i: int|
                if holds(field[i]) {
                    Some(key(field[i]))
                } else {
                    None
                },
        ),
    );
}

// Spec: PLAY-1, only legal moves are made.
// Why: the prey of a card is a legal target of it.
pub proof fn lemma_prey(s: State, held: ManaCost, c: int)
    requires
        playable(s),
        prey(held, view(s), c) is Some,
    ensures
        ({
            let v = view(s);
            let t = creature_at(theirs(v).battlefield, prey(held, v, c)->0);
            &&& !mana_only(s.cards[c].effects)
            &&& legal_aim(s, s.actor(), s.cards[c].effects, t)
            &&& counts(held, v, cast_price(s, c, Some(t)), None)
        }),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    let effects = cards[c].effects;
    let field = theirs(v).battlefield;
    let holds = |p: Permanent<nat>| hits(cards, effects, p, false)
        && counts(held, v, cast_price(v.game, c, Some(Target::Creature(p.number))), None);
    lemma_picked(field, holds, strongest_first(cards));
    lemma_hit(s, effects, prey(held, v, c)->0);
}

// Spec: PLAY-1, only legal moves are made.
// Why: each way of finishing is a damage to the opponent that can be paid.
proof fn lemma_finish(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        !choosing(s),
    ensures
        finish(held, view(s)) matches Some(m) ==> legal(s, m),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    let life = theirs(v).life;
    let kills = |es: Seq<Effect>| damage_total(es) > 0 && damage_total(es) >= life;
    let face = Target::<nat>::Player(v.me.spec_other());
    lemma_instant(held, v, Wish::Kills);
    match instant(held, v, Wish::Kills) {
        Some(c) => {
            lemma_face(s, cards[c].effects);
            lemma_casting(s, held, c, ManaCost::zero(), Some(face));
        },
        None => {
            let suits = |_: int, a: Ability| kills(a.effects);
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
                let a = usable(held, v, i, suits)->0;
                lemma_usable(held, v, i, suits);
                lemma_face(s, v.game.cards[field[i].card as int].abilities[a].effects);
                lemma_using(s, held, i, a, suits, face);
            }
        },
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: an ability found is one of the card's, and serves.
pub proof fn lemma_usable(held: ManaCost, v: Sight, i: int, suits: spec_fn(int, Ability) -> bool)
    ensures
        usable(held, v, i, suits) matches Some(a) ==> {
            let abilities = v.game.cards[mine(v).battlefield[i].card as int].abilities;
            0 <= a < abilities.len() && suits(i, abilities[a])
        },
{
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    let abilities = cards[field[i].card as int].abilities;
    lemma_first(
        abilities.len(),
        |a: int|
            suits(i, abilities[a]) && gives(cards, field, i, abilities[a].cost) && counts(
                held,
                v,
                mana_in(abilities[a].cost),
                own_source(held, abilities[a].cost, i),
            ),
    );
}

// Spec: PLAY-1, only legal moves are made.
// Why: each way of removing a creature targets one that can be hit.
proof fn lemma_remove(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        !choosing(s),
    ensures
        remove(held, view(s)) matches Some(m) ==> legal(s, m),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    lemma_instant(held, v, Wish::Removes);
    match instant(held, v, Wish::Removes) {
        Some(c) => {
            lemma_prey(s, held, c);
            lemma_casting(
                s,
                held,
                c,
                ManaCost::zero(),
                Some(creature_at(theirs(v).battlefield, prey(held, v, c)->0)),
            );
        },
        None => {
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
                let effect = cards[field[i].card as int].abilities[a].effects;
                lemma_usable(held, v, i, suits);
                lemma_victim(s, effect, deadly(v, i));
                lemma_using(
                    s,
                    held,
                    i,
                    a,
                    suits,
                    creature_at(theirs(v).battlefield, victim(v, effect, deadly(v, i))->0),
                );
            }
        },
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: the land found is a land held.
proof fn lemma_best_land(v: Sight, upto: nat)
    requires upto <= v.game.cards.len(),
    ensures
        best_land(v, upto) matches Some(c) ==> is_land(v.game.cards, c) && copies_in(
            mine(v).hand,
            c,
        ) > 0,
    decreases upto,
{
    if upto > 0 {
        lemma_best_land(v, (upto - 1) as nat);
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: the plan's first creature is held and its payment is legal.
pub proof fn lemma_legal_choice_for_creatures(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        !choosing(s),
    ensures
        creatures(held, view(s)) matches Some(m) ==> legal(s, m),
{
    lemma_view(s);
    let v = view(s);
    let cards = s.cards;
    assert(creatures(held, v) matches Some(m) ==> legal(s, m)) by {
        lemma_planned(held, v);
        if creatures(held, v) is Some {
            let chosen = plan(held, v);
            let card = chosen[0];
            let cost = cards[card as int].cost;
            let deed = Use::Cast(card, None);
            assert forall|spend: Five<nat>|
                pays_mana(s.player(s.actor()).pool, spend, cost) implies legal(
                s,
                #[trigger] made(deed, spend),
            ) by {}
            lemma_toward(s, held, cost, together(cards, chosen.drop_first()), chosen, None, deed);
        }
    }
}

// Spec: PLAY-1, HOLD-1.1
// Why: the three instant-only steps all use the same payment and target checks.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_instant_choices(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        !choosing(s),
    ensures
        ritual(held, view(s)) matches Some(m) ==> legal(s, m) && keeps(s, held, m),
        pump(held, view(s)) matches Some(m) ==> legal(s, m) && keeps(s, held, m),
        burn(held, view(s)) matches Some(m) ==> legal(s, m) && keeps(s, held, m),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    assert(ritual(held, v) matches Some(m) ==> legal(s, m) && keeps(s, held, m)) by {
        if ritual(held, v) is Some {
            let brought = |c: int| brings(held, v, c);
            lemma_first(cards.len(), brought);
            let c = first(cards.len(), brought)->0;
            let effects = cards[c].effects;
            let mana = added(effects);
            let target = ritual_target(held, v, c)->0;
            lemma_aimed(s, held, c);
            let price = cast_price(s, c, target);
            let order = candidates(v);
            lemma_first(order.len(), |i: int| unlocks(held, v, price, mana, i));
            let creature = order[unlocked(held, v, price, mana)->0];
            lemma_paid_ritual(s, held, c, rest(cards[creature as int].cost, mana), target);
        }
    }
    assert(pump(held, v) matches Some(m) ==> legal(s, m) && keeps(s, held, m)) by {
        lemma_instant(held, v, Wish::Pumps);
        if pump(held, v) is Some {
            let c = instant(held, v, Wish::Pumps)->0;
            lemma_pumped(s, cards[c].effects);
            lemma_paid_instant(s, held, c, pumped(v));
        }
    }
    assert(burn(held, v) matches Some(m) ==> legal(s, m) && keeps(s, held, m)) by {
        lemma_instant(held, v, Wish::Damages);
        if burn(held, v) is Some {
            let c = instant(held, v, Wish::Damages)->0;
            let effect = cards[c].effects;
            if prey(held, v, c) is Some {
                lemma_prey(s, held, c);
                lemma_paid_instant(
                    s,
                    held,
                    c,
                    Some(creature_at(theirs(v).battlefield, prey(held, v, c)->0)),
                );
            } else {
                lemma_face(s, effect);
                lemma_paid_instant(s, held, c, Some(Target::Player(v.me.spec_other())));
            }
        }
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: what a mana spell is cast at is a legal target, and it then serves.
proof fn lemma_aimed(s: State, held: ManaCost, c: int)
    requires
        playable(s),
        0 <= c < s.cards.len(),
        adds_mana(s.cards[c].effects),
        !two_targets(s.cards[c].effects),
        ritual_target(held, view(s), c) is Some,
    ensures
        ({
            let target = ritual_target(held, view(s), c)->0;
            &&& target_fits(s, s.cards[c].effects, target)
            &&& works(held, view(s), c, target)
        }),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    let effects = cards[c].effects;
    if mana_only(effects) {
    } else if destroys(effects) || damage_total(effects) > 0 {
        let field = theirs(v).battlefield;
        let holds = |p: Permanent<nat>| hits(cards, effects, p, false)
            && works(held, v, c, Some(Target::Creature(p.number)));
        lemma_picked(field, holds, strongest_first(cards));
        if let Some(i) = pick(field, holds, strongest_first(cards)) {
            lemma_hit(s, effects, i);
        } else {
            lemma_face(s, effects);
            let open = |p: Permanent<nat>| exposed(cards, effects, p)
                && works(held, v, c, Some(Target::Creature(p.number)));
            lemma_picked(field, open, strongest_first(cards));
            if let Some(i) = pick(field, open, strongest_first(cards)) {
                lemma_hit(s, effects, i);
            }
        }
    } else {
        let field = mine(v).battlefield;
        let holds = |p: Permanent<nat>| is_creature(cards, p);
        lemma_picked(field, holds, by_card());
        let i = pick(field, holds, by_card())->0;
        lemma_found(s, s.actor(), i);
        lemma_parts(s);
        lemma_on_one_side(s, field[i].number, s.actor());
        let j = choose|j: int| 0 <= j < effects.len() && targeted(#[trigger] effects[j]);
        assert(targeted(effects[j]));
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: each thing done with priority is checked as the rules ask.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_priority(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
        !choosing(s),
    ensures
        legal(s, with_priority(held, view(s))),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    assert(legal(s, Move::Pass));
    lemma_finish(s, held);
    assert(ready_pump(held, v) matches Some(m) ==> legal(s, m)) by {
        if let Some(c) = instant(held, v, Wish::Prepare) {
            lemma_land_first(s, held, sources(v, None), cards[c].cost, seq![c as nat]);
        }
    }
    lemma_remove(s, held);
    assert(land(v) matches Some(m) ==> legal(s, m)) by {
        lemma_best_land(v, cards.len());
    }
    lemma_legal_choice_for_creatures(s, held);
    lemma_instant_choices(s, held);
}

// Spec: KEY-1.11, PLAY-1
// Why: if Done would leave a dependent creature alone, pick a distinct
// participant, including another blocker for an already blocked attacker.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_finish_pair(s: State)
    requires
        playable(s),
        s.priority is None,
        s.phase is DeclareAttackers || s.phase is DeclareBlockers,
    ensures
        legal(s, paired(view(s), Move::Done)),
{
    lemma_view(s);
    let v = view(s);
    let field = mine(v).battlefield;
    let attackers = s.player(s.active).battlefield;
    let declared = |i: int| !(field[i].combat is Idle);
    lemma_first(field.len(), declared);
    if !declaration_complete(s, field) {
        let i = choose|i: int| 0 <= i < field.len() && #[trigger] solo(s.cards, field, i)
            && partner_available(s, field, i);
        lemma_first_some(field.len(), declared, i);
        let a = first(field.len(), declared)->0;
        if a != i {
            assert(in_combat(field, i));
        }
        assert(a == i);
        let eligible = |j: int| j != i && can_join(v.game, field[j]);
        let witness = choose|j: int| 0 <= j < field.len() && j != i && can_join(s, #[trigger] field[j]);
        lemma_first_some(field.len(), eligible, witness);
        lemma_first(field.len(), eligible);
        let j = first(field.len(), eligible)->0;
        lemma_found(s, s.actor(), j);
        assert(in_combat(field, j));
        if s.phase is DeclareBlockers {
            let holds = |k: int| can_intercept(v.game.cards, field[j], attackers[k]);
            assert(can_join(v.game, field[j]));
            let target = choose|k: int| 0 <= k < attackers.len() &&
                can_intercept(v.game.cards, field[j], #[trigger] attackers[k]);
            lemma_first_some(attackers.len(), holds, target);
            lemma_first(attackers.len(), holds);
            lemma_found(s, s.active, first(attackers.len(), holds)->0);
        }
    } else if let Some(i) = first(field.len(), declared) {
        if solo(s.cards, field, i) {
            assert(!partner_available(s, field, i));
            let eligible = |j: int| j != i && can_join(v.game, field[j]);
            lemma_first(field.len(), eligible);
            if let Some(j) = first(field.len(), eligible) {
                assert(partner_available(s, field, i));
            }
        }
    }
}

/// A block of an attacker by an untapped creature that can block it.
pub open spec fn sound_block(
    cards: Seq<Face>,
    attackers: Seq<Permanent<nat>>,
    field: Seq<Permanent<nat>>,
    pair: (Permanent<nat>, Permanent<nat>),
) -> bool {
    &&& field.contains(pair.0) && attackers.contains(pair.1)
    &&& is_creature(cards, pair.0) && !pair.0.tapped
    &&& pair.1.combat is Attacking
    &&& !cards[pair.1.card as int].keywords.flying || intercepts(cards, pair.0)
}

pub open spec fn sound_blocks(
    cards: Seq<Face>,
    attackers: Seq<Permanent<nat>>,
    field: Seq<Permanent<nat>>,
    plan: Seq<(Permanent<nat>, Permanent<nat>)>,
) -> bool {
    forall|x: int| 0 <= x < plan.len() ==> sound_block(cards, attackers, field, #[trigger] plan[x])
}

// Spec: PLAY-1, only legal moves are made.
// Why: every block paired is one the rules allow.
proof fn lemma_pairing(
    cards: Seq<Face>,
    attackers: Seq<Permanent<nat>>,
    field: Seq<Permanent<nat>>,
    alone_ok: bool,
    n: nat,
)
    ensures
        sound_blocks(cards, attackers, field, pairing(cards, attackers, field, alone_ok, n).1),
    decreases n,
{
    if n > 0 {
        lemma_pairing(cards, attackers, field, alone_ok, (n - 1) as nat);
        let (seen, pairs) = pairing(cards, attackers, field, alone_ok, (n - 1) as nat);
        let waits = awaiting(cards, seen);
        lemma_picked(attackers, waits, by_hurt(cards));
        if let Some(a) = pick(attackers, waits, by_hurt(cards)) {
            let free = open_blocker(cards, attackers[a], pairs, alone_ok);
            lemma_picked(field, free, by_reach(cards));
            if let Some(b) = pick(field, free, by_reach(cards)) {
                assert(field.contains(field[b]) && attackers.contains(attackers[a]));
                assert(sound_block(cards, attackers, field, (field[b], attackers[a])));
            }
        }
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: so is every block planned.
proof fn lemma_block_plan(v: Sight)
    ensures
        sound_blocks(v.game.cards, theirs(v).battlefield, mine(v).battlefield, block_plan(v)),
{
    let cards = v.game.cards;
    let attackers = theirs(v).battlefield;
    let field = mine(v).battlefield;
    lemma_pairing(cards, attackers, field, true, attackers.len());
    lemma_pairing(cards, attackers, field, false, attackers.len());
    let twice = |p: Permanent<nat>| is_creature(cards, p) && p.combat is Attacking
        && two_on(cards, p, field).len() > 0;
    lemma_picked(attackers, twice, by_hurt(cards));
    if let Some(a) = pick(attackers, twice, by_hurt(cards)) {
        let attacker = attackers[a];
        assert(attackers.contains(attacker));
        let free = open_blocker(cards, attacker, Seq::empty(), true);
        lemma_picked(field, free, by_reach(cards));
        let b = pick(field, free, by_reach(cards))->0;
        let one = seq![(field[b], attacker)];
        let next = open_blocker(cards, attacker, one, true);
        lemma_picked(field, next, by_reach(cards));
        let c = pick(field, next, by_reach(cards))->0;
        assert(field.contains(field[b]) && field.contains(field[c]));
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: declarations, division and discards are chosen among what the rules
// allow, and one is there whenever one is owed.
proof fn lemma_declared(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is None,
    ensures
        legal(s, choice(held, view(s))),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    let side = s.actor();
    match s.phase {
        Phase::DeclareAttackers => {
            lemma_finish_pair(s);
            let may = |i: int| may_attack(cards, field[i]);
            lemma_first(field.len(), may);
            if let Some(i) = first(field.len(), may) {
                lemma_found(s, side, i);
                if !supported(v.game, field, i) {
                    assert(declaration_complete(s, field));
                }
            }
        },
        Phase::DeclareBlockers => {
            lemma_finish_pair(s);
            let attackers = theirs(v).battlefield;
            let plan = block_plan(v);
            let idle = |i: int| plan[i].0.combat is Idle;
            lemma_block_plan(v);
            lemma_first(plan.len(), idle);
            if let Some(x) = first(plan.len(), idle) {
                assert(sound_block(cards, attackers, field, plan[x]));
                let b = choose|b: int| 0 <= b < field.len() && #[trigger] field[b] == plan[x].0;
                let a = choose|a: int| 0 <= a < attackers.len() && #[trigger] attackers[a] == plan[x].1;
                lemma_found(s, side, b);
                lemma_found(s, s.active, a);
                if !supported(v.game, field, b) {
                    assert(declaration_complete(s, field));
                }
            }
        },
        Phase::EarlyDamage | Phase::CombatDamage => {
            let other = theirs(v).battlefield;
            let waits = |i: int| needs_point(v.game, other[i]);
            lemma_first(other.len(), waits);
            if let Some(i) = first(other.len(), waits) {
                lemma_found(s, side.spec_other(), i);
            } else {
                assert forall|i: int| 0 <= i < other.len() implies
                    !needs_point(s, #[trigger] other[i]) by {
                    if waits(i) {
                        lemma_first_some(other.len(), waits, i);
                    }
                }
            }
        },
        Phase::Cleanup => {
            let hand = mine(v).hand;
            let keys = Seq::new(
                hand.len(),
                |i: int|
                    match hand[i] {
                        HandCard::Known(c) => Some(seq![-(c as int)]),
                        HandCard::Unknown => None,
                    },
            );
            assert(cards_known(s.cards.len(), s.player(side)));
            assert(hand[0] matches HandCard::Known(_));
            lemma_least_some(keys, 0);
            lemma_least(keys);
            let i = least(keys)->0;
            let card = hand[i]->0;
            assert(hand.contains(HandCard::Known(card)));
            broadcast use group_to_multiset_ensures;

            assert(hand.to_multiset().count(HandCard::Known(card)) > 0);
        },
        _ => {},
    }
}

// Spec: PLAY-1, KEY-1.10
// Why: the legend chosen is one the rules let the player keep.
proof fn lemma_kept_legend(s: State)
    requires
        playable(s),
        choosing(s),
    ensures
        legal(s, kept_legend(view(s))),
{
    lemma_view(s);
    let v = view(s);
    let field = mine(v).battlefield;
    assert(field == s.player(s.actor()).battlefield);
    let keys = Seq::new(
        field.len(),
        |i: int|
            if shares(v.game.cards, field, i) {
                Some(seq![if field[i].tapped { 1int } else { 0 }, -(field[i].number as int)])
            } else {
                None
            },
    );
    lemma_least(keys);
    let shared = choose|i: int| #[trigger] shares(s.cards, field, i);
    assert(keys[shared] is Some);
    let i = least(keys)->0;
    assert(keys[i] is Some);
    assert(shares(s.cards, field, i));
    lemma_found(s, s.actor(), i);
}

// Spec: PLAY-1, only legal moves are made.
// Why: whatever state shows this sight, the move picked is legal in it.
pub proof fn lemma_legal_choice(held: ManaCost, s: State)
    requires
        playable(s),
    ensures
        legal(s, choice(held, view(s))),
{
    lemma_view(s);
    if choosing(s) {
        lemma_kept_legend(s);
    } else if s.priority is Some {
        lemma_priority(s, held);
    } else {
        lemma_declared(s, held);
    }
}

} // verus!
