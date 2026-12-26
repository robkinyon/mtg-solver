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
use crate::invariants::*;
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
// Why: a source found for mana can be tapped, and once enough is made the use
// is paid for.
pub proof fn lemma_toward(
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
        forall|spend: Five<nat>|
            pays_mana(s.player(s.actor()).pool, spend, cost) ==> legal(
                s,
                #[trigger] made(deed, spend),
            ),
    ensures
        legal(s, toward(held, view(s), cost, later, source, deed)),
{
    lemma_view(s);
    let v = view(s);
    let cards = s.cards;
    let me = s.player(s.actor());
    let pool = me.pool;
    let field = me.battlefield;
    let left = rest(cost, pool);
    if left.total() == 0 {
        lemma_spending(pool, cost);
        assert(toward(held, v, cost, later, source, deed) == made(deed, spending(pool, cost)));
    } else {
        let lands = lands_for(v, source);
        let after = less(left.add(later).add(held), wanted_colour(left, 0));
        let serving = |c: int| serves(colours_of(cards), lands, wanted_colour(left, 0), after, c);
        if first(cards.len(), serving) is Some {
            lemma_served(s, held, cost, later, source, deed);
        }
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: a land that serves has an untapped one, other than the source, with an
// ability that makes the mana wanted.
pub proof fn lemma_served(
    s: State,
    held: ManaCost,
    cost: ManaCost,
    later: ManaCost,
    source: Option<int>,
    deed: Use,
) -> (found: (int, int, int))
    requires
        playable(s),
        s.priority is Some,
        rest(cost, s.player(s.actor()).pool).total() > 0,
        ({
            let left = rest(cost, s.player(s.actor()).pool);
            let k = wanted_colour(left, 0);
            let after = less(left.add(later).add(held), k);
            first(
                s.cards.len(),
                |c: int| serves(colours_of(s.cards), lands_for(view(s), source), k, after, c),
            ) is Some
        }),
    ensures
        ({
            let (c, i, ability) = found;
            let left = rest(cost, s.player(s.actor()).pool);
            let k = wanted_colour(left, 0);
            let after = less(left.add(later).add(held), k);
            let field = s.player(s.actor()).battlefield;
            let m = toward(held, view(s), cost, later, source, deed);
            &&& 0 <= c < s.cards.len()
            &&& serves(colours_of(s.cards), lands_for(view(s), source), k, after, c)
            &&& 0 <= i < field.len() && !field[i].tapped && field[i].card == c && source != Some(i)
            &&& find(field, field[i].number) == i
            &&& 0 <= ability < s.cards[c].abilities.len()
            &&& s.cards[c].abilities[ability].cost == seq![Part::Tap]
            &&& s.cards[c].abilities[ability].effect is AddMana
            &&& m == Move::Activate(field[i].number, ability as nat, no_mana(), None)
            &&& legal(s, m)
        }),
{
    lemma_view(s);
    let v = view(s);
    let cards = s.cards;
    let me = s.player(s.actor());
    let pool = me.pool;
    let field = me.battlefield;
    let left = rest(cost, pool);
    let k = wanted_colour(left, 0);
    let lands = lands_for(v, source);
    let after = less(left.add(later).add(held), k);
    let serving = |c: int| serves(colours_of(cards), lands, k, after, c);
    lemma_first(cards.len(), serving);
    let c = first(cards.len(), serving)->0;
    let colour = match k {
        Some(k) => k,
        None => first_made(makes(cards[c]), 0),
    };
    assert(colours_of(cards)[c] == makes(cards[c]));
    assert(lands[c] > 0);
    let used = match source {
        Some(i) => field.update(i, Permanent { tapped: true, ..field[i] }),
        None => field,
    };
    assert(lands == untapped_lands(cards, used));
    assert(cards[c].kind is Land && meets(makes(cards[c]), any_colour()));
    assert(mana_ability(cards[c], colour) is Some) by {
        if k is Some {
            lemma_wanted(left, 0);
            assert(makes(cards[c]).at(colour));
        } else {
            let m = makes(cards[c]);
            assert(m.at(0) || m.at(1) || m.at(2) || m.at(3) || m.at(4));
            reveal_with_fuel(first_made, 6);
            assert(m.at(colour));
        }
    }
    assert(0 <= colour < 5) by {
        if k is Some {
            lemma_wanted(left, 0);
        } else {
            reveal_with_fuel(first_made, 6);
        }
    }
    // An untapped one of the card is there, other than the source.
    let kept = used.filter(untapped_card(c));
    assert(kept.len() > 0);
    used.lemma_filter_pred(untapped_card(c), 0);
    used.lemma_filter_contains_rev(untapped_card(c), kept[0]);
    let j = choose|j: int| 0 <= j < used.len() && used[j] == kept[0];
    let free = |i: int| !field[i].tapped && field[i].card == c && source != Some(i);
    assert(free(j));
    lemma_first_some(field.len(), free, j);
    lemma_first(field.len(), free);
    let i = first(field.len(), free)->0;
    let number = field[i].number;
    lemma_found(s, s.actor(), i);
    let ability = mana_ability(cards[c], colour)->0;
    let taps = |a: int|
        cards[c].abilities[a].cost == seq![Part::Tap] && (
        cards[c].abilities[a].effect matches Effect::AddMana(m) && m.at(colour) > 0);
    lemma_first(cards[c].abilities.len(), taps);
    let cost_of = cards[c].abilities[ability].cost;
    assert(cost_of == seq![Part::Tap]);
    assert(cost_of.drop_last() =~= Seq::<Part>::empty());
    reveal_with_fuel(taps_in, 3);
    reveal_with_fuel(sacrifices_in, 3);
    reveal_with_fuel(mana_in, 3);
    assert(taps_in(cost_of) == 1 && sacrifices_in(cost_of) == 0);
    assert(mana_in(cost_of) == ManaCost::zero());
    assert(pays_mana(pool, no_mana(), ManaCost::zero()));
    (c, i, ability)
}

// Spec: PLAY-1, only legal moves are made.
// Why: a colour wanted is one of the five.
proof fn lemma_wanted(cost: ManaCost, k: int)
    requires
        0 <= k,
    ensures
        wanted_colour(cost, k) matches Some(c) ==> k <= c < 5,
    decreases 5 - k,
{
    if k < 5 && cost.pips.at(k) == 0 {
        lemma_wanted(cost, k + 1);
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
proof fn lemma_least_some(keys: Seq<Option<Seq<int>>>, j: int)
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
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    held: ManaCost,
    queue: Seq<nat>,
    chosen: Seq<nat>,
    holds: spec_fn(nat) -> bool,
)
    requires
        forall|i: int| 0 <= i < queue.len() ==> holds(#[trigger] queue[i]),
        forall|i: int| 0 <= i < chosen.len() ==> holds(#[trigger] chosen[i]),
    ensures
        forall|i: int|
            0 <= i < walk(cards, lands, pool, held, queue, chosen).len() ==> holds(
                #[trigger] walk(cards, lands, pool, held, queue, chosen)[i],
            ),
    decreases queue.len(),
{
    let out = walk(cards, lands, pool, held, queue, chosen);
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
        if payable(colours_of(cards), lands, needed(cards, pool, more).add(held)) {
            lemma_walk(cards, lands, pool, held, rest, more, holds);
            assert(out == walk(cards, lands, pool, held, rest, more));
        } else {
            lemma_walk(cards, lands, pool, held, rest, chosen, holds);
            assert(out == walk(cards, lands, pool, held, rest, chosen));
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
            &&& copies_in(mine(v).hand, c) > 0
        },
{
    let cards = v.game.cards;
    let holds = |c: nat|
        c < cards.len() && cards[c as int].kind is Creature && copies_in(mine(v).hand, c) > 0;
    lemma_ranked(cards);
    let order = Seq::new(cards.len(), |c: int| c as nat).sort_by(by_rank(cards));
    assert(order == ranked(cards));
    let runs = order.map_values(
        |c: nat|
            (
                c,
                if cards[c as int].kind is Creature {
                    copies_in(mine(v).hand, c)
                } else {
                    0
                },
            ),
    );
    assert forall|i: int| 0 <= i < runs.len() && (#[trigger] runs[i]).1 > 0 implies holds(
        runs[i].0,
    ) by {
        assert(order[i] < cards.len());
    }
    lemma_listed(runs, holds);
    assert(candidates(cards, mine(v).hand) == listing(runs));
    lemma_walk(
        cards,
        untapped_lands(cards, mine(v).battlefield),
        mine(v).pool,
        held,
        candidates(cards, mine(v).hand),
        Seq::empty(),
        holds,
    );
}

// Spec: PLAY-1, only legal moves are made.
// Why: an instant held may be cast at any time its target stands.
proof fn lemma_casting(s: State, held: ManaCost, c: int, target: Option<Target<nat>>)
    requires
        playable(s),
        s.priority is Some,
        0 <= c < s.cards.len(),
        s.cards[c].kind is Instant,
        s.cards[c].effect is Some,
        copies_in(s.player(s.actor()).hand, c as nat) > 0,
        target_fits(s, s.cards[c].effect->0, target),
    ensures
        legal(s, casting(held, view(s), c, target)),
{
    lemma_view(s);
    lemma_toward(s, held, s.cards[c].cost, ManaCost::zero(), None, Use::Cast(c as nat, target));
}

// Spec: PLAY-1, only legal moves are made.
// Why: an ability found usable can give its cost, and be paid for.
proof fn lemma_using(
    s: State,
    held: ManaCost,
    i: int,
    a: int,
    suits: spec_fn(Ability) -> bool,
    target: Target<nat>,
)
    requires
        playable(s),
        s.priority is Some,
        0 <= i < s.player(s.actor()).battlefield.len(),
        s.player(s.actor()).battlefield[i].card < s.cards.len(),
        usable(held, view(s), i, suits) == Some(a),
        ({
            let e = s.cards[s.player(s.actor()).battlefield[i].card as int].abilities[a].effect;
            !(e is AddMana) && legal_target(s, e, target)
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
            suits(abilities[a]) && gives(v.game.cards, field, i, abilities[a].cost) && can_pay(
                held,
                v,
                mana_in(abilities[a].cost),
                Some(i),
            ),
    );
    lemma_found(s, s.actor(), i);
    let cost = mana_in(abilities[a].cost);
    let deed = Use::Activate(p.number, a as nat, Some(target));
    assert forall|spend: Five<nat>| pays_mana(s.player(s.actor()).pool, spend, cost) implies legal(
        s,
        #[trigger] made(deed, spend),
    ) by {}
    lemma_toward(s, held, cost, ManaCost::zero(), Some(i), deed);
}

// Spec: PLAY-1, only legal moves are made.
// Why: the creature an effect hits is a legal target of it.
pub proof fn lemma_victim(s: State, effect: Effect)
    requires
        playable(s),
        victim(view(s), effect) is Some,
    ensures
        ({
            let field = theirs(view(s)).battlefield;
            let t = creature_at(field, victim(view(s), effect)->0);
            !(effect is AddMana) && legal_target(s, effect, t)
        }),
{
    lemma_view(s);
    let v = view(s);
    let field = theirs(v).battlefield;
    let cards = v.game.cards;
    let holds = |p: Permanent<nat>| hits(cards, effect, p);
    lemma_picked(field, holds, strongest_first(cards));
    let i = victim(v, effect)->0;
    lemma_found(s, s.actor().spec_other(), i);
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
// Why: each way of finishing is a damage to the opponent that can be paid.
proof fn lemma_finish(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
    ensures
        finish(held, view(s)) matches Some(m) ==> legal(s, m),
{
    lemma_view(s);
    let v = view(s);
    let life = theirs(v).life;
    let kills = |e: Effect| e matches Effect::Damage(n) && n >= life;
    let face = Target::<nat>::Player(v.me.spec_other());
    lemma_instant(held, v, kills);
    match instant(held, v, kills) {
        Some(c) => {
            lemma_casting(s, held, c, Some(face));
        },
        None => {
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
                let a = usable(held, v, i, suits)->0;
                lemma_usable(held, v, i, suits);
                lemma_using(s, held, i, a, suits, face);
            }
        },
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: an ability found is one of the card's, and serves.
pub proof fn lemma_usable(held: ManaCost, v: Sight, i: int, suits: spec_fn(Ability) -> bool)
    ensures
        usable(held, v, i, suits) matches Some(a) ==> {
            let abilities = v.game.cards[mine(v).battlefield[i].card as int].abilities;
            0 <= a < abilities.len() && suits(abilities[a])
        },
{
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    let abilities = cards[field[i].card as int].abilities;
    lemma_first(
        abilities.len(),
        |a: int|
            suits(abilities[a]) && gives(cards, field, i, abilities[a].cost) && can_pay(
                held,
                v,
                mana_in(abilities[a].cost),
                Some(i),
            ),
    );
}

// Spec: PLAY-1, only legal moves are made.
// Why: each way of removing a creature targets one that can be hit.
proof fn lemma_remove(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
    ensures
        remove(held, view(s)) matches Some(m) ==> legal(s, m),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    let wished = |e: Effect| victim(v, e) is Some;
    lemma_instant(held, v, wished);
    match instant(held, v, wished) {
        Some(c) => {
            let effect = cards[c].effect->0;
            lemma_victim(s, effect);
            lemma_casting(
                s,
                held,
                c,
                Some(creature_at(theirs(v).battlefield, victim(v, effect)->0)),
            );
        },
        None => {
            let suits = |a: Ability|
                a.cost.contains(Part::Sacrifice) && a.effect is Damage && victim(v, a.effect)
                    is Some;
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
                lemma_victim(s, effect);
                lemma_using(
                    s,
                    held,
                    i,
                    a,
                    suits,
                    creature_at(theirs(v).battlefield, victim(v, effect)->0),
                );
            }
        },
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: the land found is a land held.
proof fn lemma_best_land(v: Sight, upto: nat)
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
// Why: each thing done with priority is checked as the rules ask.
proof fn lemma_priority(s: State, held: ManaCost)
    requires
        playable(s),
        s.priority is Some,
    ensures
        legal(s, with_priority(held, view(s))),
{
    lemma_view(s);
    let v = view(s);
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    assert(legal(s, Move::Pass));
    lemma_finish(s, held);
    lemma_remove(s, held);
    assert(land(v) matches Some(m) ==> legal(s, m)) by {
        lemma_best_land(v, cards.len());
    }
    assert(pump(held, v) matches Some(m) ==> legal(s, m)) by {
        let pumps = |e: Effect| e is Pump;
        let holds = |p: Permanent<nat>|
            is_creature(cards, p) && if v.game.active == v.me {
                p.combat is Attacking
            } else {
                p.combat is Blocking
            };
        lemma_picked(field, holds, by_card());
        lemma_instant(held, v, pumps);
        if let Some(m) = pump(held, v) {
            let i = pick(field, holds, by_card())->0;
            let c = instant(held, v, pumps)->0;
            lemma_found(s, s.actor(), i);
            lemma_casting(s, held, c, Some(creature_at(field, i)));
        }
    }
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
            lemma_toward(s, held, cost, together(cards, chosen.drop_first()), None, deed);
        }
    }
    assert(burn(held, v) matches Some(m) ==> legal(s, m)) by {
        let damages = |e: Effect| e is Damage;
        lemma_instant(held, v, damages);
        if burn(held, v) is Some {
            let c = instant(held, v, damages)->0;
            let effect = cards[c].effect->0;
            if victim(v, effect) is Some {
                lemma_victim(s, effect);
                lemma_casting(
                    s,
                    held,
                    c,
                    Some(creature_at(theirs(v).battlefield, victim(v, effect)->0)),
                );
            } else {
                lemma_casting(s, held, c, Some(Target::Player(v.me.spec_other())));
            }
        }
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
            let may = |i: int| may_attack(cards, field[i]);
            lemma_first(field.len(), may);
            if let Some(i) = first(field.len(), may) {
                lemma_found(s, side, i);
            }
        },
        Phase::DeclareBlockers => {
            let attackers = v.game.player(v.game.active).battlefield;
            let open = |p: Permanent<nat>|
                is_creature(cards, p) && p.combat == (Combat::<nat>::Attacking { blocked: false });
            let free = |p: Permanent<nat>| may_block(cards, p);
            lemma_picked(attackers, open, by_card());
            lemma_picked(field, free, by_card());
            if let (Some(a), Some(b)) = (
                pick(attackers, open, by_card()),
                pick(field, free, by_card()),
            ) {
                lemma_found(s, side, b);
                lemma_found(s, s.active, a);
            }
        },
        Phase::CombatDamage => {
            let other = theirs(v).battlefield;
            let waits = |i: int|
                other[i].combat matches Combat::Blocking { attacker, .. } && to_give(
                    v.game,
                    attacker,
                ) > 0;
            lemma_first(other.len(), waits);
            let j = lemma_waiting(s);
            assert(waits(j));
            lemma_first_some(other.len(), waits, j);
            let i = first(other.len(), waits)->0;
            lemma_found(s, side.spec_other(), i);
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

// Spec: PLAY-1, only legal moves are made.
// Why: damage left to divide has a blocker to take it.
proof fn lemma_waiting(s: State) -> (j: int)
    requires
        playable(s),
        s.priority is None,
        s.phase is CombatDamage,
    ensures
        ({
            let other = s.player(s.active.spec_other()).battlefield;
            &&& 0 <= j < other.len()
            &&& other[j].combat matches Combat::Blocking { attacker, .. } && to_give(s, attacker) > 0
        }),
{
    let field = s.player(s.active).battlefield;
    let other = s.player(s.active.spec_other()).battlefield;
    let each = Seq::new(field.len(), |i: int| to_give(s, field[i].number));
    assert(left_to_give(s) == total(each));
    let i = lemma_some_of_total(each);
    let number = field[i].number;
    let by = blockers(other, number);
    assert(to_give(s, number) > 0);
    assert(by.len() >= 2);
    let holds = |p: Permanent<nat>| blocks(p, number);
    other.lemma_filter_pred(holds, 0);
    other.lemma_filter_contains_rev(holds, by[0]);
    let j = choose|j: int| 0 <= j < other.len() && other[j] == by[0];
    j
}

// Spec: PLAY-1, only legal moves are made.
// Why: a total above nothing has a part above nothing.
proof fn lemma_some_of_total(v: Seq<nat>) -> (i: int)
    requires
        total(v) > 0,
    ensures
        0 <= i < v.len() && v[i] > 0,
    decreases v.len(),
{
    if v.last() > 0 {
        v.len() - 1
    } else {
        lemma_some_of_total(v.drop_last())
    }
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
    if s.priority is Some {
        lemma_priority(s, held);
    } else {
        lemma_declared(s, held);
    }
}

} // verus!
