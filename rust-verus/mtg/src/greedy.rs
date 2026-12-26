//! The program's strategy as code, held to [`crate::strategy`] by what each
//! function `ensures`.

#[cfg(verus_only)]
use crate::bounds::*;
#[cfg(verus_only)]
use crate::cards::*;
use crate::cards::{Ability, Effect, Five, Kind, MOST_CARDS};
#[cfg(verus_only)]
use crate::cards::MOST_COST;
use crate::catalog::{made_by, no_later};
#[cfg(verus_only)]
use crate::catalog::{ints, lemma_lex_antisymmetric, lemma_lex_connected, lemma_lex_transitive};
#[cfg(verus_only)]
use crate::counting::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::deck_list::*;
use crate::game::{Action, Magic, Seen};
#[cfg(verus_only)]
use crate::game::{Table, find_on};
#[cfg(verus_only)]
use crate::game::*;
#[cfg(verus_only)]
use crate::invariants::*;
use crate::load::{Card, Cost, Deed, Item};
#[cfg(verus_only)]
use crate::load::Skill;
#[cfg(verus_only)]
use crate::load::{card_limited, faces_of, parts, skill_limited, widen};
#[cfg(verus_only)]
use crate::mana::*;
#[cfg(verus_only)]
use crate::choices::*;
#[cfg(verus_only)]
use crate::legality::{lemma_first_some, lemma_legal_choice};
use crate::rules::*;
use crate::strategy::{Greedy, Use};
#[cfg(verus_only)]
use crate::strategy::Sight;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use crate::sums::*;
#[cfg(verus_only)]
use turn_game::Game;
use turn_game::Strategy;
use vstd::pervasive::unreached;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::relations::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

/// A choice key, as the program holds it.
pub open spec fn keys_of(keys: Seq<Option<Vec<i128>>>) -> Seq<Option<Seq<int>>> {
    keys.map_values(
        |key: Option<Vec<i128>>|
            match key {
                Some(key) => Some(ints(key@)),
                None => None,
            },
    )
}

// Spec: PLAY-1, only legal moves are made.
// Why: what is chosen has a key.
pub proof fn lemma_least(keys: Seq<Option<Seq<int>>>)
    ensures
        least(keys) matches Some(i) ==> 0 <= i < keys.len() && keys[i] is Some,
    decreases keys.len(),
{
    if keys.len() > 0 {
        lemma_least(keys.drop_last());
    }
}

/// The first position with the smallest key.
fn least_of(keys: &[Option<Vec<i128>>]) -> (best: Option<usize>)
    ensures
        match best {
            Some(i) => least(keys_of(keys@)) == Some(i as int) && i < keys@.len(),
            None => least(keys_of(keys@)) is None,
        },
{
    let ghost all = keys_of(keys@);
    let mut best: Option<usize> = None;
    let mut i = 0;
    assert(all.take(0) =~= Seq::empty());
    while i < keys.len()
        invariant
            i <= keys@.len(),
            all == keys_of(keys@),
            match best {
                Some(b) => least(all.take(i as int)) == Some(b as int) && b < i && all[b as int] is Some,
                None => least(all.take(i as int)) is None,
            },
        decreases keys@.len() - i,
    {
        assert(all.take(i + 1).drop_last() =~= all.take(i as int));
        assert(all.take(i + 1).last() == all[i as int]);
        if let Some(key) = &keys[i] {
            assert(all[i as int] == Some(ints(key@)));
            let better = match best {
                None => true,
                Some(b) => {
                    let Some(held) = &keys[b] else { return unreached() };
                    assert(all.take(i + 1)[b as int] == Some(ints(held@)));
                    !no_later(held.as_slice(), key.as_slice())
                },
            };
            if better {
                best = Some(i);
            }
        } else {
            assert(all[i as int] is None);
        }
        i += 1;
    }
    assert(all.take(i as int) =~= all);
    best
}

/// The first position that is marked.
fn first_of(marks: &[bool]) -> (found: Option<usize>)
    ensures
        match found {
            Some(i) => first(marks@.len(), |j: int| marks@[j]) == Some(i as int) && i < marks@.len()
                && marks@[i as int],
            None => first(marks@.len(), |j: int| marks@[j]) is None && forall|j: int|
                0 <= j < marks@.len() ==> !#[trigger] marks@[j],
        },
{
    let mut keys: Vec<Option<Vec<i128>>> = Vec::new();
    while keys.len() < marks.len()
        invariant
            keys@.len() <= marks@.len(),
            forall|j: int|
                0 <= j < keys@.len() ==> match #[trigger] keys@[j] {
                    Some(key) => marks@[j] && key@.len() == 0,
                    None => !marks@[j],
                },
        decreases marks@.len() - keys@.len(),
    {
        let key: Option<Vec<i128>> = if marks[keys.len()] {
            Some(Vec::new())
        } else {
            None
        };
        keys.push(key);
    }
    let ghost holds = |j: int| marks@[j];
    let ghost wanted = Seq::new(
        marks@.len(),
        |i: int|
            if holds(i) {
                Some(Seq::<int>::empty())
            } else {
                None
            },
    );
    assert(keys_of(keys@) =~= wanted) by {
        assert forall|j: int| 0 <= j < keys@.len() implies #[trigger] keys_of(keys@)[j]
            == wanted[j] by {
            if let Some(key) = keys@[j] {
                assert(ints(key@) =~= Seq::<int>::empty());
            }
        }
    }
    proof {
        lemma_least(wanted);
        assert(first(marks@.len(), holds) == least(wanted));
        assert forall|j: int| 0 <= j < marks@.len() && first(marks@.len(), holds) is None implies !#[trigger] marks@[j] by {
            if marks@[j] {
                lemma_first_some(marks@.len(), holds, j);
            }
        }
    }
    least_of(keys.as_slice())
}

// ---- The card file. ----

/// The cards, and the order creatures are considered in.
pub struct Catalog {
    pub cards: Vec<Card>,
    pub ranked: Vec<usize>,
}

// Spec: SAFE-1, no number overflows.
// Why: the parts of a cost add up to no more than the whole.
proof fn lemma_mana_in_grows(cost: Seq<Part>, k: int)
    requires
        0 <= k <= cost.len(),
    ensures
        mana_in(cost.take(k)).total() <= mana_in(cost).total(),
    decreases cost.len() - k,
{
    if k < cost.len() {
        lemma_mana_in_grows(cost, k + 1);
        assert(cost.take(k + 1).drop_last() =~= cost.take(k));
    } else {
        assert(cost.take(k) =~= cost);
    }
}

// Spec: SAFE-1, no number overflows.
// Why: a cost of so many parts asks for no more than so much.
proof fn lemma_mana_in_bounded(cost: Seq<Part>)
    requires
        forall|i: int|
            0 <= i < cost.len() ==> (#[trigger] cost[i] matches Part::Mana(m) ==> m.total()
                <= MOST_COST),
    ensures
        mana_in(cost).total() <= cost.len() * MOST_COST,
    decreases cost.len(),
{
    if cost.len() > 0 {
        assert forall|i: int| 0 <= i < cost.drop_last().len() implies (
        #[trigger] cost.drop_last()[i] matches Part::Mana(m) ==> m.total() <= MOST_COST) by {
            assert(cost.drop_last()[i] == cost[i]);
        }
        lemma_mana_in_bounded(cost.drop_last());
        assert(cost[cost.len() - 1] == cost.last());
    }
}

// Spec: SAFE-1, no number overflows.
// Why: the sizes a card file is read within are those the rules' arithmetic
// asks for.
pub proof fn lemma_tame(cards: Seq<Card>)
    requires
        forall|j: int| 0 <= j < cards.len() ==> card_limited(#[trigger] cards[j]),
    ensures
        tame(faces_of(cards)),
{
    let faces = faces_of(cards);
    assert forall|c: int| 0 <= c < faces.len() implies {
        &&& (#[trigger] faces[c]).power <= 20 && faces[c].toughness <= 20
        &&& faces[c].cost.total() <= MOST_COST
        &&& forall|a: int|
            0 <= a < faces[c].abilities.len() ==> {
                &&& small((#[trigger] faces[c].abilities[a]).effect)
                &&& mana_in(faces[c].abilities[a].cost).total() <= 1_000_000_000
            }
        &&& faces[c].effect matches Some(e) ==> small(e)
    } by {
        assert(card_limited(cards[c]));
        assert(faces[c] == cards[c]@);
        assert forall|a: int| 0 <= a < faces[c].abilities.len() implies {
            &&& small((#[trigger] faces[c].abilities[a]).effect)
            &&& mana_in(faces[c].abilities[a].cost).total() <= 1_000_000_000
        } by {
            let skill = cards[c].abilities@[a];
            assert(skill_limited(skill));
            assert(faces[c].abilities[a] == skill@);
            let cost = skill@.cost;
            assert forall|i: int| 0 <= i < cost.len() implies (#[trigger] cost[i] matches Part::Mana(m)
                ==> m.total() <= MOST_COST) by {
                assert(cost[i] == skill.cost@[i]@);
            }
            lemma_mana_in_bounded(cost);
        }
    }
}

/// Whether `a` is considered no later than `b`.
fn ranks_before(cards: &[Card], a: usize, b: usize) -> (before: bool)
    requires
        a < cards@.len(),
        b < cards@.len(),
        tame(faces_of(cards@)),
    ensures
        before == by_rank(faces_of(cards@))(a as nat, b as nat),
{
    let ghost faces = faces_of(cards@);
    assert(faces[a as int] == cards@[a as int]@ && faces[b as int] == cards@[b as int]@);
    assert(faces[a as int].cost.total() <= MOST_COST && faces[b as int].cost.total() <= MOST_COST);
    let one = cards[a].cost;
    let two = cards[b].cost;
    let total_a = one.generic + one.pips.w + one.pips.u + one.pips.b + one.pips.r + one.pips.g;
    let total_b = two.generic + two.pips.w + two.pips.u + two.pips.b + two.pips.r + two.pips.g;
    let power_a = cards[a].power;
    let power_b = cards[b].power;
    proof {
        reveal_with_fuel(lex_le, 4);
        let x = rank(faces, a as nat);
        let y = rank(faces, b as nat);
        assert(x.drop_first() =~= seq![x[1], x[2]]);
        assert(y.drop_first() =~= seq![y[1], y[2]]);
        assert(x.drop_first().drop_first() =~= seq![x[2]]);
        assert(y.drop_first().drop_first() =~= seq![y[2]]);
        assert(x.drop_first().drop_first().drop_first() =~= Seq::empty());
    }
    power_a > power_b || (power_a == power_b && (total_a < total_b || (total_a == total_b && a
        <= b)))
}

impl Catalog {
    pub open spec fn wf(&self) -> bool {
        &&& tame(faces_of(self.cards@))
        &&& cards_of(self.ranked@) == Seq::new(faces_of(self.cards@).len(), |c: int| c as nat).sort_by(
            by_rank(faces_of(self.cards@)),
        )
        &&& forall|i: int| 0 <= i < self.ranked@.len() ==> #[trigger] self.ranked@[i] < self.cards@.len()
    }

    pub fn new(cards: Vec<Card>) -> (catalog: Catalog)
        requires
            tame(faces_of(cards@)),
        ensures
            catalog.wf(),
            catalog.cards == cards,
    {
        let ghost faces = faces_of(cards@);
        let ghost leq = by_rank(faces);
        let ghost ids = Seq::new(faces.len(), |c: int| c as nat);
        proof {
            lemma_rank_order(faces);
        }
        let mut ranked: Vec<usize> = Vec::new();
        assert(cards_of(ranked@) =~= ids.take(0));
        let mut c = 0;
        while c < cards.len()
            invariant
                c <= cards@.len(),
                faces == faces_of(cards@),
                leq == by_rank(faces),
                ids == Seq::new(faces.len(), |c: int| c as nat),
                tame(faces),
                total_ordering(leq),
                sorted_by(cards_of(ranked@), leq),
                cards_of(ranked@).to_multiset() == ids.take(c as int).to_multiset(),
                forall|i: int| 0 <= i < ranked@.len() ==> #[trigger] ranked@[i] < cards@.len(),
            decreases cards@.len() - c,
        {
            let mut i = 0;
            while i < ranked.len() && ranks_before(&cards, ranked[i], c)
                invariant
                    i <= ranked@.len(),
                    c < cards@.len(),
                    faces == faces_of(cards@),
                    leq == by_rank(faces),
                    tame(faces),
                    forall|j: int| 0 <= j < ranked@.len() ==> #[trigger] ranked@[j] < cards@.len(),
                    forall|j: int| 0 <= j < i ==> leq(#[trigger] cards_of(ranked@)[j], c as nat),
                decreases ranked@.len() - i,
            {
                i += 1;
            }
            let ghost had = cards_of(ranked@);
            let ghost old_ranked = ranked@;
            ranked.insert(i, c);
            proof {
                broadcast use group_to_multiset_ensures;

                let now = cards_of(ranked@);
                let x = c as nat;
                assert(now =~= had.insert(i as int, x));
                assert(now.remove(i as int) =~= had);
                assert(now[i as int] == x);
                assert(now.remove(i as int).to_multiset() == now.to_multiset().remove(x));
                assert(now.contains(x));
                assert(now.to_multiset().count(x) > 0);
                assert(now.to_multiset() =~= had.to_multiset().insert(x));
                assert(ids.take(c + 1) =~= ids.take(c as int).push(x));
                assert forall|a: int, b: int| 0 <= a < b < now.len() implies #[trigger] leq(
                    now[a],
                    now[b],
                ) by {
                    if b < i {
                        assert(leq(had[a], had[b]));
                    } else if b == i {
                    } else if a > i {
                        assert(leq(had[a - 1], had[b - 1]));
                    } else if a == i {
                        assert(leq(x, had[i as int]));
                        if i < b - 1 {
                            assert(leq(had[i as int], had[b - 1]));
                        }
                    } else {
                        assert(leq(had[a], had[b - 1]));
                    }
                }
                assert forall|j: int| 0 <= j < ranked@.len() implies #[trigger] ranked@[j]
                    < cards@.len() by {
                    if j < i {
                        assert(ranked@[j] == old_ranked[j]);
                    } else if j > i {
                        assert(ranked@[j] == old_ranked[j - 1]);
                    }
                }
            }
            c += 1;
        }
        proof {
            assert(ids.take(c as int) =~= ids);
            ids.lemma_sort_by_ensures(leq);
            lemma_sorted_unique(cards_of(ranked@), ids.sort_by(leq), leq);
        }
        Catalog { cards, ranked }
    }
}

// ---- What the strategy works from. ----

/// No player's pool holds more than this.
#[cfg(verus_only)]
pub const MOST_POOL: usize = 1_200_000;

/// What the code may rely on of what it sees: every number is in range.
pub open spec fn ready(seen: Seen) -> bool {
    let g = state_of(seen.game);
    &&& shaped(seen.game)
    &&& tame(g.cards)
    &&& bounded(g)
    &&& seen.game.fit_to_add()
    // The opponent's hand is blanked, so only the player's own cards are known.
    &&& cards_known(g.cards.len(), g.player(seen.me))
    &&& g.a.hand.len() <= MOST_CARDS && g.b.hand.len() <= MOST_CARDS
    &&& mana_total(g.a.pool) <= MOST_POOL && mana_total(g.b.pool) <= MOST_POOL
}

fn seat_index(side: turn_game::Side) -> (k: usize)
    ensures
        k == place(side),
        k < 2,
{
    match side {
        turn_game::Side::A => 0,
        turn_game::Side::B => 1,
    }
}

impl Seen {
    pub open spec fn sight(&self) -> Sight {
        Sight { me: self.me, game: state_of(self.game) }
    }

    /// My seat, and the opponent's.
    fn seats(&self) -> (k: (usize, usize))
        ensures
            k.0 == place(self.me) && k.1 == 1 - k.0,
            k.0 < 2 && k.1 < 2,
    {
        let k = seat_index(self.me);
        (k, 1 - k)
    }
}

// Spec: SAFE-1, no number overflows.
// Why: each seat of what is seen is a player of the state.
proof fn lemma_mine(seen: Seen)
    requires
        ready(seen),
    ensures
        mine(seen.sight()) == seen.game.seats@[place(seen.me)]@,
        theirs(seen.sight()) == seen.game.seats@[1 - place(seen.me)]@,
        mine(seen.sight()).battlefield == field_of(
            seen.game.seats@[place(seen.me)].battlefield@,
        ),
        theirs(seen.sight()).battlefield == field_of(
            seen.game.seats@[1 - place(seen.me)].battlefield@,
        ),
        mine(seen.sight()).hand == hand_of(seen.game.seats@[place(seen.me)].hand@),
        cards_known(seen.game.catalog.cards@.len(), mine(seen.sight())),
        mine(seen.sight()).hand.len() <= MOST_CARDS,
        mine(seen.sight()).battlefield.len() <= MOST_CARDS,
        theirs(seen.sight()).battlefield.len() <= MOST_CARDS,
        mana_total(mine(seen.sight()).pool) <= MOST_POOL,
        state_of(seen.game).cards == faces_of(seen.game.catalog.cards@),
        forall|c: int|
            0 <= c < seen.game.catalog.cards@.len() ==> #[trigger] faces_of(
                seen.game.catalog.cards@,
            )[c] == seen.game.catalog.cards@[c]@,
{
}

// ---- Costs. ----

fn total_of(cost: Cost) -> (total: usize)
    requires
        cost@.total() <= usize::MAX,
    ensures
        total == cost@.total(),
{
    cost.generic + cost.pips.w + cost.pips.u + cost.pips.b + cost.pips.r + cost.pips.g
}

const NOTHING: Cost = Cost { generic: 0, pips: Five { w: 0, u: 0, b: 0, r: 0, g: 0 } };

// Spec: SAFE-1, no number overflows.
// Why: nothing costs nothing.
proof fn lemma_nothing()
    ensures
        NOTHING@ == ManaCost::zero(),
{
    assert(NOTHING@.pips =~= ManaCost::zero().pips);
}

fn add_costs(a: Cost, b: Cost) -> (sum: Cost)
    requires
        a@.total() + b@.total() <= usize::MAX,
    ensures
        sum@ == a@.add(b@),
        sum@.total() == a@.total() + b@.total(),
{
    let sum = Cost {
        generic: a.generic + b.generic,
        pips: Five {
            w: a.pips.w + b.pips.w,
            u: a.pips.u + b.pips.u,
            b: a.pips.b + b.pips.b,
            r: a.pips.r + b.pips.r,
            g: a.pips.g + b.pips.g,
        },
    };
    assert(sum@.pips =~= a@.add(b@).pips);
    sum
}

fn least_number(a: usize, b: usize) -> (least: usize)
    ensures
        least == smaller(a as nat, b as nat),
{
    if a < b {
        a
    } else {
        b
    }
}

/// What is left of `cost` once the mana in `pool` is counted against it.
fn left_over(cost: Cost, pool: Five<usize>) -> (left: Cost)
    requires
        mana_total(widen(pool)) <= MOST_POOL,
        cost@.total() <= usize::MAX,
    ensures
        left@ == rest(cost@, widen(pool)),
        left@.total() <= cost@.total(),
        forall|k: int| 0 <= k < 5 ==> #[trigger] left@.pips.at(k) <= cost@.pips.at(k),
        left@.generic <= cost@.generic,
{
    let pips = cost.pips;
    let used = Five {
        w: least_number(pips.w, pool.w),
        u: least_number(pips.u, pool.u),
        b: least_number(pips.b, pool.b),
        r: least_number(pips.r, pool.r),
        g: least_number(pips.g, pool.g),
    };
    let held = pool.w + pool.u + pool.b + pool.r + pool.g;
    let spare = held - (used.w + used.u + used.b + used.r + used.g);
    let left = Cost {
        generic: cost.generic - least_number(cost.generic, spare),
        pips: Five {
            w: pips.w - used.w,
            u: pips.u - used.u,
            b: pips.b - used.b,
            r: pips.r - used.r,
            g: pips.g - used.g,
        },
    };
    assert(left@.pips =~= rest(cost@, widen(pool)).pips);
    left
}

/// The combined cost of the creatures of `list` from `from` on.
fn combined(cards: &[Card], list: &[usize], from: usize) -> (cost: Cost)
    requires
        tame(faces_of(cards@)),
        from <= list@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < list@.len() ==> #[trigger] list@[i] < cards@.len(),
    ensures
        cost@ == together(faces_of(cards@), cards_of(list@).skip(from as int)),
        cost@.total() <= MOST_COST * (list@.len() - from),
{
    let ghost faces = faces_of(cards@);
    let ghost all = cards_of(list@);
    let mut sum = NOTHING;
    let mut i = list.len();
    proof {
        lemma_nothing();
        assert(all.skip(i as int) =~= Seq::empty());
    }
    while i > from
        invariant
            from <= i <= list@.len() <= MOST_CARDS,
            faces == faces_of(cards@),
            all == cards_of(list@),
            tame(faces),
            forall|j: int| 0 <= j < list@.len() ==> #[trigger] list@[j] < cards@.len(),
            sum@ == together(faces, all.skip(i as int)),
            sum@.total() <= MOST_COST * (list@.len() - i),
        decreases i,
    {
        i -= 1;
        let card = list[i];
        assert(faces[card as int] == cards@[card as int]@);
        assert(faces[card as int].cost.total() <= MOST_COST);
        assert(all.skip(i as int).drop_first() =~= all.skip(i + 1));
        sum = add_costs(cards[card].cost, sum);
    }
    sum
}

/// What lands must still pay for `list`, the pool's mana being for the first.
fn still_needed(cards: &[Card], pool: Five<usize>, list: &[usize]) -> (cost: Cost)
    requires
        tame(faces_of(cards@)),
        0 < list@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < list@.len() ==> #[trigger] list@[i] < cards@.len(),
        mana_total(widen(pool)) <= MOST_POOL,
    ensures
        cost@ == needed(faces_of(cards@), widen(pool), cards_of(list@)),
        cost@.total() <= MOST_COST * MOST_CARDS,
{
    let card = list[0];
    assert(faces_of(cards@)[card as int] == cards@[card as int]@);
    assert(faces_of(cards@)[card as int].cost.total() <= MOST_COST);
    let first = left_over(cards[card].cost, pool);
    let others = combined(cards, list, 1);
    assert(cards_of(list@).skip(1) =~= cards_of(list@).drop_first());
    add_costs(first, others)
}

// ---- Lands. ----

/// The first ability that taps for colour `k`.
fn mana_ability_of(card: &Card, k: usize) -> (found: Option<usize>)
    requires
        k < 5,
    ensures
        match found {
            Some(a) => mana_ability(card@, k as int) == Some(a as int) && a < card@.abilities.len(),
            None => mana_ability(card@, k as int) is None,
        },
{
    let ghost holds = |a: int|
        card@.abilities[a].cost == seq![Part::Tap] && (card@.abilities[a].effect matches Effect::AddMana(
            m,
        ) && m.at(k as int) > 0);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < card.abilities.len()
        invariant
            k < 5,
            marks@.len() <= card.abilities@.len(),
            holds == (|a: int|
                card@.abilities[a].cost == seq![Part::Tap]
                    && (card@.abilities[a].effect matches Effect::AddMana(m) && m.at(k as int) > 0)),
            forall|a: int| 0 <= a < marks@.len() ==> #[trigger] marks@[a] == holds(a),
        decreases card.abilities@.len() - marks@.len(),
    {
        let a = marks.len();
        let skill = &card.abilities[a];
        assert(card@.abilities[a as int] == skill@);
        let taps = skill.cost.len() == 1 && matches!(skill.cost[0], Item::Tap);
        proof {
            let cost = skill@.cost;
            if skill.cost@.len() == 1 {
                assert(cost[0] == skill.cost@[0]@);
                if taps {
                    assert(cost =~= seq![Part::Tap]);
                }
            }
            assert(taps == (cost == seq![Part::Tap])) by {
                if cost == seq![Part::Tap] {
                    assert(cost.len() == 1);
                    assert(cost[0] == Part::Tap);
                }
            }
        }
        let adds = match skill.effect {
            Deed::AddMana(m) => if k == 0 {
                m.w > 0
            } else if k == 1 {
                m.u > 0
            } else if k == 2 {
                m.b > 0
            } else if k == 3 {
                m.r > 0
            } else {
                m.g > 0
            },
            _ => false,
        };
        marks.push(taps && adds);
    }
    proof {
        let marked = |j: int| marks@[j];
        assert(Seq::new(
            marks@.len(),
            |i: int|
                if marked(i) {
                    Some(Seq::<int>::empty())
                } else {
                    None
                },
        ) =~= Seq::new(
            card@.abilities.len(),
            |i: int|
                if holds(i) {
                    Some(Seq::<int>::empty())
                } else {
                    None
                },
        ));
    }
    first_of(marks.as_slice())
}

/// The colours a card makes by tapping and nothing else.
fn makes_of(card: &Card) -> (made: Five<bool>)
    ensures
        made == makes(card@),
{
    Five {
        w: mana_ability_of(card, 0).is_some(),
        u: mana_ability_of(card, 1).is_some(),
        b: mana_ability_of(card, 2).is_some(),
        r: mana_ability_of(card, 3).is_some(),
        g: mana_ability_of(card, 4).is_some(),
    }
}

fn meet(a: Five<bool>, b: Five<bool>) -> (some: bool)
    ensures
        some == meets(a, b),
{
    a.w && b.w || a.u && b.u || a.b && b.b || a.r && b.r || a.g && b.g
}

const ANY: Five<bool> = Five { w: true, u: true, b: true, r: true, g: true };

fn colours(cards: &[Card]) -> (made: Vec<Five<bool>>)
    ensures
        made@ == colours_of(faces_of(cards@)),
{
    let mut made: Vec<Five<bool>> = Vec::new();
    while made.len() < cards.len()
        invariant
            made@.len() <= cards@.len(),
            forall|c: int| 0 <= c < made@.len() ==> #[trigger] made@[c] == makes(cards@[c]@),
        decreases cards@.len() - made@.len(),
    {
        made.push(makes_of(&cards[made.len()]));
    }
    assert(made@ =~= colours_of(faces_of(cards@)));
    made
}

pub open spec fn nats(v: Seq<usize>) -> Seq<nat> {
    cards_of(v)
}

/// The untapped lands that make some mana, so many of each card, leaving out
/// the permanent at `source`.
fn lands_of(
    cards: &[Card],
    made: &[Five<bool>],
    battlefield: &[Permanent<usize>],
    source: Option<usize>,
) -> (lands: Vec<usize>)
    requires
        made@ == colours_of(faces_of(cards@)),
        battlefield@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < battlefield@.len() ==> (#[trigger] battlefield@[i]).card < cards@.len(),
        source matches Some(i) ==> i < battlefield@.len(),
    ensures
        ({
            let field = field_of(battlefield@);
            nats(lands@) == untapped_lands(
                faces_of(cards@),
                match source {
                    Some(i) => field.update(i as int, Permanent { tapped: true, ..field[i as int] }),
                    None => field,
                },
            )
        }),
        lands@.len() == cards@.len(),
        total(nats(lands@)) <= battlefield@.len(),
{
    let ghost faces = faces_of(cards@);
    let ghost plain = field_of(battlefield@);
    let ghost field = match source {
        Some(i) => plain.update(i as int, Permanent { tapped: true, ..plain[i as int] }),
        None => plain,
    };
    let mut lands: Vec<usize> = Vec::new();
    while lands.len() < cards.len()
        invariant
            lands@.len() <= cards@.len(),
            forall|c: int| 0 <= c < lands@.len() ==> #[trigger] lands@[c] == 0,
        decreases cards@.len() - lands@.len(),
    {
        lands.push(0);
    }
    proof {
        lemma_total_zero(nats(lands@));
        assert forall|c: int| 0 <= c < cards@.len() implies #[trigger] field.take(0).filter(
            untapped_card(c),
        ).len() == 0 by {
            assert(field.take(0) =~= Seq::empty());
            reveal(Seq::filter);
        }
    }
    let mut i = 0;
    while i < battlefield.len()
        invariant
            i <= battlefield@.len() <= MOST_CARDS,
            faces == faces_of(cards@),
            made@ == colours_of(faces),
            plain == field_of(battlefield@),
            field == match source {
                Some(i) => plain.update(i as int, Permanent { tapped: true, ..plain[i as int] }),
                None => plain,
            },
            source matches Some(i) ==> i < battlefield@.len(),
            forall|i: int|
                0 <= i < battlefield@.len() ==> (#[trigger] battlefield@[i]).card < cards@.len(),
            lands@.len() == cards@.len(),
            total(nats(lands@)) <= i,
            forall|c: int|
                0 <= c < cards@.len() ==> #[trigger] lands@[c] == if faces[c].kind is Land && meets(
                    makes(faces[c]),
                    any_colour(),
                ) {
                    field.take(i as int).filter(untapped_card(c)).len()
                } else {
                    0
                },
            forall|c: int| 0 <= c < cards@.len() ==> #[trigger] lands@[c] <= i,
        decreases battlefield@.len() - i,
    {
        let p = battlefield[i];
        assert(p.card < cards@.len());
        let is_source = match source {
            Some(s) => s == i,
            None => false,
        };
        let tapped = p.tapped || is_source;
        assert(field[i as int].tapped == tapped && field[i as int].card == p.card);
        assert(field.take(i + 1) =~= field.take(i as int).push(field[i as int]));
        assert forall|c: int| 0 <= c < cards@.len() implies #[trigger] field.take(i + 1).filter(
            untapped_card(c),
        ).len() == field.take(i as int).filter(untapped_card(c)).len() + if !tapped && p.card == c {
            1nat
        } else {
            0
        } by {
            lemma_filter_added(field.take(i as int), field[i as int], untapped_card(c));
        }
        assert(faces[p.card as int] == cards@[p.card as int]@);
        assert(made@[p.card as int] == makes(faces[p.card as int]));
        assert(any_colour() == ANY);
        let land = matches!(cards[p.card].kind, Kind::Land) && meet(made[p.card], ANY);
        if !tapped && land {
            let ghost had = nats(lands@);
            let count = lands[p.card] + 1;
            lands.set(p.card, count);
            proof {
                lemma_total_update(had, p.card as int, count as nat);
                assert(nats(lands@) =~= had.update(p.card as int, count as nat));
            }
        }
        i += 1;
    }
    proof {
        assert(field.take(i as int) =~= field);
        assert(nats(lands@) =~= untapped_lands(faces, field));
    }
    lands
}

/// The number of `lands` that make a colour of `wanted`.
fn supply_of(made: &[Five<bool>], lands: &[usize], wanted: Five<bool>) -> (sum: usize)
    requires
        lands@.len() == made@.len(),
        total(nats(lands@)) <= MOST_CARDS + 1,
    ensures
        sum == supply(made@, nats(lands@), wanted),
        sum <= total(nats(lands@)),
{
    let ghost of = Seq::new(
        made@.len(),
        |c: int|
            if meets(made@[c], wanted) {
                nats(lands@)[c]
            } else {
                0
            },
    );
    proof {
        lemma_total_le(of, nats(lands@));
    }
    let mut sum: usize = 0;
    let mut c = 0;
    assert(of.take(0) =~= Seq::empty());
    while c < made.len()
        invariant
            c <= made@.len() == lands@.len(),
            of == Seq::new(
                made@.len(),
                |c: int|
                    if meets(made@[c], wanted) {
                        nats(lands@)[c]
                    } else {
                        0
                    },
            ),
            total(of) <= MOST_CARDS + 1,
            sum == total(of.take(c as int)),
        decreases made@.len() - c,
    {
        proof {
            assert(of.take(c + 1).drop_last() =~= of.take(c as int));
            lemma_total_take(of, c + 1);
        }
        if meet(made[c], wanted) {
            sum += lands[c];
        }
        c += 1;
    }
    assert(of.take(c as int) =~= of);
    sum
}

/// Whether some set of `lands` can pay `cost`, by Hall's condition.
fn payable_by(made: &[Five<bool>], lands: &[usize], cost: Cost) -> (can: bool)
    requires
        lands@.len() == made@.len(),
        total(nats(lands@)) <= MOST_CARDS + 1,
        cost@.total() <= usize::MAX,
    ensures
        can == payable(made@, nats(lands@), cost@),
{
    let ghost all = nats(lands@);
    proof {
        lemma_payable_is_hall(made@, all, cost@);
    }
    let mut count: usize = 0;
    let mut c = 0;
    assert(all.take(0) =~= Seq::empty());
    while c < lands.len()
        invariant
            c <= lands@.len(),
            all == nats(lands@),
            total(all) <= MOST_CARDS + 1,
            count == total(all.take(c as int)),
        decreases lands@.len() - c,
    {
        proof {
            assert(all.take(c + 1).drop_last() =~= all.take(c as int));
            lemma_total_take(all, c + 1);
        }
        count += lands[c];
        c += 1;
    }
    assert(all.take(c as int) =~= all);
    if total_of(cost) > count {
        return false;
    }
    let mut m: u32 = 0;
    while m < 32
        invariant
            m <= 32,
            lands@.len() == made@.len(),
            all == nats(lands@),
            total(all) <= MOST_CARDS + 1,
            cost@.total() <= total(all),
            payable(made@, all, cost@) == hall(made@, all, cost@),
            forall|j: int|
                0 <= j < m ==> demand(cost@, #[trigger] set_of(j)) <= supply(made@, all, set_of(j)),
        decreases 32 - m,
    {
        let set = Five {
            w: m % 2 == 1,
            u: (m / 2) % 2 == 1,
            b: (m / 4) % 2 == 1,
            r: (m / 8) % 2 == 1,
            g: (m / 16) % 2 == 1,
        };
        assert(set == set_of(m as int));
        let asked = (if set.w {
            cost.pips.w
        } else {
            0
        }) + (if set.u {
            cost.pips.u
        } else {
            0
        }) + (if set.b {
            cost.pips.b
        } else {
            0
        }) + (if set.r {
            cost.pips.r
        } else {
            0
        }) + (if set.g {
            cost.pips.g
        } else {
            0
        });
        assert(asked == demand(cost@, set));
        if asked > supply_of(made, lands, set) {
            return false;
        }
        m += 1;
    }
    assert forall|s: Five<bool>| demand(cost@, s) <= #[trigger] supply(made@, all, s) by {
        let j = lemma_set_index(s);
        assert(demand(cost@, set_of(j)) <= supply(made@, all, set_of(j)));
    }
    true
}

// ---- Which creatures. ----

/// How many cards of `hand` are known to be `card`.
fn copies_held(hand: &[HandCard<usize>], card: usize) -> (copies: usize)
    ensures
        copies == copies_in(hand_of(hand@), card as nat),
        copies <= hand@.len(),
{
    let ghost all = hand_of(hand@);
    let ghost wanted = HandCard::Known(card as nat);
    let mut copies = 0;
    let mut i = 0;
    proof {
        broadcast use group_to_multiset_ensures;

        assert(all.take(0) =~= Seq::empty());
        assert(all.take(0).to_multiset().len() == 0);
    }
    while i < hand.len()
        invariant
            i <= hand@.len(),
            all == hand_of(hand@),
            wanted == HandCard::Known(card as nat),
            copies == all.take(i as int).to_multiset().count(wanted),
            copies <= i,
        decreases hand@.len() - i,
    {
        proof {
            broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

            assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
            assert(all[i as int] == card_in(hand@[i as int]));
        }
        let held = matches!(hand[i], HandCard::Known(held) if held == card);
        if held {
            copies += 1;
        }
        i += 1;
    }
    assert(all.take(i as int) =~= all);
    copies
}

/// Each card of `order` with how many of it are creatures held.
pub open spec fn runs(cards: Seq<Face>, hand: Seq<HandCard<nat>>, order: Seq<nat>) -> Seq<(nat, nat)> {
    order.map_values(
        |c: nat|
            (
                c,
                if cards[c as int].kind is Creature {
                    copies_in(hand, c)
                } else {
                    0
                },
            ),
    )
}

/// The creature cards held, in the order they are considered.
fn creatures_held(catalog: &Catalog, hand: &[HandCard<usize>]) -> (queue: Vec<usize>)
    requires
        catalog.wf(),
        hand@.len() <= MOST_CARDS,
    ensures
        cards_of(queue@) == candidates(faces_of(catalog.cards@), hand_of(hand@)),
        queue@.len() <= hand@.len(),
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < catalog.cards@.len(),
{
    let ghost faces = faces_of(catalog.cards@);
    let ghost held = hand_of(hand@);
    let ghost order = cards_of(catalog.ranked@);
    let ghost all = runs(faces, held, order);
    proof {
        lemma_candidates_fit(faces, held);
        lemma_listing_len(all);
        assert(candidates(faces, held) =~= listing(all));
    }
    let mut queue: Vec<usize> = Vec::new();
    let mut i = 0;
    assert(cards_of(queue@) =~= listing(all.take(0)));
    while i < catalog.ranked.len()
        invariant
            i <= catalog.ranked@.len(),
            catalog.wf(),
            faces == faces_of(catalog.cards@),
            held == hand_of(hand@),
            order == cards_of(catalog.ranked@),
            all == runs(faces, held, order),
            listing(all).len() <= held.len(),
            cards_of(queue@) == listing(all.take(i as int)),
            forall|j: int| 0 <= j < queue@.len() ==> #[trigger] queue@[j] < catalog.cards@.len(),
        decreases catalog.ranked@.len() - i,
    {
        let card = catalog.ranked[i];
        assert(order[i as int] == card as nat);
        assert(faces[card as int] == catalog.cards@[card as int]@);
        let count = if matches!(catalog.cards[card].kind, Kind::Creature) {
            copies_held(hand, card)
        } else {
            0
        };
        assert(all[i as int] == (card as nat, count as nat));
        let mut copy = 0;
        while copy < count
            invariant
                copy <= count,
                card < catalog.cards@.len(),
                cards_of(queue@) == listing(all.take(i as int)) + Seq::new(
                    copy as nat,
                    |j: int| card as nat,
                ),
                forall|j: int| 0 <= j < queue@.len() ==> #[trigger] queue@[j] < catalog.cards@.len(),
            decreases count - copy,
        {
            let ghost had = queue@;
            queue.push(card);
            assert(cards_of(queue@) =~= cards_of(had).push(card as nat));
            copy += 1;
            assert(cards_of(queue@) =~= listing(all.take(i as int)) + Seq::new(
                copy as nat,
                |j: int| card as nat,
            ));
        }
        assert(all.take(i + 1).drop_last() =~= all.take(i as int));
        i += 1;
    }
    proof {
        assert(all.take(i as int) =~= all);
        assert(cards_of(queue@).len() == queue@.len());
    }
    queue
}

/// The creatures still to cast, in order.
fn plan_of(
    catalog: &Catalog,
    made: &[Five<bool>],
    lands: &[usize],
    pool: Five<usize>,
    held: Cost,
    queue: &[usize],
) -> (chosen: Vec<usize>)
    requires
        catalog.wf(),
        made@ == colours_of(faces_of(catalog.cards@)),
        lands@.len() == made@.len(),
        total(nats(lands@)) <= MOST_CARDS + 1,
        queue@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < catalog.cards@.len(),
        mana_total(widen(pool)) <= MOST_POOL,
        held@.total() <= 1_000_000_000_000,
    ensures
        cards_of(chosen@) == walk(
            faces_of(catalog.cards@),
            nats(lands@),
            widen(pool),
            held@,
            cards_of(queue@),
            Seq::empty(),
        ),
        chosen@.len() <= queue@.len(),
        forall|i: int| 0 <= i < chosen@.len() ==> #[trigger] chosen@[i] < catalog.cards@.len(),
{
    let ghost faces = faces_of(catalog.cards@);
    let ghost all = cards_of(queue@);
    let cards = catalog.cards.as_slice();
    let mut chosen: Vec<usize> = Vec::new();
    let mut i = 0;
    assert(cards_of(chosen@) =~= Seq::empty());
    assert(all.skip(0) =~= all);
    while i < queue.len()
        invariant
            i <= queue@.len() <= MOST_CARDS,
            faces == faces_of(catalog.cards@),
            cards@ == catalog.cards@,
            all == cards_of(queue@),
            tame(faces),
            made@ == colours_of(faces),
            lands@.len() == made@.len(),
            total(nats(lands@)) <= MOST_CARDS + 1,
            forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < cards@.len(),
            mana_total(widen(pool)) <= MOST_POOL,
            held@.total() <= 1_000_000_000_000,
            chosen@.len() <= i,
            forall|j: int| 0 <= j < chosen@.len() ==> #[trigger] chosen@[j] < cards@.len(),
            walk(faces, nats(lands@), widen(pool), held@, all.skip(i as int), cards_of(chosen@))
                == walk(faces, nats(lands@), widen(pool), held@, all, Seq::empty()),
        decreases queue@.len() - i,
    {
        let ghost before = chosen@;
        assert(all.skip(i as int).drop_first() =~= all.skip(i + 1));
        chosen.push(queue[i]);
        assert(cards_of(chosen@) =~= cards_of(before).push(all[i as int]));
        let needed = still_needed(cards, pool, chosen.as_slice());
        let with = add_costs(needed, held);
        // A cost beyond every land is not payable.
        let can = if total_of(with) <= MOST_CARDS + 1 {
            payable_by(made, lands, with)
        } else {
            proof {
                lemma_too_dear(made@, nats(lands@), with@);
            }
            false
        };
        if !can {
            chosen.pop();
            assert(chosen@ =~= before);
        }
        i += 1;
    }
    assert(all.skip(i as int) =~= Seq::empty());
    chosen
}

// Spec: MANA-1.3, no payment leaves a later one unpayable.
// Why: a cost of more than there are lands cannot be paid.
proof fn lemma_too_dear(made: Seq<Five<bool>>, lands: Seq<nat>, cost: ManaCost)
    requires
        total(lands) < cost.total(),
    ensures
        !payable(made, lands, cost),
{
    lemma_payable_is_hall(made, lands, cost);
}

// ---- Making mana, and using it. ----

/// [`Use`], as the program holds it.
#[derive(Clone, Copy)]
pub enum Deal {
    Cast(usize, Option<Target<usize>>),
    Activate(usize, usize, Option<Target<usize>>),
}

impl View for Deal {
    type V = Use;

    open spec fn view(&self) -> Use {
        match *self {
            Deal::Cast(card, target) => Use::Cast(card as nat, target_in(target)),
            Deal::Activate(number, ability, target) => Use::Activate(
                number as nat,
                ability as nat,
                target_in(target),
            ),
        }
    }
}

fn wanted_colour_of(cost: Cost) -> (k: Option<usize>)
    ensures
        match k {
            Some(k) => wanted_colour(cost@, 0) == Some(k as int) && k < 5 && cost@.pips.at(k as int)
                > 0,
            None => wanted_colour(cost@, 0) is None,
        },
{
    proof {
        reveal_with_fuel(wanted_colour, 6);
    }
    if cost.pips.w > 0 {
        Some(0)
    } else if cost.pips.u > 0 {
        Some(1)
    } else if cost.pips.b > 0 {
        Some(2)
    } else if cost.pips.r > 0 {
        Some(3)
    } else if cost.pips.g > 0 {
        Some(4)
    } else {
        None
    }
}

fn less_of(cost: Cost, k: Option<usize>) -> (after: Cost)
    requires
        cost@.total() <= usize::MAX,
        cost@.total() > 0,
        match k {
            Some(k) => k < 5 && cost@.pips.at(k as int) > 0,
            None => cost.generic > 0,
        },
    ensures
        after@ == less(
            cost@,
            match k {
                Some(k) => Some(k as int),
                None => None,
            },
        ),
        after@.total() <= cost@.total(),
{
    let mut after = cost;
    match k {
        Some(k) => {
            if k == 0 {
                after.pips.w -= 1;
            } else if k == 1 {
                after.pips.u -= 1;
            } else if k == 2 {
                after.pips.b -= 1;
            } else if k == 3 {
                after.pips.r -= 1;
            } else {
                after.pips.g -= 1;
            }
            assert(after@.pips =~= less(cost@, Some(k as int)).pips);
        },
        None => {
            after.generic -= 1;
        },
    }
    after
}

fn has_colour(made: Five<bool>, k: usize) -> (has: bool)
    requires
        k < 5,
    ensures
        has == made.at(k as int),
{
    if k == 0 {
        made.w
    } else if k == 1 {
        made.u
    } else if k == 2 {
        made.b
    } else if k == 3 {
        made.r
    } else {
        made.g
    }
}

fn first_made_of(made: Five<bool>) -> (k: usize)
    ensures
        k == first_made(made, 0),
        k < 5,
{
    proof {
        reveal_with_fuel(first_made, 6);
    }
    if made.w {
        0
    } else if made.u {
        1
    } else if made.b {
        2
    } else if made.r {
        3
    } else {
        4
    }
}

fn spending_of(pool: Five<usize>, cost: Cost) -> (spend: Five<usize>)
    requires
        mana_total(widen(pool)) <= MOST_POOL,
        rest(cost@, widen(pool)).total() == 0,
        cost@.total() <= usize::MAX,
    ensures
        widen(spend) == spending(widen(pool), cost@),
{
    proof {
        lemma_paid(cost@, widen(pool));
    }
    let p = cost.pips;
    let generic = cost.generic;
    let w = least_number(pool.w - p.w, generic);
    let u = least_number(pool.u - p.u, generic - w);
    let b = least_number(pool.b - p.b, generic - w - u);
    let r = least_number(pool.r - p.r, generic - w - u - b);
    let g = least_number(pool.g - p.g, generic - w - u - b - r);
    let spend = Five { w: p.w + w, u: p.u + u, b: p.b + b, r: p.r + r, g: p.g + g };
    assert(widen(spend) =~= spending(widen(pool), cost@));
    spend
}

// Spec: MANA-1.2, a cost is paid from the pool.
// Why: with nothing left to make, the pool has every letter.
proof fn lemma_paid(cost: ManaCost, pool: Five<nat>)
    requires
        rest(cost, pool).total() == 0,
    ensures
        forall|k: int| 0 <= k < 5 ==> #[trigger] cost.pips.at(k) <= pool.at(k),
{
    let left = rest(cost, pool);
    assert forall|k: int| 0 <= k < 5 implies #[trigger] cost.pips.at(k) <= pool.at(k) by {
        assert(left.pips.at(k) == 0);
    }
}

impl Greedy {
    /// The held cost as the code adds it.
    fn keeping(&self) -> (cost: Cost)
        ensures
            cost@ == self.held(),
            cost@.total() <= 30_000_000_000,
    {
        let cost = Cost {
            generic: self.generic as usize,
            pips: Five {
                w: self.pips.w as usize,
                u: self.pips.u as usize,
                b: self.pips.b as usize,
                r: self.pips.r as usize,
                g: self.pips.g as usize,
            },
        };
        assert(cost@.pips =~= self.held().pips);
        cost
    }
}

/// The most that may be held back, or asked for later.
#[cfg(verus_only)]
pub const MOST_HELD: usize = 40_000_000_000;

/// The lands to pay with.
fn lands_for_of(seen: &Seen, source: Option<usize>) -> (lands: Vec<usize>)
    requires
        ready(*seen),
        source matches Some(i) ==> i < mine(seen.sight()).battlefield.len(),
    ensures
        nats(lands@) == lands_for(
            seen.sight(),
            match source {
                Some(i) => Some(i as int),
                None => None,
            },
        ),
        lands@.len() == seen.game.catalog.cards@.len(),
        total(nats(lands@)) <= MOST_CARDS,
{
    proof {
        lemma_mine(*seen);
    }
    let (k, _) = seen.seats();
    let cards = seen.game.catalog.cards.as_slice();
    let made = colours(cards);
    let field = seen.game.seats[k].battlefield.as_slice();
    assert forall|i: int| 0 <= i < field@.len() implies (#[trigger] field@[i]).card < cards@.len() by {
        assert(mine(seen.sight()).battlefield[i] == permanent(field@[i]));
    }
    lands_of(cards, made.as_slice(), field, source)
}

/// Whether `cost` can be paid now, leaving what is held payable.
fn can_pay_now(held: Cost, seen: &Seen, cost: Cost, source: Option<usize>) -> (can: bool)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        cost@.total() <= 1_000_000_000,
        source matches Some(i) ==> i < mine(seen.sight()).battlefield.len(),
    ensures
        can == can_pay(
            held@,
            seen.sight(),
            cost@,
            match source {
                Some(i) => Some(i as int),
                None => None,
            },
        ),
{
    proof {
        lemma_mine(*seen);
    }
    let (k, _) = seen.seats();
    let lands = lands_for_of(seen, source);
    let made = colours(seen.game.catalog.cards.as_slice());
    let with = add_costs(left_over(cost, seen.game.seats[k].pool), held);
    payable_by(made.as_slice(), lands.as_slice(), with)
}

/// The next move towards a use that costs `cost`.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
fn toward_of(
    held: Cost,
    seen: &Seen,
    cost: Cost,
    later: Cost,
    source: Option<usize>,
    deed: Deal,
) -> (m: Action)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        later@.total() <= MOST_HELD,
        cost@.total() <= 1_000_000_000,
        source matches Some(i) ==> i < mine(seen.sight()).battlefield.len(),
    ensures
        m@ == toward(
            held@,
            seen.sight(),
            cost@,
            later@,
            match source {
                Some(i) => Some(i as int),
                None => None,
            },
            deed@,
        ),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost from = match source {
        Some(i) => Some(i as int),
        None => None,
    };
    let (k, _) = seen.seats();
    let pool = seen.game.seats[k].pool;
    let left = left_over(cost, pool);
    if total_of(left) == 0 {
        let spend = spending_of(pool, cost);
        return match deed {
            Deal::Cast(card, target) => Action::Cast(card, spend, target),
            Deal::Activate(number, ability, target) => Action::Activate(
                number,
                ability,
                spend,
                target,
            ),
        };
    }
    let colour = wanted_colour_of(left);
    let lands = lands_for_of(seen, source);
    let cards = seen.game.catalog.cards.as_slice();
    let made = colours(cards);
    let wanting = add_costs(add_costs(left, later), held);
    proof {
        if colour is None {
            reveal_with_fuel(wanted_colour, 6);
        }
    }
    let after = less_of(wanting, colour);
    let ghost k5 = match colour {
        Some(c) => Some(c as int),
        None => None,
    };
    let ghost good = |c: int| serves(colours_of(v.game.cards), nats(lands@), k5, after@, c);
    assert(k5 == wanted_colour(left@, 0));
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < cards.len()
        invariant
            ready(*seen),
            marks@.len() <= cards@.len(),
            cards@ == seen.game.catalog.cards@,
            v == seen.sight(),
            made@ == colours_of(faces_of(cards@)),
            lands@.len() == cards@.len(),
            total(nats(lands@)) <= MOST_CARDS,
            after@.total() <= 3 * MOST_HELD,
            colour matches Some(c) ==> c < 5,
            k5 == match colour {
                Some(c) => Some(c as int),
                None => None::<int>,
            },
            good == (|c: int| serves(colours_of(v.game.cards), nats(lands@), k5, after@, c)),
            forall|c: int| 0 <= c < marks@.len() ==> #[trigger] marks@[c] == good(c),
        decreases cards@.len() - marks@.len(),
    {
        let c = marks.len();
        let mut mark = lands[c] > 0 && match colour {
            Some(colour) => has_colour(made[c], colour),
            None => true,
        };
        assert(v.game.cards == faces_of(cards@));
        if mark {
            let mut fewer = vstd::slice::slice_to_vec(lands.as_slice());
            assert(fewer@ =~= lands@);
            fewer.set(c, lands[c] - 1);
            proof {
                assert(nats(fewer@) =~= one_fewer(nats(lands@), c as int));
                lemma_total_update(nats(lands@), c as int, (lands@[c as int] - 1) as nat);
            }
            mark = payable_by(made.as_slice(), fewer.as_slice(), after);
        }
        marks.push(mark);
    }
    proof {
        lemma_marked(marks@, cards@.len(), good);
    }
    let Some(c) = first_of(marks.as_slice()) else { return Action::Pass };
    let chosen = match colour {
        Some(colour) => colour,
        None => first_made_of(made[c]),
    };
    let field = seen.game.seats[k].battlefield.as_slice();
    let ghost all = mine(v).battlefield;
    let ghost free = |i: int| !all[i].tapped && all[i].card == c && from != Some(i);
    let mut open: Vec<bool> = Vec::new();
    while open.len() < field.len()
        invariant
            open@.len() <= field@.len(),
            all == field_of(field@),
            from == match source {
                Some(i) => Some(i as int),
                None => None::<int>,
            },
            free == (|i: int| !all[i].tapped && all[i].card == c && from != Some(i)),
            forall|i: int| 0 <= i < open@.len() ==> #[trigger] open@[i] == free(i),
        decreases field@.len() - open@.len(),
    {
        let i = open.len();
        let p = field[i];
        assert(all[i as int] == permanent(p));
        let is_source = match source {
            Some(s) => s == i,
            None => false,
        };
        open.push(!p.tapped && p.card == c && !is_source);
    }
    proof {
        lemma_marked(open@, all.len(), free);
        lemma_serves(v, source, lands@, k5, after@, c as int, chosen as int);
    }
    let found = first_of(open.as_slice());
    proof {
        if found is None {
            let j = choose|j: int|
                0 <= j < all.len() && !(#[trigger] all[j]).tapped && all[j].card == c && (
                source matches Some(s) ==> s != j);
            assert(free(j));
            assert(!open@[j]);
        }
    }
    let i = found.unwrap();
    let ability = mana_ability_of(&cards[c], chosen).unwrap();
    assert(all[i as int] == permanent(field@[i as int]));
    let none = Five { w: 0usize, u: 0, b: 0, r: 0, g: 0 };
    assert(widen(none) =~= no_mana());
    Action::Activate(field[i].number, ability, none, None)
}

// Spec: PLAY-1, only legal moves are made.
// Why: marks of what holds pick the first that holds.
pub proof fn lemma_marked(marks: Seq<bool>, n: nat, holds: spec_fn(int) -> bool)
    requires
        marks.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] marks[i] == holds(i),
    ensures
        first(n, |j: int| marks[j]) == first(n, holds),
{
    let marked = |j: int| marks[j];
    assert(Seq::new(
        n,
        |i: int|
            if marked(i) {
                Some(Seq::<int>::empty())
            } else {
                None
            },
    ) =~= Seq::new(
        n,
        |i: int|
            if holds(i) {
                Some(Seq::<int>::empty())
            } else {
                None
            },
    ));
}

// Spec: MANA-1.1, a cast is paid.
// Why: the land chosen is on the battlefield, untapped, with the ability.
proof fn lemma_serves(
    v: Sight,
    source: Option<usize>,
    lands: Seq<usize>,
    k: Option<int>,
    after: ManaCost,
    c: int,
    colour: int,
)
    requires
        0 <= c < v.game.cards.len(),
        lands.len() == v.game.cards.len(),
        nats(lands) == lands_for(
            v,
            match source {
                Some(i) => Some(i as int),
                None => None,
            },
        ),
        source matches Some(i) ==> i < mine(v).battlefield.len(),
        serves(colours_of(v.game.cards), nats(lands), k, after, c),
        match k {
            Some(k) => colour == k && 0 <= k < 5,
            None => colour == first_made(makes(v.game.cards[c]), 0),
        },
    ensures
        mana_ability(v.game.cards[c], colour) is Some,
        exists|i: int|
            0 <= i < mine(v).battlefield.len() && !(#[trigger] mine(v).battlefield[i]).tapped
                && mine(v).battlefield[i].card == c && (source matches Some(s) ==> s != i),
{
    let all = mine(v).battlefield;
    let used = match source {
        Some(i) => all.update(i as int, Permanent { tapped: true, ..all[i as int] }),
        None => all,
    };
    assert(nats(lands)[c] > 0);
    let found = used.filter(untapped_card(c));
    assert(v.game.cards[c].kind is Land && meets(makes(v.game.cards[c]), any_colour()));
    assert(found.len() > 0);
    used.lemma_filter_pred(untapped_card(c), 0);
    assert(found.contains(found[0]));
    used.lemma_filter_contains_rev(untapped_card(c), found[0]);
    let i = choose|i: int| 0 <= i < used.len() && used[i] == found[0];
    assert(!used[i].tapped && used[i].card == c);
    assert(all[i] == used[i]);
    reveal_with_fuel(first_made, 6);
    let made = makes(v.game.cards[c]);
    assert(made.at(0) == made.w && made.at(1) == made.u && made.at(2) == made.b);
    assert(made.at(3) == made.r && made.at(4) == made.g);
}

// ---- Which instant, which ability. ----

/// What an instant's effect is wanted for.
#[derive(Clone, Copy)]
pub enum Wish {
    /// To deal the opponent's last damage.
    Kills(usize),
    /// To destroy or kill a creature.
    Removes,
    Pumps,
    Damages,
}

/// What an ability is wanted for.
#[derive(Clone, Copy)]
pub enum Need {
    Kills(usize),
    /// To kill a creature, by sacrificing one.
    Throws,
}

pub open spec fn wished(v: Sight, wish: Wish, e: Effect) -> bool {
    match wish {
        Wish::Kills(life) => e matches Effect::Damage(n) && n >= life,
        Wish::Removes => victim(v, e) is Some,
        Wish::Pumps => e is Pump,
        Wish::Damages => e is Damage,
    }
}

pub open spec fn needed_by(v: Sight, need: Need, a: Ability) -> bool {
    match need {
        Need::Kills(life) => a.effect matches Effect::Damage(n) && n >= life,
        Need::Throws => a.cost.contains(Part::Sacrifice) && a.effect is Damage && victim(
            v,
            a.effect,
        ) is Some,
    }
}

/// Whether the effect destroys or can kill the permanent.
fn hits_it(seen: &Seen, effect: Deed, p: Permanent<usize>) -> (does: bool)
    requires
        ready(*seen),
        p.damage <= 20 + 20 * 6 * MOST_CARDS,
        p.bonus_toughness <= MOST_POWER,
        small(effect@),
        p.card < seen.game.catalog.cards@.len(),
    ensures
        does == hits(state_of(seen.game).cards, effect@, permanent(p)),
{
    let cards = seen.game.catalog.cards.as_slice();
    let card = &cards[p.card];
    assert(faces_of(cards@)[p.card as int] == card@);
    let may = matches!(card.kind, Kind::Creature) && match effect {
        Deed::Destroy(nonblack) => !(nonblack && card.colors.b),
        _ => !matches!(effect, Deed::AddMana(_)),
    };
    may && match effect {
        Deed::Damage(n) => p.damage + n >= card.toughness + p.bonus_toughness,
        Deed::Destroy(_) => true,
        _ => false,
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: the keys the program lists are those `pick` ranges over.
proof fn lemma_pick(
    field: Seq<Permanent<nat>>,
    holds: spec_fn(Permanent<nat>) -> bool,
    key: spec_fn(Permanent<nat>) -> Seq<int>,
    wanted: Seq<Option<Seq<int>>>,
)
    requires
        wanted.len() == field.len(),
        forall|i: int|
            0 <= i < field.len() ==> #[trigger] wanted[i] == if holds(field[i]) {
                Some(key(field[i]))
            } else {
                None
            },
    ensures
        pick(field, holds, key) == least(wanted),
{
    assert(Seq::new(
        field.len(),
        |i: int|
            if holds(field[i]) {
                Some(key(field[i]))
            } else {
                None
            },
    ) =~= wanted);
}

/// The place of the strongest creature of the opponent that the effect hits.
fn victim_of(seen: &Seen, effect: Deed) -> (found: Option<usize>)
    requires
        ready(*seen),
        small(effect@),
    ensures
        match found {
            Some(i) => victim(seen.sight(), effect@) == Some(i as int) && i < theirs(
                seen.sight(),
            ).battlefield.len(),
            None => victim(seen.sight(), effect@) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost cards = v.game.cards;
    let ghost other = theirs(v).battlefield;
    let (_, j) = seen.seats();
    let field = seen.game.seats[j].battlefield.as_slice();
    let ghost wanted = Seq::new(
        other.len(),
        |i: int|
            if hits(cards, effect@, other[i]) {
                Some(strongest_first(cards)(other[i]))
            } else {
                None
            },
    );
    let mut keys: Vec<Option<Vec<i128>>> = Vec::new();
    while keys.len() < field.len()
        invariant
            ready(*seen),
            small(effect@),
            j == 1 - place(seen.me),
            field@ == seen.game.seats@[j as int].battlefield@,
            other == field_of(field@),
            cards == state_of(seen.game).cards,
            wanted == Seq::new(
                other.len(),
                |i: int|
                    if hits(cards, effect@, other[i]) {
                        Some(strongest_first(cards)(other[i]))
                    } else {
                        None
                    },
            ),
            keys@.len() <= field@.len(),
            keys_of(keys@) == wanted.take(keys@.len() as int),
        decreases field@.len() - keys@.len(),
    {
        let i = keys.len();
        let p = field[i];
        assert(other[i as int] == permanent(p));
        assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[j as int].battlefield@[i as int]));
        assert(seen.game.seats@[j as int].battlefield@[i as int].damage <= 20 + 20 * 6 * MOST_CARDS);
        let key = if hits_it(seen, effect, p) {
            let power = seen.game.catalog.cards[p.card].power + p.bonus_power;
            assert(state_of(seen.game).cards[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
            let key = vec![-(power as i128), p.card as i128, p.number as i128];
            assert(ints(key@) =~= strongest_first(cards)(other[i as int]));
            Some(key)
        } else {
            None
        };
        let ghost had = keys@;
        keys.push(key);
        assert(keys_of(keys@) =~= wanted.take(keys@.len() as int)) by {
            assert(keys_of(keys@) =~= keys_of(had).push(keys_of(keys@).last()));
        }
    }
    assert(wanted.take(keys@.len() as int) =~= wanted);
    proof {
        lemma_least(wanted);
        let effect = effect@;
        let holds = |p: Permanent<nat>| hits(cards, effect, p);
        lemma_pick(other, holds, strongest_first(cards), wanted);
    }
    least_of(keys.as_slice())
}

fn suits_wish(seen: &Seen, wish: Wish, effect: Deed) -> (does: bool)
    requires
        ready(*seen),
        small(effect@),
    ensures
        does == wished(seen.sight(), wish, effect@),
{
    match wish {
        Wish::Kills(life) => match effect {
            Deed::Damage(n) => n >= life,
            _ => false,
        },
        Wish::Removes => victim_of(seen, effect).is_some(),
        Wish::Pumps => matches!(effect, Deed::Pump(..)),
        Wish::Damages => matches!(effect, Deed::Damage(_)),
    }
}

/// An instant held that serves the wish and can be paid: the first in card
/// order.
fn instant_of(
    held: Cost,
    seen: &Seen,
    wish: Wish,
    Ghost(suits): Ghost<spec_fn(Effect) -> bool>,
) -> (found: Option<usize>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        forall|e: Effect| #[trigger] suits(e) == wished(seen.sight(), wish, e),
    ensures
        match found {
            Some(c) => instant(held@, seen.sight(), suits) == Some(c as int) && c
                < seen.game.catalog.cards@.len(),
            None => instant(held@, seen.sight(), suits) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, _) = seen.seats();
    let cards = seen.game.catalog.cards.as_slice();
    let hand = seen.game.seats[k].hand.as_slice();
    let ghost good = |c: int|
        faces[c].kind is Instant && copies_in(mine(v).hand, c as nat) > 0 && (
        faces[c].effect matches Some(e) && suits(e)) && can_pay(held@, v, faces[c].cost, None);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < cards.len()
        invariant
            ready(*seen),
            held@.total() <= MOST_HELD,
            forall|e: Effect| #[trigger] suits(e) == wished(seen.sight(), wish, e),
            v == seen.sight(),
            faces == faces_of(cards@),
            cards@ == seen.game.catalog.cards@,
            hand_of(hand@) == mine(v).hand,
            good == (|c: int|
                faces[c].kind is Instant && copies_in(mine(v).hand, c as nat) > 0 && (
                faces[c].effect matches Some(e) && suits(e)) && can_pay(
                    held@,
                    v,
                    faces[c].cost,
                    None,
                )),
            marks@.len() <= cards@.len(),
            forall|c: int| 0 <= c < marks@.len() ==> #[trigger] marks@[c] == good(c),
        decreases cards@.len() - marks@.len(),
    {
        let c = marks.len();
        let card = &cards[c];
        assert(faces[c as int] == card@);
        assert(tame(faces));
        assert(faces[c as int].cost.total() <= MOST_COST);
        let mark = matches!(card.kind, Kind::Instant) && copies_held(hand, c) > 0 && card.effect.is_some()
            && suits_wish(seen, wish, card.effect.unwrap()) && can_pay_now(held, seen, card.cost, None);
        marks.push(mark);
    }
    proof {
        lemma_marked(marks@, faces.len(), good);
    }
    first_of(marks.as_slice())
}

/// Whether the permanent at `i` can give what a cost asks for.
fn gives_it(seen: &Seen, cost: &[Item], i: usize) -> (does: bool)
    requires
        ready(*seen),
        i < mine(seen.sight()).battlefield.len(),
    ensures
        does == gives(
            state_of(seen.game).cards,
            mine(seen.sight()).battlefield,
            i as int,
            parts(cost@),
        ),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost all = parts(cost@);
    let mut taps: usize = 0;
    let mut sacrifices: usize = 0;
    let mut j = 0;
    assert(all.take(0) =~= Seq::empty());
    while j < cost.len()
        invariant
            j <= cost@.len(),
            all == parts(cost@),
            taps == taps_in(all.take(j as int)),
            sacrifices == sacrifices_in(all.take(j as int)),
            taps <= j,
            sacrifices <= j,
        decreases cost@.len() - j,
    {
        assert(all.take(j + 1).drop_last() =~= all.take(j as int));
        assert(all[j as int] == cost@[j as int]@);
        match cost[j] {
            Item::Tap => taps += 1,
            Item::Sacrifice => sacrifices += 1,
            Item::Mana(_) => {},
        }
        j += 1;
    }
    assert(all.take(j as int) =~= all);
    if taps > 1 || sacrifices > 1 {
        return false;
    }
    if taps == 1 {
        let (k, _) = seen.seats();
        let p = seen.game.seats[k].battlefield[i];
        assert(mine(seen.sight()).battlefield[i as int] == permanent(p));
        assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[k as int].battlefield@[i as int]));
        let card = &seen.game.catalog.cards[p.card];
        assert(state_of(seen.game).cards[p.card as int] == card@);
        !p.tapped && (!matches!(card.kind, Kind::Creature) || p.since_turn_began)
    } else {
        true
    }
}

/// The mana a cost asks for, in all its parts.
fn mana_in_of(cost: &[Item]) -> (mana: Cost)
    requires
        mana_in(parts(cost@)).total() <= 1_000_000_000,
    ensures
        mana@ == mana_in(parts(cost@)),
{
    let ghost all = parts(cost@);
    let mut sum = NOTHING;
    let mut j = 0;
    proof {
        lemma_nothing();
        assert(all.take(0) =~= Seq::empty());
    }
    while j < cost.len()
        invariant
            j <= cost@.len(),
            all == parts(cost@),
            mana_in(all).total() <= 1_000_000_000,
            sum@ == mana_in(all.take(j as int)),
        decreases cost@.len() - j,
    {
        assert(all.take(j + 1).drop_last() =~= all.take(j as int));
        assert(all[j as int] == cost@[j as int]@);
        proof {
            lemma_mana_in_grows(all, j as int);
            lemma_mana_in_grows(all, j + 1);
        }
        if let Item::Mana(mana) = cost[j] {
            sum = add_costs(sum, mana);
        }
        j += 1;
    }
    assert(all.take(j as int) =~= all);
    sum
}

fn asks_sacrifice(cost: &[Item]) -> (does: bool)
    ensures
        does == parts(cost@).contains(Part::Sacrifice),
{
    let ghost all = parts(cost@);
    let mut j = 0;
    while j < cost.len()
        invariant
            j <= cost@.len(),
            all == parts(cost@),
            forall|i: int| 0 <= i < j ==> #[trigger] all[i] != Part::Sacrifice,
        decreases cost@.len() - j,
    {
        assert(all[j as int] == cost@[j as int]@);
        if matches!(cost[j], Item::Sacrifice) {
            return true;
        }
        j += 1;
    }
    false
}

/// The first ability of my permanent at `i` that serves the need and can be
/// used now.
fn usable_of(
    held: Cost,
    seen: &Seen,
    i: usize,
    need: Need,
    Ghost(suits): Ghost<spec_fn(Ability) -> bool>,
) -> (found: Option<usize>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        i < mine(seen.sight()).battlefield.len(),
        forall|a: Ability| #[trigger] suits(a) == needed_by(seen.sight(), need, a),
    ensures
        ({
            let card = mine(seen.sight()).battlefield[i as int].card as int;
            match found {
                Some(a) => usable(held@, seen.sight(), i as int, suits) == Some(a as int) && a
                    < state_of(seen.game).cards[card].abilities.len() && suits(
                    state_of(seen.game).cards[card].abilities[a as int],
                ),
                None => usable(held@, seen.sight(), i as int, suits) is None,
            }
        }),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost field = mine(v).battlefield;
    let ghost faces = v.game.cards;
    let (k, _) = seen.seats();
    let p = seen.game.seats[k].battlefield[i];
    assert(field[i as int] == permanent(p));
    assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[k as int].battlefield@[i as int]));
    let card = &seen.game.catalog.cards[p.card];
    assert(faces[p.card as int] == card@);
    let ghost abilities = card@.abilities;
    let ghost good = |a: int|
        suits(abilities[a]) && gives(faces, field, i as int, abilities[a].cost) && can_pay(
            held@,
            v,
            mana_in(abilities[a].cost),
            Some(i as int),
        );
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < card.abilities.len()
        invariant
            ready(*seen),
            held@.total() <= MOST_HELD,
            forall|a: Ability| #[trigger] suits(a) == needed_by(seen.sight(), need, a),
            v == seen.sight(),
            field == mine(v).battlefield,
            faces == state_of(seen.game).cards,
            i < field.len(),
            p.card < faces.len(),
            faces[p.card as int] == card@,
            abilities == card@.abilities,
            good == (|a: int|
                suits(abilities[a]) && gives(faces, field, i as int, abilities[a].cost) && can_pay(
                    held@,
                    v,
                    mana_in(abilities[a].cost),
                    Some(i as int),
                )),
            marks@.len() <= card.abilities@.len(),
            forall|a: int| 0 <= a < marks@.len() ==> #[trigger] marks@[a] == good(a),
        decreases card.abilities@.len() - marks@.len(),
    {
        let a = marks.len();
        let skill = &card.abilities[a];
        assert(abilities[a as int] == skill@);
        assert(tame(faces));
        assert(small(faces[p.card as int].abilities[a as int].effect));
        assert(mana_in(faces[p.card as int].abilities[a as int].cost).total() <= 1_000_000_000);
        let wanted = match need {
            Need::Kills(life) => match skill.effect {
                Deed::Damage(n) => n >= life,
                _ => false,
            },
            Need::Throws => asks_sacrifice(skill.cost.as_slice()) && matches!(
                skill.effect,
                Deed::Damage(_)
            ) && victim_of(seen, skill.effect).is_some(),
        };
        let mark = wanted && gives_it(seen, skill.cost.as_slice(), i) && can_pay_now(
            held,
            seen,
            mana_in_of(skill.cost.as_slice()),
            Some(i),
        );
        marks.push(mark);
    }
    proof {
        lemma_marked(marks@, abilities.len(), good);
        lemma_first(abilities.len(), good);
    }
    first_of(marks.as_slice())
}

/// The keys of my permanents that can be used now, or of my creatures only.
pub open spec fn sources(
    held: ManaCost,
    v: Sight,
    creatures: bool,
    suits: spec_fn(Ability) -> bool,
) -> Seq<Option<Seq<int>>> {
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    Seq::new(
        field.len(),
        |i: int|
            if (if creatures {
                is_creature(cards, field[i])
            } else {
                field[i].card < cards.len()
            }) && usable(held, v, i, suits) is Some {
                Some(by_card()(field[i]))
            } else {
                None
            },
    )
}

/// The first of my permanents, in card order, with an ability that serves the
/// need; with `creatures`, only creatures.
fn source_of(
    held: Cost,
    seen: &Seen,
    need: Need,
    creatures: bool,
    Ghost(suits): Ghost<spec_fn(Ability) -> bool>,
) -> (found: Option<usize>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        forall|a: Ability| #[trigger] suits(a) == needed_by(seen.sight(), need, a),
    ensures
        ({
            let v = seen.sight();
            let keys = sources(held@, v, creatures, suits);
            match found {
                Some(i) => least(keys) == Some(i as int) && i < mine(v).battlefield.len() && usable(
                    held@,
                    v,
                    i as int,
                    suits,
                ) is Some,
                None => least(keys) is None,
            }
        }),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost field = mine(v).battlefield;
    let ghost faces = v.game.cards;
    let (k, _) = seen.seats();
    let mine_now = seen.game.seats[k].battlefield.as_slice();
    let ghost wanted = Seq::new(
        field.len(),
        |i: int|
            if (if creatures {
                is_creature(faces, field[i])
            } else {
                field[i].card < faces.len()
            }) && usable(held@, v, i, suits) is Some {
                Some(by_card()(field[i]))
            } else {
                None
            },
    );
    let mut keys: Vec<Option<Vec<i128>>> = Vec::new();
    while keys.len() < mine_now.len()
        invariant
            ready(*seen),
            held@.total() <= MOST_HELD,
            forall|a: Ability| #[trigger] suits(a) == needed_by(seen.sight(), need, a),
            v == seen.sight(),
            field == mine(v).battlefield,
            field == field_of(mine_now@),
            faces == state_of(seen.game).cards,
            faces == faces_of(seen.game.catalog.cards@),
            wanted == Seq::new(
                field.len(),
                |i: int|
                    if (if creatures {
                        is_creature(faces, field[i])
                    } else {
                        field[i].card < faces.len()
                    }) && usable(held@, v, i, suits) is Some {
                        Some(by_card()(field[i]))
                    } else {
                        None
                    },
            ),
            keys@.len() <= mine_now@.len(),
            keys_of(keys@) == wanted.take(keys@.len() as int),
        decreases mine_now@.len() - keys@.len(),
    {
        let i = keys.len();
        let p = mine_now[i];
        assert(field[i as int] == permanent(p));
        let eligible = p.card < seen.game.catalog.cards.len() && (!creatures || matches!(
            seen.game.catalog.cards[p.card].kind,
            Kind::Creature
        ));
        assert(p.card < faces.len() ==> faces[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
        let key = if eligible && usable_of(held, seen, i, need, Ghost(suits)).is_some() {
            let key = vec![p.card as i128, p.number as i128];
            assert(ints(key@) =~= by_card()(field[i as int]));
            Some(key)
        } else {
            None
        };
        let ghost had = keys@;
        keys.push(key);
        assert(keys_of(keys@) =~= wanted.take(keys@.len() as int)) by {
            assert(keys_of(keys@) =~= keys_of(had).push(keys_of(keys@).last()));
        }
    }
    assert(wanted.take(keys@.len() as int) =~= wanted);
    proof {
        lemma_least(wanted);
    }
    least_of(keys.as_slice())
}

/// The move towards using `ability` of my permanent at `i`.
fn using_of(held: Cost, seen: &Seen, i: usize, ability: usize, target: Target<usize>) -> (m: Action)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        i < mine(seen.sight()).battlefield.len(),
        ability < state_of(seen.game).cards[mine(seen.sight()).battlefield[i as int].card as int].abilities.len(),
    ensures
        m@ == using(
            held@,
            seen.sight(),
            i as int,
            ability as int,
            target_in(Some(target))->0,
        ),
{
    proof {
        lemma_mine(*seen);
        lemma_nothing();
    }
    let (k, _) = seen.seats();
    let p = seen.game.seats[k].battlefield[i];
    assert(mine(seen.sight()).battlefield[i as int] == permanent(p));
    assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[k as int].battlefield@[i as int]));
    let card = &seen.game.catalog.cards[p.card];
    let ghost faces = state_of(seen.game).cards;
    assert(faces[p.card as int] == card@);
    assert(card@.abilities[ability as int] == card.abilities@[ability as int]@);
    assert(tame(faces));
    assert(mana_in(faces[p.card as int].abilities[ability as int].cost).total() <= 1_000_000_000);
    let cost = mana_in_of(card.abilities[ability].cost.as_slice());
    toward_of(
        held,
        seen,
        cost,
        NOTHING,
        Some(i),
        Deal::Activate(p.number, ability, Some(target)),
    )
}

/// The move towards casting the instant `c`.
fn casting_of(held: Cost, seen: &Seen, c: usize, target: Option<Target<usize>>) -> (m: Action)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        c < seen.game.catalog.cards@.len(),
    ensures
        m@ == casting(held@, seen.sight(), c as int, target_in(target)),
{
    proof {
        lemma_mine(*seen);
        lemma_nothing();
    }
    let card = &seen.game.catalog.cards[c];
    let ghost faces = state_of(seen.game).cards;
    assert(faces[c as int] == card@);
    assert(tame(faces));
    assert(faces[c as int].cost.total() <= MOST_COST);
    toward_of(held, seen, card.cost, NOTHING, None, Deal::Cast(c, target))
}

// ---- The steps with priority. ----

/// The creature target in place `i` of the field of seat `k`.
fn creature_in(seen: &Seen, k: usize, i: usize) -> (target: Target<usize>)
    requires
        ready(*seen),
        k < 2,
        i < seen.game.seats@[k as int].battlefield@.len(),
    ensures
        target_in(Some(target))->0 == creature_at(
            field_of(seen.game.seats@[k as int].battlefield@),
            i as int,
        ),
{
    Target::Creature(seen.game.seats[k].battlefield[i].number)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
fn finish_of(held: Cost, seen: &Seen) -> (m: Option<Action>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
    ensures
        match m {
            Some(m) => finish(held@, seen.sight()) == Some(m@),
            None => finish(held@, seen.sight()) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let (_, j) = seen.seats();
    let life = seen.game.seats[j].life;
    let ghost last = theirs(v).life;
    let ghost kills = |e: Effect| e matches Effect::Damage(n) && n >= last;
    let face: Target<usize> = Target::Player(seen.me.other());
    match instant_of(held, seen, Wish::Kills(life), Ghost(kills)) {
        Some(c) => Some(casting_of(held, seen, c, Some(face))),
        None => {
            let ghost suits = |a: Ability| kills(a.effect);
            let found = source_of(held, seen, Need::Kills(life), false, Ghost(suits));
            proof {
                let cards = v.game.cards;
                let field = mine(v).battlefield;
                let held = held@;
                assert(Seq::new(
                    field.len(),
                    |i: int|
                        if field[i].card < cards.len() && usable(held, v, i, suits) is Some {
                            Some(by_card()(field[i]))
                        } else {
                            None
                        },
                ) =~= sources(held, v, false, suits));
            }
            match found {
                Some(i) => {
                    let a = usable_of(held, seen, i, Need::Kills(life), Ghost(suits)).unwrap();
                    Some(using_of(held, seen, i, a, face))
                },
                None => None,
            }
        },
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
fn remove_of(held: Cost, seen: &Seen) -> (m: Option<Action>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
    ensures
        match m {
            Some(m) => remove(held@, seen.sight()) == Some(m@),
            None => remove(held@, seen.sight()) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, j) = seen.seats();
    let ghost wished_for = |e: Effect| victim(v, e) is Some;
    match instant_of(held, seen, Wish::Removes, Ghost(wished_for)) {
        Some(c) => {
            let card = &seen.game.catalog.cards[c];
            assert(faces[c as int] == card@);
            assert(tame(faces));
            proof {
                lemma_instant(held@, v, wished_for);
            }
            let effect = card.effect.unwrap();
            let i = victim_of(seen, effect).unwrap();
            Some(casting_of(held, seen, c, Some(creature_in(seen, j, i))))
        },
        None => {
            let ghost suits = |a: Ability|
                a.cost.contains(Part::Sacrifice) && a.effect is Damage && victim(v, a.effect)
                    is Some;
            let found = source_of(held, seen, Need::Throws, true, Ghost(suits));
            proof {
                let field = mine(v).battlefield;
                let ours = Seq::new(
                    field.len(),
                    |i: int|
                        if is_creature(faces, field[i]) && usable(held@, v, i, suits) is Some {
                            Some(by_card()(field[i]))
                        } else {
                            None
                        },
                );
                assert(ours =~= sources(held@, v, true, suits));
                assert(found matches Some(i) ==> least(ours) == Some(i as int));
                assert(found is None ==> least(ours) is None);
            }
            match found {
                Some(i) => {
                    let a = usable_of(held, seen, i, Need::Throws, Ghost(suits)).unwrap();
                    let p = seen.game.seats[k].battlefield[i];
                    assert(mine(v).battlefield[i as int] == permanent(p));
                    assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[k as int].battlefield@[i as int]));
                    let card = &seen.game.catalog.cards[p.card];
                    assert(faces[p.card as int] == card@);
                    assert(card@.abilities[a as int] == card.abilities@[a as int]@);
                    assert(tame(faces));
                    assert(small(faces[p.card as int].abilities[a as int].effect));
                    let effect = card.abilities[a].effect;
                    let at = victim_of(seen, effect).unwrap();
                    Some(using_of(held, seen, i, a, creature_in(seen, j, at)))
                },
                None => None,
            }
        },
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: the instant chosen is one the strategy wishes for.
pub proof fn lemma_instant(held: ManaCost, v: Sight, suits: spec_fn(Effect) -> bool)
    ensures
        instant(held, v, suits) matches Some(c) ==> {
            let cards = v.game.cards;
            &&& 0 <= c < cards.len()
            &&& cards[c].kind is Instant
            &&& copies_in(mine(v).hand, c as nat) > 0
            &&& cards[c].effect matches Some(e) && suits(e)
            &&& can_pay(held, v, cards[c].cost, None)
        },
{
    let cards = v.game.cards;
    lemma_first(
        cards.len(),
        |c: int|
            cards[c].kind is Instant && copies_in(mine(v).hand, c as nat) > 0 && (
            cards[c].effect matches Some(e) && suits(e)) && can_pay(held, v, cards[c].cost, None),
    );
}

// Spec: PLAY-1, only legal moves are made.
// Why: the first that holds, holds.
pub proof fn lemma_first(n: nat, holds: spec_fn(int) -> bool)
    ensures
        first(n, holds) matches Some(i) ==> 0 <= i < n && holds(i),
{
    lemma_least(
        Seq::new(
            n,
            |i: int|
                if holds(i) {
                    Some(Seq::<int>::empty())
                } else {
                    None
                },
        ),
    );
}

fn any_marked(marks: &[bool]) -> (any: bool)
    ensures
        any == exists|i: int| 0 <= i < marks@.len() && #[trigger] marks@[i],
{
    let mut i = 0;
    while i < marks.len()
        invariant
            i <= marks@.len(),
            forall|j: int| 0 <= j < i ==> !#[trigger] marks@[j],
        decreases marks@.len() - i,
    {
        if marks[i] {
            return true;
        }
        i += 1;
    }
    false
}

/// The marks of my permanents that may attack, or of the opponent's untapped
/// creatures.
fn ready_creatures(seen: &Seen, k: usize, to_attack: bool) -> (marks: Vec<bool>)
    requires
        ready(*seen),
        k < 2,
    ensures
        ({
            let field = field_of(seen.game.seats@[k as int].battlefield@);
            let cards = state_of(seen.game).cards;
            &&& marks@.len() == field.len()
            &&& forall|i: int|
                0 <= i < field.len() ==> #[trigger] marks@[i] == if to_attack {
                    may_attack(cards, field[i])
                } else {
                    is_creature(cards, field[i]) && !field[i].tapped
                }
        }),
{
    let ghost all = field_of(seen.game.seats@[k as int].battlefield@);
    let ghost faces = state_of(seen.game).cards;
    let field = seen.game.seats[k].battlefield.as_slice();
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            ready(*seen),
            all == field_of(field@),
            faces == faces_of(seen.game.catalog.cards@),
            marks@.len() <= field@.len(),
            forall|i: int|
                0 <= i < marks@.len() ==> #[trigger] marks@[i] == if to_attack {
                    may_attack(faces, all[i])
                } else {
                    is_creature(faces, all[i]) && !all[i].tapped
                },
        decreases field@.len() - marks@.len(),
    {
        let p = field[marks.len()];
        assert(all[marks@.len() as int] == permanent(p));
        let creature = p.card < seen.game.catalog.cards.len() && matches!(
            seen.game.catalog.cards[p.card].kind,
            Kind::Creature
        );
        assert(p.card < faces.len() ==> faces[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
        let mark = creature && !p.tapped && (!to_attack || p.since_turn_began && matches!(
            p.combat,
            Combat::Idle
        ));
        marks.push(mark);
    }
    marks
}

fn clear_of(held: Cost, seen: &Seen) -> (m: Option<Action>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
    ensures
        match m {
            Some(m) => clear(held@, seen.sight()) == Some(m@),
            None => clear(held@, seen.sight()) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, j) = seen.seats();
    assert(v.game.stack.len() == seen.game.stack@.len());
    if !(seat_index(seen.game.active) == k && matches!(seen.game.phase, Phase::FirstMain)
        && seen.game.stack.is_empty()) {
        return None;
    }
    let attackers = ready_creatures(seen, k, true);
    let blockers = ready_creatures(seen, j, false);
    let some = any_marked(attackers.as_slice()) && any_marked(blockers.as_slice());
    proof {
        let field = mine(v).battlefield;
        let other = theirs(v).battlefield;
        assert((exists|i: int| 0 <= i < attackers@.len() && #[trigger] attackers@[i]) == (exists|
            i: int,
        |
            0 <= i < field.len() && may_attack(faces, #[trigger] field[i]))) by {
            if exists|i: int| 0 <= i < attackers@.len() && #[trigger] attackers@[i] {
                let i = choose|i: int| 0 <= i < attackers@.len() && #[trigger] attackers@[i];
                assert(may_attack(faces, field[i]));
            }
            if exists|i: int| 0 <= i < field.len() && may_attack(faces, #[trigger] field[i]) {
                let i = choose|i: int| 0 <= i < field.len() && may_attack(faces, #[trigger] field[i]);
                assert(attackers@[i]);
            }
        }
        assert((exists|i: int| 0 <= i < blockers@.len() && #[trigger] blockers@[i]) == (exists|
            i: int,
        |
            0 <= i < other.len() && is_creature(faces, #[trigger] other[i]) && !other[i].tapped)) by {
            if exists|i: int| 0 <= i < blockers@.len() && #[trigger] blockers@[i] {
                let i = choose|i: int| 0 <= i < blockers@.len() && #[trigger] blockers@[i];
                assert(is_creature(faces, other[i]) && !other[i].tapped);
            }
            if exists|i: int|
                0 <= i < other.len() && is_creature(faces, #[trigger] other[i]) && !other[i].tapped {
                let i = choose|i: int|
                    0 <= i < other.len() && is_creature(faces, #[trigger] other[i])
                        && !other[i].tapped;
                assert(blockers@[i]);
            }
        }
    }
    if some {
        remove_of(held, seen)
    } else {
        None
    }
}

fn answer_of(held: Cost, seen: &Seen) -> (m: Option<Action>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
    ensures
        match m {
            Some(m) => answer(held@, seen.sight()) == Some(m@),
            None => answer(held@, seen.sight()) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let (_, j) = seen.seats();
    let field = seen.game.seats[j].battlefield.as_slice();
    let ghost all = theirs(v).battlefield;
    let mut under = false;
    let mut i = 0;
    while i < field.len()
        invariant
            i <= field@.len(),
            all == field_of(field@),
            under == exists|x: int| 0 <= x < i && (#[trigger] all[x]).combat is Attacking,
        decreases field@.len() - i,
    {
        assert(all[i as int] == permanent(field@[i as int]));
        if matches!(field[i].combat, Combat::Attacking { .. }) {
            under = true;
        }
        i += 1;
    }
    assert(under == attacking(all));
    assert(v.game.stack.len() == seen.game.stack@.len());
    if !seen.game.stack.is_empty() || under {
        remove_of(held, seen)
    } else {
        None
    }
}

// ---- Which land. ----

/// Some creature of my deck, or those held together, could not be paid for.
fn land_wanted_of(queue: &[usize], seen: &Seen, made: &[Five<bool>], lands: &[usize]) -> (wanted: bool)
    requires
        ready(*seen),
        made@ == colours_of(state_of(seen.game).cards),
        lands@.len() == made@.len(),
        total(nats(lands@)) <= MOST_CARDS + 1,
        nats(lands@) == untapped_lands(state_of(seen.game).cards, mine(seen.sight()).battlefield),
        cards_of(queue@) == candidates(state_of(seen.game).cards, mine(seen.sight()).hand),
        queue@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
    ensures
        wanted == land_wanted(seen.sight()),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, _) = seen.seats();
    let cards = seen.game.catalog.cards.as_slice();
    let deck = seen.game.seats[k].deck.as_slice();
    let ghost mine_deck = mine(v).deck;
    assert(mine_deck == cards_of(deck@));
    let held = combined(cards, queue, 0);
    assert(cards_of(queue@).skip(0) =~= cards_of(queue@));
    if !payable_by(made, lands, held) {
        return true;
    }
    let mut c = 0;
    while c < cards.len()
        invariant
            faces == v.game.cards,
            nats(lands@) == untapped_lands(faces, mine(v).battlefield),
            ready(*seen),
            v == seen.sight(),
            faces == faces_of(cards@),
            cards@ == seen.game.catalog.cards@,
            made@ == colours_of(faces),
            lands@.len() == made@.len(),
            total(nats(lands@)) <= MOST_CARDS + 1,
            mine_deck == mine(v).deck,
            mine_deck == cards_of(deck@),
            c <= cards@.len(),
            forall|d: int|
                0 <= d < c ==> !((#[trigger] faces[d]).kind is Creature && d < mine_deck.len()
                    && mine_deck[d] > 0 && !payable(
                    colours_of(faces),
                    nats(lands@),
                    faces[d].cost,
                )),
        decreases cards@.len() - c,
    {
        assert(faces[c as int] == cards@[c as int]@);
        assert(tame(faces));
        assert(faces[c as int].cost.total() <= MOST_COST);
        if c < deck.len() && matches!(cards[c].kind, Kind::Creature) && deck[c] > 0 && !payable_by(
            made,
            lands,
            cards[c].cost,
        ) {
            assert(faces[c as int].kind is Creature && mine_deck[c as int] > 0);
            assert(!payable(colours_of(faces), nats(lands@), faces[c as int].cost));
            return true;
        }
        c += 1;
    }
    false
}

/// `a * (d + 1) + m`, with a land of card `land` counted as on the
/// battlefield.
fn worth_of(seen: &Seen, queue: &[usize], made: &[Five<bool>], lands: &[usize], land: usize) -> (worth: usize)
    requires
        ready(*seen),
        made@ == colours_of(state_of(seen.game).cards),
        lands@.len() == made@.len(),
        total(nats(lands@)) <= MOST_CARDS,
        nats(lands@) == untapped_lands(state_of(seen.game).cards, mine(seen.sight()).battlefield),
        cards_of(queue@) == candidates(state_of(seen.game).cards, mine(seen.sight()).hand),
        queue@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
        land < seen.game.catalog.cards@.len(),
    ensures
        worth == crate::strategy::worth(seen.sight(), land as nat),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let ghost field = mine(v).battlefield;
    let ghost more = field.push(arriving(0, land as nat));
    let (k, _) = seen.seats();
    let cards = seen.game.catalog.cards.as_slice();
    let hand = seen.game.seats[k].hand.as_slice();
    let mut after = vstd::slice::slice_to_vec(lands);
    assert(after@ =~= lands@);
    assert(faces[land as int] == cards@[land as int]@);
    assert(any_colour() == ANY);
    let counts = matches!(cards[land].kind, Kind::Land) && meet(made[land], ANY);
    proof {
        assert forall|c: int| 0 <= c < faces.len() implies #[trigger] more.filter(
            untapped_card(c),
        ).len() == field.filter(untapped_card(c)).len() + if c == land {
            1nat
        } else {
            0
        } by {
            lemma_filter_added(field, arriving(0, land as nat), untapped_card(c));
        }
        if counts {
            lemma_total_has(nats(lands@), land as int);
        }
    }
    if counts {
        after.set(land, lands[land] + 1);
    }
    proof {
        assert forall|c: int| 0 <= c < faces.len() implies #[trigger] nats(after@)[c]
            == untapped_lands(faces, more)[c] by {
            assert(more.filter(untapped_card(c)).len() == field.filter(untapped_card(c)).len() + if c
                == land {
                1nat
            } else {
                0
            });
            assert(nats(lands@)[c] == untapped_lands(faces, field)[c]);
        }
        assert(nats(after@) =~= untapped_lands(faces, more));
        if counts {
            lemma_total_update(nats(lands@), land as int, (lands@[land as int] + 1) as nat);
            assert(nats(after@) =~= nats(lands@).update(
                land as int,
                (lands@[land as int] + 1) as nat,
            ));
        } else {
            assert(after@ =~= lands@);
        }
    }
    let held = combined(cards, queue, 0);
    assert(cards_of(queue@).skip(0) =~= cards_of(queue@));
    // The creatures held that the lands could then pay for, one card at a time.
    let ghost good = |c: int|
        faces[c].kind is Creature && payable(colours_of(faces), nats(after@), faces[c].cost);
    let ghost each = Seq::new(
        faces.len(),
        |c: int|
            if good(c) {
                copies_in(mine(v).hand, c as nat)
            } else {
                0
            },
    );
    let mut a: usize = 0;
    let mut c = 0;
    proof {
        assert(each.take(0) =~= Seq::empty());
        lemma_count_bound(faces.len(), mine(v).hand, good);
    }
    while c < cards.len()
        invariant
            ready(*seen),
            faces == faces_of(cards@),
            cards@ == seen.game.catalog.cards@,
            made@ == colours_of(faces),
            after@.len() == made@.len(),
            total(nats(after@)) <= MOST_CARDS + 1,
            hand_of(hand@) == mine(v).hand,
            hand@.len() <= MOST_CARDS,
            good == (|c: int|
                faces[c].kind is Creature && payable(
                    colours_of(faces),
                    nats(after@),
                    faces[c].cost,
                )),
            each == Seq::new(
                faces.len(),
                |c: int|
                    if good(c) {
                        copies_in(mine(v).hand, c as nat)
                    } else {
                        0
                    },
            ),
            total(each) <= hand@.len(),
            c <= cards@.len(),
            a == total(each.take(c as int)),
        decreases cards@.len() - c,
    {
        assert(faces[c as int] == cards@[c as int]@);
        assert(tame(faces));
        assert(faces[c as int].cost.total() <= MOST_COST);
        proof {
            assert(each.take(c + 1).drop_last() =~= each.take(c as int));
            lemma_total_take(each, c + 1);
        }
        if matches!(cards[c].kind, Kind::Creature) && payable_by(
            made,
            after.as_slice(),
            cards[c].cost,
        ) {
            a += copies_held(hand, c);
        }
        c += 1;
    }
    assert(each.take(c as int) =~= each);
    proof {
        let cards = faces;
        let lands = untapped_lands(cards, more);
        assert(each =~= Seq::new(
            cards.len(),
            |c: int|
                if cards[c].kind is Creature && payable(colours_of(cards), lands, cards[c].cost) {
                    copies_in(mine(v).hand, c as nat)
                } else {
                    0
                },
        ));
    }
    let pips = held.pips;
    let d = pips.w + pips.u + pips.b + pips.r + pips.g;
    let none = Five { w: false, u: false, b: false, r: false, g: false };
    assert(only(0) =~= Five { w: true, ..none });
    assert(only(1) =~= Five { u: true, ..none });
    assert(only(2) =~= Five { b: true, ..none });
    assert(only(3) =~= Five { r: true, ..none });
    assert(only(4) =~= Five { g: true, ..none });
    let m = least_number(
        supply_of(made, after.as_slice(), Five { w: true, ..none }),
        pips.w,
    ) + least_number(supply_of(made, after.as_slice(), Five { u: true, ..none }), pips.u)
        + least_number(supply_of(made, after.as_slice(), Five { b: true, ..none }), pips.b)
        + least_number(supply_of(made, after.as_slice(), Five { r: true, ..none }), pips.r)
        + least_number(supply_of(made, after.as_slice(), Five { g: true, ..none }), pips.g);
    proof {
        assert(held@.total() <= MOST_COST * MOST_CARDS);
        assert(a * (d + 1) <= MOST_CARDS * (MOST_COST * MOST_CARDS + 1)) by (nonlinear_arith)
            requires
                a <= MOST_CARDS,
                d <= MOST_COST * MOST_CARDS,
        ;
    }
    a * (d + 1) + m
}

// Spec: SAFE-1, no number overflows.
// Why: the copies of the different cards are no more than the hand.
proof fn lemma_count_bound(n: nat, hand: Seq<HandCard<nat>>, good: spec_fn(int) -> bool)
    ensures
        total(
            Seq::new(
                n,
                |c: int|
                    if good(c) {
                        copies_in(hand, c as nat)
                    } else {
                        0
                    },
            ),
        ) <= hand.len(),
{
    let order = Seq::new(n, |c: int| c as nat);
    let blank = Face {
        name: Seq::empty(),
        kind: Kind::Creature,
        cost: ManaCost::zero(),
        colors: Five { w: false, u: false, b: false, r: false, g: false },
        power: 0,
        toughness: 0,
        abilities: Seq::empty(),
        effect: None,
    };
    let every = Seq::new(n, |c: int| blank);
    lemma_copies_bound(every, hand, order);
    lemma_total_le(
        Seq::new(
            n,
            |c: int|
                if good(c) {
                    copies_in(hand, c as nat)
                } else {
                    0
                },
        ),
        runs(every, hand, order).map_values(|run: (nat, nat)| run.1),
    );
}

/// The best land with a mana ability held; ties go to the earlier.
// Verus cannot follow a closure without its specification.
#[allow(clippy::manual_map)]
fn best_land_of(seen: &Seen, queue: &[usize], made: &[Five<bool>], lands: &[usize]) -> (best: Option<usize>)
    requires
        ready(*seen),
        made@ == colours_of(state_of(seen.game).cards),
        lands@.len() == made@.len(),
        total(nats(lands@)) <= MOST_CARDS,
        nats(lands@) == untapped_lands(state_of(seen.game).cards, mine(seen.sight()).battlefield),
        cards_of(queue@) == candidates(state_of(seen.game).cards, mine(seen.sight()).hand),
        queue@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
    ensures
        match best {
            Some(c) => best_land(seen.sight(), state_of(seen.game).cards.len()) == Some(c as nat)
                && c < seen.game.catalog.cards@.len(),
            None => best_land(seen.sight(), state_of(seen.game).cards.len()) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, _) = seen.seats();
    let cards = seen.game.catalog.cards.as_slice();
    let hand = seen.game.seats[k].hand.as_slice();
    let mut best: Option<(usize, usize)> = None;
    let mut c = 0;
    while c < cards.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            faces == faces_of(cards@),
            cards@ == seen.game.catalog.cards@,
            made@ == colours_of(faces),
            lands@.len() == made@.len(),
            total(nats(lands@)) <= MOST_CARDS,
            nats(lands@) == untapped_lands(faces, mine(v).battlefield),
            cards_of(queue@) == candidates(faces, mine(v).hand),
            queue@.len() <= MOST_CARDS,
            forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < cards@.len(),
            hand_of(hand@) == mine(v).hand,
            c <= cards@.len(),
            match best {
                Some((b, w)) => best_land(v, c as nat) == Some(b as nat) && b < c && w == worth(
                    v,
                    b as nat,
                ),
                None => best_land(v, c as nat) is None,
            },
        decreases cards@.len() - c,
    {
        let card = &cards[c];
        assert(faces[c as int] == card@);
        let abilities = made_by(card);
        let has = abilities.w || abilities.u || abilities.b || abilities.r || abilities.g;
        proof {
            assert(abilities.at(0) == can_make(card@, 0) && abilities.at(1) == can_make(card@, 1));
            assert(abilities.at(2) == can_make(card@, 2) && abilities.at(3) == can_make(card@, 3));
            assert(abilities.at(4) == can_make(card@, 4));
            if has_mana_ability(faces[c as int]) {
                let x = choose|x: int| 0 <= x < 5 && #[trigger] can_make(card@, x);
                assert(abilities.at(x));
            }
            assert(has == has_mana_ability(faces[c as int]));
        }
        if matches!(card.kind, Kind::Land) && has && copies_held(hand, c) > 0 {
            let w = worth_of(seen, queue, made, lands, c);
            let better = match best {
                None => true,
                Some((_, held)) => w > held,
            };
            if better {
                best = Some((c, w));
            }
        }
        c += 1;
    }
    match best {
        Some((b, _)) => Some(b),
        None => None,
    }
}

/// Play a land if one is wanted.
// Verus takes no constructor as a function.
#[allow(clippy::manual_map)]
fn land_of(seen: &Seen, queue: &[usize]) -> (m: Option<Action>)
    requires
        ready(*seen),
        cards_of(queue@) == candidates(state_of(seen.game).cards, mine(seen.sight()).hand),
        queue@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
    ensures
        match m {
            Some(m) => land(seen.sight()) == Some(m@),
            None => land(seen.sight()) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let (k, _) = seen.seats();
    let seat = &seen.game.seats[k];
    let pool = seat.pool;
    assert(v.game.stack.len() == seen.game.stack@.len());
    if !(matches!(seen.game.phase, Phase::FirstMain | Phase::SecondMain) && seat_index(
        seen.game.active,
    ) == k && seen.game.stack.is_empty() && pool.w + pool.u + pool.b + pool.r + pool.g == 0
        && seat.lands_played < seat.land_allowance) {
        return None;
    }
    let made = colours(seen.game.catalog.cards.as_slice());
    let lands = lands_for_of(seen, None);
    if !land_wanted_of(queue, seen, made.as_slice(), lands.as_slice()) {
        return None;
    }
    match best_land_of(seen, queue, made.as_slice(), lands.as_slice()) {
        Some(card) => Some(Action::PlayLand(card)),
        None => None,
    }
}

/// My creature in this combat that is first in card order.
fn fighting_of(seen: &Seen) -> (found: Option<usize>)
    requires
        ready(*seen),
    ensures
        ({
            let v = seen.sight();
            let cards = v.game.cards;
            let field = mine(v).battlefield;
            let wanted = pick(
                field,
                |p: Permanent<nat>|
                    is_creature(cards, p) && if v.game.active == v.me {
                        p.combat is Attacking
                    } else {
                        p.combat is Blocking
                    },
                by_card(),
            );
            match found {
                Some(i) => wanted == Some(i as int) && i < field.len(),
                None => wanted is None,
            }
        }),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let ghost field = mine(v).battlefield;
    let ghost holds = |p: Permanent<nat>|
        is_creature(faces, p) && if v.game.active == v.me {
            p.combat is Attacking
        } else {
            p.combat is Blocking
        };
    let (k, _) = seen.seats();
    let attacking_side = seat_index(seen.game.active) == k;
    let now = seen.game.seats[k].battlefield.as_slice();
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < now.len()
        invariant
            ready(*seen),
            field == field_of(now@),
            faces == faces_of(seen.game.catalog.cards@),
            attacking_side == (v.game.active == v.me),
            holds == (|p: Permanent<nat>|
                is_creature(faces, p) && if v.game.active == v.me {
                    p.combat is Attacking
                } else {
                    p.combat is Blocking
                }),
            marks@.len() <= now@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(field[i]),
        decreases now@.len() - marks@.len(),
    {
        let p = now[marks.len()];
        assert(field[marks@.len() as int] == permanent(p));
        let creature = p.card < seen.game.catalog.cards.len() && matches!(
            seen.game.catalog.cards[p.card].kind,
            Kind::Creature
        );
        assert(p.card < faces.len() ==> faces[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
        let fights = if attacking_side {
            matches!(p.combat, Combat::Attacking { .. })
        } else {
            matches!(p.combat, Combat::Blocking { .. })
        };
        marks.push(creature && fights);
    }
    pick_by_card(now, marks.as_slice(), Ghost(holds))
}

/// The first, in card order, of the permanents marked.
fn pick_by_card(
    field: &[Permanent<usize>],
    marks: &[bool],
    Ghost(holds): Ghost<spec_fn(Permanent<nat>) -> bool>,
) -> (found: Option<usize>)
    requires
        marks@.len() == field@.len(),
        forall|i: int|
            0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(field_of(field@)[i]),
    ensures
        match found {
            Some(i) => pick(field_of(field@), holds, by_card()) == Some(i as int) && i
                < field@.len() && holds(field_of(field@)[i as int]),
            None => pick(field_of(field@), holds, by_card()) is None,
        },
{
    let ghost all = field_of(field@);
    let ghost wanted = Seq::new(
        all.len(),
        |i: int|
            if holds(all[i]) {
                Some(by_card()(all[i]))
            } else {
                None
            },
    );
    let mut keys: Vec<Option<Vec<i128>>> = Vec::new();
    while keys.len() < field.len()
        invariant
            all == field_of(field@),
            marks@.len() == field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(all[i]),
            wanted == Seq::new(
                all.len(),
                |i: int|
                    if holds(all[i]) {
                        Some(by_card()(all[i]))
                    } else {
                        None
                    },
            ),
            keys@.len() <= field@.len(),
            keys_of(keys@) == wanted.take(keys@.len() as int),
        decreases field@.len() - keys@.len(),
    {
        let i = keys.len();
        let p = field[i];
        assert(all[i as int] == permanent(p));
        let key = if marks[i] {
            let key = vec![p.card as i128, p.number as i128];
            assert(ints(key@) =~= by_card()(all[i as int]));
            Some(key)
        } else {
            None
        };
        let ghost had = keys@;
        keys.push(key);
        assert(keys_of(keys@) =~= wanted.take(keys@.len() as int)) by {
            assert(keys_of(keys@) =~= keys_of(had).push(keys_of(keys@).last()));
        }
    }
    assert(wanted.take(keys@.len() as int) =~= wanted);
    proof {
        lemma_least(wanted);
    }
    least_of(keys.as_slice())
}

fn pump_of(held: Cost, seen: &Seen) -> (m: Option<Action>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
    ensures
        match m {
            Some(m) => pump(held@, seen.sight()) == Some(m@),
            None => pump(held@, seen.sight()) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    assert(v.game.stack.len() == seen.game.stack@.len());
    if !(matches!(seen.game.phase, Phase::DeclareBlockers) && seen.game.stack.is_empty()) {
        return None;
    }
    let (k, _) = seen.seats();
    let fighting = fighting_of(seen);
    let ghost suits = |e: Effect| e is Pump;
    let instant = instant_of(held, seen, Wish::Pumps, Ghost(suits));
    match (fighting, instant) {
        (Some(i), Some(c)) => Some(casting_of(held, seen, c, Some(creature_in(seen, k, i)))),
        _ => None,
    }
}

fn creatures_of(held: Cost, seen: &Seen, queue: &[usize]) -> (m: Option<Action>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        cards_of(queue@) == candidates(state_of(seen.game).cards, mine(seen.sight()).hand),
        queue@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
    ensures
        match m {
            Some(m) => creatures(held@, seen.sight()) == Some(m@),
            None => creatures(held@, seen.sight()) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, _) = seen.seats();
    assert(v.game.stack.len() == seen.game.stack@.len());
    if !(matches!(seen.game.phase, Phase::SecondMain) && seat_index(seen.game.active) == k
        && seen.game.stack.is_empty()) {
        return None;
    }
    let catalog: &Catalog = &seen.game.catalog;
    let made = colours(catalog.cards.as_slice());
    let lands = lands_for_of(seen, None);
    let chosen = plan_of(
        catalog,
        made.as_slice(),
        lands.as_slice(),
        seen.game.seats[k].pool,
        held,
        queue,
    );
    assert(cards_of(chosen@) == plan(held@, v));
    assert(cards_of(chosen@).len() == chosen@.len());
    if chosen.is_empty() {
        return None;
    }
    let card = chosen[0];
    assert(plan(held@, v)[0] == card as nat);
    assert(faces[card as int] == catalog.cards@[card as int]@);
    assert(tame(faces));
    assert(faces[card as int].cost.total() <= MOST_COST);
    let later = combined(catalog.cards.as_slice(), chosen.as_slice(), 1);
    assert(cards_of(chosen@).skip(1) =~= plan(held@, v).drop_first());
    Some(
        toward_of(
            held,
            seen,
            catalog.cards[card].cost,
            later,
            None,
            Deal::Cast(card, None),
        ),
    )
}

fn burn_of(held: Cost, seen: &Seen) -> (m: Option<Action>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
    ensures
        match m {
            Some(m) => burn(held@, seen.sight()) == Some(m@),
            None => burn(held@, seen.sight()) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    assert(v.game.stack.len() == seen.game.stack@.len());
    if !(matches!(seen.game.phase, Phase::SecondMain) && seen.game.stack.is_empty()) {
        return None;
    }
    let (_, j) = seen.seats();
    let ghost suits = |e: Effect| e is Damage;
    match instant_of(held, seen, Wish::Damages, Ghost(suits)) {
        Some(c) => {
            let card = &seen.game.catalog.cards[c];
            assert(faces[c as int] == card@);
            assert(tame(faces));
            proof {
                lemma_instant(held@, v, suits);
            }
            let effect = card.effect.unwrap();
            let target = match victim_of(seen, effect) {
                Some(i) => creature_in(seen, j, i),
                None => Target::Player(seen.me.other()),
            };
            Some(casting_of(held, seen, c, Some(target)))
        },
        None => None,
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
fn priority_move(held: Cost, seen: &Seen) -> (m: Action)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
    ensures
        m@ == with_priority(held@, seen.sight()),
{
    hide(finish);
    hide(answer);
    hide(clear);
    hide(land);
    hide(pump);
    hide(creatures);
    hide(burn);
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let n = seen.game.stack.len();
    assert(v.game.stack.len() == n);
    // Its own spell or ability resolves first.
    if n > 0 {
        let top = seen.game.stack[n - 1];
        assert(v.game.stack.last() == item_in(top));
        if seat_index(top.controller) == seat_index(seen.me) {
            return Action::Pass;
        }
    }
    if let Some(m) = finish_of(held, seen) {
        return m;
    }
    if let Some(m) = answer_of(held, seen) {
        return m;
    }
    if let Some(m) = clear_of(held, seen) {
        return m;
    }
    let (k, _) = seen.seats();
    let queue = creatures_held(&seen.game.catalog, seen.game.seats[k].hand.as_slice());
    if let Some(m) = land_of(seen, queue.as_slice()) {
        return m;
    }
    if let Some(m) = pump_of(held, seen) {
        return m;
    }
    if let Some(m) = creatures_of(held, seen, queue.as_slice()) {
        return m;
    }
    if let Some(m) = burn_of(held, seen) {
        return m;
    }
    Action::Pass
}

// ---- Declarations, division and discards. ----

fn attack_of(seen: &Seen) -> (m: Action)
    requires
        ready(*seen),
    ensures
        m@ == attack(seen.sight()),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let ghost field = mine(v).battlefield;
    let (k, _) = seen.seats();
    let marks = ready_creatures(seen, k, true);
    proof {
        lemma_marked(marks@, field.len(), |i: int| may_attack(faces, field[i]));
        lemma_first(marks@.len(), |i: int| marks@[i]);
    }
    match first_of(marks.as_slice()) {
        Some(i) => {
            let p = seen.game.seats[k].battlefield[i];
            assert(field[i as int] == permanent(p));
            Action::Attack(p.number)
        },
        None => Action::Done,
    }
}

fn block_of(seen: &Seen) -> (m: Action)
    requires
        ready(*seen),
    ensures
        m@ == block(seen.sight()),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, _) = seen.seats();
    let a = seat_index(seen.game.active);
    let attackers = seen.game.seats[a].battlefield.as_slice();
    let field = seen.game.seats[k].battlefield.as_slice();
    let ghost theirs_now = v.game.player(v.game.active).battlefield;
    let ghost ours = mine(v).battlefield;
    assert(theirs_now == field_of(attackers@));
    let ghost open = |p: Permanent<nat>|
        is_creature(faces, p) && p.combat == (Combat::<nat>::Attacking { blocked: false });
    let ghost free = |p: Permanent<nat>| may_block(faces, p);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < attackers.len()
        invariant
            ready(*seen),
            theirs_now == field_of(attackers@),
            faces == faces_of(seen.game.catalog.cards@),
            open == (|p: Permanent<nat>|
                is_creature(faces, p) && p.combat == (Combat::<nat>::Attacking { blocked: false })),
            marks@.len() <= attackers@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == open(theirs_now[i]),
        decreases attackers@.len() - marks@.len(),
    {
        let p = attackers[marks.len()];
        assert(theirs_now[marks@.len() as int] == permanent(p));
        let creature = p.card < seen.game.catalog.cards.len() && matches!(
            seen.game.catalog.cards[p.card].kind,
            Kind::Creature
        );
        assert(p.card < faces.len() ==> faces[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
        marks.push(creature && matches!(p.combat, Combat::Attacking { blocked: false }));
    }
    let mut able: Vec<bool> = Vec::new();
    while able.len() < field.len()
        invariant
            ready(*seen),
            ours == field_of(field@),
            faces == faces_of(seen.game.catalog.cards@),
            free == (|p: Permanent<nat>| may_block(faces, p)),
            able@.len() <= field@.len(),
            forall|i: int| 0 <= i < able@.len() ==> #[trigger] able@[i] == free(ours[i]),
        decreases field@.len() - able@.len(),
    {
        let p = field[able.len()];
        assert(ours[able@.len() as int] == permanent(p));
        let creature = p.card < seen.game.catalog.cards.len() && matches!(
            seen.game.catalog.cards[p.card].kind,
            Kind::Creature
        );
        assert(p.card < faces.len() ==> faces[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
        able.push(creature && !p.tapped && matches!(p.combat, Combat::Idle));
    }
    match (
        pick_by_card(attackers, marks.as_slice(), Ghost(open)),
        pick_by_card(field, able.as_slice(), Ghost(free)),
    ) {
        (Some(a), Some(b)) => {
            assert(theirs_now[a as int] == permanent(attackers@[a as int]));
            assert(ours[b as int] == permanent(field@[b as int]));
            Action::Block(field[b].number, attackers[a].number)
        },
        _ => Action::Done,
    }
}

fn assign_of(seen: &Seen) -> (m: Action)
    requires
        ready(*seen),
    ensures
        m@ == assign(seen.sight()),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let (_, j) = seen.seats();
    let field = seen.game.seats[j].battlefield.as_slice();
    let ghost all = theirs(v).battlefield;
    let ghost holds = |i: int|
        all[i].combat matches Combat::Blocking { attacker, .. } && to_give(v.game, attacker) > 0;
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            all == field_of(field@),
            holds == (|i: int|
                all[i].combat matches Combat::Blocking { attacker, .. } && to_give(v.game, attacker)
                    > 0),
            marks@.len() <= field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(i),
        decreases field@.len() - marks@.len(),
    {
        let p = field[marks.len()];
        assert(all[marks@.len() as int] == permanent(p));
        let mark = match p.combat {
            Combat::Blocking { attacker, .. } => seen.game.to_give(attacker) > 0,
            _ => false,
        };
        marks.push(mark);
    }
    proof {
        lemma_marked(marks@, all.len(), holds);
        lemma_first(marks@.len(), |i: int| marks@[i]);
    }
    match first_of(marks.as_slice()) {
        Some(i) => {
            assert(all[i as int] == permanent(field@[i as int]));
            Action::Assign(field[i].number)
        },
        None => Action::Pass,
    }
}

fn discard_of(seen: &Seen) -> (m: Action)
    requires
        ready(*seen),
    ensures
        m@ == discard(seen.sight()),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let (k, _) = seen.seats();
    let hand = seen.game.seats[k].hand.as_slice();
    let ghost all = mine(v).hand;
    let ghost wanted = Seq::new(
        all.len(),
        |i: int|
            match all[i] {
                HandCard::Known(c) => Some(seq![-(c as int)]),
                HandCard::Unknown => None,
            },
    );
    let mut keys: Vec<Option<Vec<i128>>> = Vec::new();
    while keys.len() < hand.len()
        invariant
            all == hand_of(hand@),
            wanted == Seq::new(
                all.len(),
                |i: int|
                    match all[i] {
                        HandCard::Known(c) => Some(seq![-(c as int)]),
                        HandCard::Unknown => None,
                    },
            ),
            keys@.len() <= hand@.len(),
            keys_of(keys@) == wanted.take(keys@.len() as int),
            forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i] is Known,
        decreases hand@.len() - keys@.len(),
    {
        let i = keys.len();
        assert(all[i as int] == card_in(hand@[i as int]));
        assert(wanted[i as int] == match all[i as int] {
            HandCard::Known(c) => Some(seq![-(c as int)]),
            HandCard::Unknown => None,
        });
        // The player to move knows their own hand.
        let HandCard::Known(c) = hand[i] else { return unreached() };
        let card_key = vec![-(c as i128)];
        assert(ints(card_key@) =~= seq![-(c as int)]);
        let key = Some(card_key);
        let ghost had = keys@;
        keys.push(key);
        assert(keys_of(keys@) =~= wanted.take(keys@.len() as int)) by {
            assert(keys_of(keys@) =~= keys_of(had).push(keys_of(keys@).last()));
        }
    }
    assert(wanted.take(keys@.len() as int) =~= wanted);
    proof {
        lemma_least(wanted);
    }
    let Some(i) = least_of(keys.as_slice()) else { return Action::Pass };
    assert(all[i as int] == card_in(hand@[i as int]));
    assert(wanted[i as int] is Some);
    let HandCard::Known(card) = hand[i] else { return unreached() };
    Action::Discard(card)
}

// Spec: SAFE-1, no number overflows.
// Why: what is seen of a state within bounds is within them.
proof fn lemma_seen(seen: Seen)
    requires
        Magic::sound(seen),
    ensures
        ready(seen),
{
    let s = choose|s: State|
        #![trigger view(s)]
        playable(s) && bounded(s) && tame(s.cards) && view(s) == (Sight {
            me: seen.me,
            game: state_of(seen.game),
        });
    let g = state_of(seen.game);
    assert(g == view(s).game);
    assert(g.a.battlefield == s.a.battlefield && g.b.battlefield == s.b.battlefield);
    assert(g.a.graveyard == s.a.graveyard && g.b.graveyard == s.b.graveyard);
    assert(g.a.pool == s.a.pool && g.b.pool == s.b.pool);
    assert(g.a.hand.len() == s.a.hand.len() && g.b.hand.len() == s.b.hand.len());
    assert(g.a.library.len() == s.a.library.len() && g.b.library.len() == s.b.library.len());
    assert(g.stack == s.stack && g.turn == s.turn && g.phase == s.phase && g.next == s.next);
    assert(budget(g) == budget(s));
    assert(zones(g, turn_game::Side::A) == zones(s, turn_game::Side::A));
    assert(zones(g, turn_game::Side::B) == zones(s, turn_game::Side::B));
    assert(bounded(g));
    lemma_budget(s);
    assert(g.a.hand.len() <= zones(g, turn_game::Side::A));
    assert(g.b.hand.len() <= zones(g, turn_game::Side::B));
    assert forall|k: int, i: int|
        0 <= k < 2 && 0 <= i < seen.game.seats@[k].battlefield@.len() implies {
        &&& fine(faces_of(seen.game.catalog.cards@), #[trigger] seen.game.seats@[k].battlefield@[i])
        &&& seen.game.seats@[k].battlefield@[i].damage <= 20 + 20 * 6 * MOST_CARDS
    } by {
        let side = if k == 0 {
            turn_game::Side::A
        } else {
            turn_game::Side::B
        };
        let p = seen.game.seats@[k].battlefield@[i];
        let field = s.player(side).battlefield;
        assert(g.player(side).battlefield == field);
        assert(field[i] == permanent(p));
        assert(permanent_bounded(s.cards, field[i], budget(s), s.stack.len()));
        assert(cards_known(s.cards.len(), s.player(side)));
        assert(p.card < s.cards.len());
        assert(s.cards[p.card as int].power <= 20);
        assert(field[i].damage <= 20 + 20 * budget(s));
    }
    assert(g.a.battlefield.len() <= zones(g, turn_game::Side::A));
    assert(g.b.battlefield.len() <= zones(g, turn_game::Side::B));
    assert(shaped(seen.game));
    assert(tame(g.cards));
    assert(seen.game.fit_to_add());
    assert(cards_known(g.cards.len(), g.player(seen.me))) by {
        assert(seen.me == s.actor());
        assert(cards_known(s.cards.len(), s.player(seen.me)));
        let mine = g.player(seen.me);
        assert(mine.hand == s.player(seen.me).hand);
        assert forall|i: int| 0 <= i < mine.library.len() implies #[trigger] mine.library[i]
            < g.cards.len() by {
            assert(s.player(seen.me).library[i] < s.cards.len());
        }
    }
    assert(g.a.hand.len() <= MOST_CARDS && g.b.hand.len() <= MOST_CARDS);
    assert(mana_total(g.a.pool) <= MOST_POOL && mana_total(g.b.pool) <= MOST_POOL);
}

impl Strategy<Magic> for Greedy {
    open spec fn choice(&self, sight: Sight) -> Move {
        choice(self.held(), sight)
    }

    // Spec: PLAY-1, only legal moves are made.
    // Why: whatever state shows this sight, the move picked is legal in it.
    proof fn lemma_choice(&self, s: State) {
        lemma_legal_choice(self.held(), s);
    }

    fn choose(&self, seen: &Seen) -> (m: Action) {
        proof {
            lemma_seen(*seen);
        }
        let held = self.keeping();
        match seen.game.priority {
            Some(_) => priority_move(held, seen),
            None => match seen.game.phase {
                Phase::DeclareAttackers => attack_of(seen),
                Phase::DeclareBlockers => block_of(seen),
                Phase::CombatDamage => assign_of(seen),
                Phase::Cleanup => discard_of(seen),
                _ => Action::Pass,
            },
        }
    }
}

} // verus!
