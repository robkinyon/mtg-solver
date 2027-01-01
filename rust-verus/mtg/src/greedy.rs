//! The program's strategy as code, held to [`crate::strategy`] by what each
//! function `ensures`.

#[cfg(verus_only)]
use crate::bounds::*;
#[cfg(verus_only)]
use crate::cards::*;
use crate::cards::{Ability, Five, Kind};
#[cfg(verus_only)]
use crate::cards::MOST_COST;
use crate::catalog::no_later;
#[cfg(verus_only)]
use crate::catalog::{ints, lemma_lex_antisymmetric, lemma_lex_connected, lemma_lex_transitive};
#[cfg(verus_only)]
use crate::counting::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::deck_list::*;
use crate::game::{Action, Magic, Seen, find_on};
#[cfg(verus_only)]
use crate::game::Table;
#[cfg(verus_only)]
use crate::game::*;
#[cfg(verus_only)]
use crate::invariants::*;
use crate::load::{Card, Cost, Deed, Item};
use crate::load::Skill;
#[cfg(verus_only)]
use crate::load::{card_limited, faces_of, parts, skill_limited, widen};
#[cfg(verus_only)]
use crate::load::{deeds, deeds_limited};
#[cfg(verus_only)]
use crate::mana::*;
#[cfg(verus_only)]
use crate::choices::*;
#[cfg(verus_only)]
use crate::legality::{lemma_first_some, lemma_least_some, lemma_legal_choice};
use crate::rules::*;
use crate::strategy::{Greedy, Use, Wish};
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
        least(keys) is None ==> forall|j: int| 0 <= j < keys.len() ==> #[trigger] keys[j] is None,
    decreases keys.len(),
{
    if keys.len() > 0 {
        lemma_least(keys.drop_last());
        if least(keys) is None {
            assert forall|j: int| 0 <= j < keys.len() implies #[trigger] keys[j] is None by {
                if j < keys.len() - 1 {
                    assert(keys.drop_last()[j] == keys[j]);
                }
            }
        }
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
                &&& small_list((#[trigger] faces[c].abilities[a]).effects)
                &&& mana_in(faces[c].abilities[a].cost).total() <= 1_000_000_000
            }
        &&& small_list(faces[c].effects)
    } by {
        assert(card_limited(cards[c]));
        assert(faces[c] == cards[c]@);
        lemma_small_deeds(cards[c].effects@);
        assert forall|a: int| 0 <= a < faces[c].abilities.len() implies {
            &&& small_list((#[trigger] faces[c].abilities[a]).effects)
            &&& mana_in(faces[c].abilities[a].cost).total() <= 1_000_000_000
        } by {
            let skill = cards[c].abilities@[a];
            assert(skill_limited(skill));
            lemma_small_deeds(skill.effects@);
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
pub const MOST_POOL: usize = 7_200_000;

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

// ---- Sources of mana. ----

pub open spec fn wides(v: Seq<Five<usize>>) -> Seq<Five<nat>> {
    v.map_values(|m: Five<usize>| widen(m))
}

pub open spec fn sourced(v: Seq<Vec<Five<usize>>>) -> Seq<Seq<Five<nat>>> {
    v.map_values(|source: Vec<Five<usize>>| wides(source@))
}

/// Whether no ability adds more than a card may.
pub open spec fn modest(from: Seq<Vec<Five<usize>>>) -> bool {
    forall|i: int, a: int|
        0 <= i < from.len() && 0 <= a < from[i]@.len() ==> mana_total(
            widen(#[trigger] from[i]@[a]),
        ) <= MOST_ADDED
}

// Spec: SAFE-1, no number overflows.
// Why: the effects a card file allows are small as the rules see them.
proof fn lemma_small_deeds(effects: Seq<Deed>)
    requires
        deeds_limited(effects),
    ensures
        small_list(deeds(effects)),
{
    assert forall|j: int| 0 <= j < deeds(effects).len() implies small(#[trigger] deeds(effects)[j]) by {
        assert(deeds(effects)[j] == effects[j]@);
        assert(effects[j].small());
    }
}

/// Whether the list only adds mana.
fn adds_only(effects: &[Deed]) -> (only: bool)
    ensures
        only == mana_only(deeds(effects@)),
{
    let ghost all = deeds(effects@);
    let mut j = 0;
    while j < effects.len()
        invariant
            j <= effects@.len(),
            all == deeds(effects@),
            forall|i: int| 0 <= i < j ==> !targeted(#[trigger] all[i]),
        decreases effects@.len() - j,
    {
        assert(all[j as int] == effects@[j as int]@);
        if !matches!(effects[j], Deed::AddMana(_)) {
            assert(targeted(all[j as int]));
            return false;
        }
        j += 1;
    }
    true
}

/// The mana all the effects add.
fn added_of(effects: &[Deed]) -> (made: Five<usize>)
    requires
        small_list(deeds(effects@)),
    ensures
        widen(made) == added(deeds(effects@)),
        mana_total(widen(made)) <= MOST_ADDED,
{
    let ghost all = deeds(effects@);
    let mut made = Five { w: 0, u: 0, b: 0, r: 0, g: 0 };
    let mut j = 0;
    proof {
        assert(all.take(0) =~= Seq::empty());
    }
    while j < effects.len()
        invariant
            j <= effects@.len() <= MOST_PARTS,
            all == deeds(effects@),
            small_list(all),
            widen(made) == added(all.take(j as int)),
            mana_total(widen(made)) <= 20 * j,
        decreases effects@.len() - j,
    {
        proof {
            assert(all.take(j + 1).drop_last() =~= all.take(j as int));
            assert(all.take(j + 1).last() == effects@[j as int]@);
            assert(small(all[j as int]));
        }
        if let Deed::AddMana(m) = effects[j] { made = Five { w: made.w + m.w, u: made.u + m.u, b: made.b + m.b, r: made.r + m.r, g: made.g + m.g }; }
        assert(widen(made) =~= added(all.take(j + 1)));
        j += 1;
    }
    assert(all.take(j as int) =~= all);
    made
}

/// The damage all the effects do.
fn damage_of(effects: &[Deed]) -> (total: usize)
    requires
        small_list(deeds(effects@)),
    ensures
        total == damage_total(deeds(effects@)),
        total <= MOST_ADDED,
{
    let ghost all = deeds(effects@);
    let mut total: usize = 0;
    let mut j = 0;
    proof {
        assert(all.take(0) =~= Seq::empty());
    }
    while j < effects.len()
        invariant
            j <= effects@.len() <= MOST_PARTS,
            all == deeds(effects@),
            small_list(all),
            total == damage_total(all.take(j as int)),
            total <= 20 * j,
        decreases effects@.len() - j,
    {
        proof {
            assert(all.take(j + 1).drop_last() =~= all.take(j as int));
            assert(all.take(j + 1).last() == effects@[j as int]@);
            assert(small(all[j as int]));
        }
        if let Deed::Damage(n) = effects[j] {
            total += n;
        }
        j += 1;
    }
    assert(all.take(j as int) =~= all);
    total
}

/// Whether some effect destroys.
fn destroying(effects: &[Deed]) -> (does: bool)
    ensures
        does == destroys(deeds(effects@)),
{
    let ghost all = deeds(effects@);
    let mut j = 0;
    while j < effects.len()
        invariant
            j <= effects@.len(),
            all == deeds(effects@),
            forall|i: int| 0 <= i < j ==> !(#[trigger] all[i] is Destroy),
        decreases effects@.len() - j,
    {
        assert(all[j as int] == effects@[j as int]@);
        if let Deed::Destroy(..) = effects[j] {
            assert(all[j as int] is Destroy);
            return true;
        }
        j += 1;
    }
    false
}

/// Whether some effect pumps or grants.
fn boosting(effects: &[Deed]) -> (does: bool)
    ensures
        does == boosts(deeds(effects@)),
{
    let ghost all = deeds(effects@);
    let mut j = 0;
    while j < effects.len()
        invariant
            j <= effects@.len(),
            all == deeds(effects@),
            forall|i: int| 0 <= i < j ==> !(#[trigger] all[i] is Pump || all[i] is Grant),
        decreases effects@.len() - j,
    {
        assert(all[j as int] == effects@[j as int]@);
        if matches!(effects[j], Deed::Pump(..) | Deed::Grant(_)) {
            assert(all[j as int] is Pump || all[j as int] is Grant);
            return true;
        }
        j += 1;
    }
    false
}

/// What an ability adds, if its one cost is tapping.
fn tapped_for(skill: &Skill) -> (made: Option<Five<usize>>)
    requires
        small_list(skill@.effects),
    ensures
        match made {
            Some(m) => taps_mana(skill@) && added(skill@.effects) == widen(m) && mana_total(widen(m))
                <= MOST_ADDED,
            None => !taps_mana(skill@),
        },
{
    let ghost cost = skill@.cost;
    assert(cost.len() == skill.cost@.len());
    if skill.cost.len() != 1 || !matches!(skill.cost[0], Item::Tap) {
        assert(cost != seq![Part::Tap]) by {
            if cost == seq![Part::Tap] {
                assert(cost.len() == 1);
                assert(cost[0] == Part::Tap);
                assert(cost[0] == skill.cost@[0]@);
            }
        }
        return None;
    }
    assert(cost[0] == skill.cost@[0]@);
    assert(cost =~= seq![Part::Tap]);
    if adds_only(skill.effects.as_slice()) {
        Some(added_of(skill.effects.as_slice()))
    } else {
        None
    }
}

/// What the tap-only mana abilities of a card add, in the card's order.
fn yields_of(card: &Card) -> (made: Vec<Five<usize>>)
    requires
        forall|a: int|
            0 <= a < card@.abilities.len() ==> small_list((#[trigger] card@.abilities[a]).effects),
    ensures
        wides(made@) == yields(card@),
{
    let ghost all = card@.abilities;
    let ghost keep = |a: Ability| taps_mana(a);
    let ghost out = |a: Ability| added(a.effects);
    let mut made: Vec<Five<usize>> = Vec::new();
    let mut i = 0;
    proof {
        reveal(Seq::filter);
        assert(all.take(0).filter(keep) =~= Seq::empty());
        assert(wides(made@) =~= all.take(0).filter(keep).map_values(out));
    }
    while i < card.abilities.len()
        invariant
            forall|a: int|
                0 <= a < card@.abilities.len() ==> small_list((#[trigger] card@.abilities[a]).effects),
            i <= card.abilities@.len(),
            all == card@.abilities,
            keep == (|a: Ability| taps_mana(a)),
            out == (|a: Ability| added(a.effects)),
            wides(made@) == all.take(i as int).filter(keep).map_values(out),
        decreases card.abilities@.len() - i,
    {
        assert(all[i as int] == card.abilities@[i as int]@);
        proof {
            assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
            reveal(Seq::filter);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
        }
        let ghost had = made@;
        assert(small_list(all[i as int].effects));
        if let Some(m) = tapped_for(&card.abilities[i]) {
            made.push(m);
            assert(wides(made@) =~= wides(had).push(widen(m)));
        }
        assert(wides(made@) =~= all.take(i + 1).filter(keep).map_values(out));
        i += 1;
    }
    assert(all.take(i as int) =~= all);
    assert(yields(card@) == all.filter(keep).map_values(out));
    made
}

/// What the permanents could add now, the one at `without` adding nothing.
fn sources_of(seen: &Seen, without: Option<usize>) -> (from: Vec<Vec<Five<usize>>>)
    requires
        ready(*seen),
    ensures
        sourced(from@) == sources(
            seen.sight(),
            match without {
                Some(i) => Some(i as int),
                None => None,
            },
        ),
        modest(from@),
        from@.len() == mine(seen.sight()).battlefield.len(),
        from@.len() <= MOST_CARDS,
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let ghost field = mine(v).battlefield;
    let ghost gone = match without {
        Some(i) => Some(i as int),
        None => None,
    };
    let (k, _) = seen.seats();
    let now = seen.game.seats[k].battlefield.as_slice();
    let mut from: Vec<Vec<Five<usize>>> = Vec::new();
    while from.len() < now.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            faces == faces_of(seen.game.catalog.cards@),
            field == field_of(now@),
            field == mine(v).battlefield,
            now@ == seen.game.seats@[k as int].battlefield@,
            k < 2,
            gone == match without {
                Some(i) => Some(i as int),
                None => None::<int>,
            },
            from@.len() <= now@.len(),
            modest(from@),
            forall|i: int|
                0 <= i < from@.len() ==> wides((#[trigger] from@[i])@) == sources(v, gone)[i],
        decreases now@.len() - from@.len(),
    {
        let i = from.len();
        let p = now[i];
        assert(field[i as int] == permanent(p));
        assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[k as int].battlefield@[i as int]));
        let card = &seen.game.catalog.cards[p.card];
        assert(faces[p.card as int] == card@);
        let excluded = match without {
            Some(w) => w == i,
            None => false,
        };
        proof {
            reveal_with_fuel(taps_in, 2);
            reveal_with_fuel(sacrifices_in, 2);
        }
        let creature = matches!(card.kind, Kind::Creature);
        let gives = !p.tapped && (!creature || p.since_turn_began);
        proof {
            lemma_gives_tap(faces, field, i as int);
        }
        let made = if !excluded && gives {
            yields_of(card)
        } else {
            Vec::new()
        };
        assert(wides(made@) =~= sources(v, gone)[i as int]);
        assert(tame(faces));
        assert forall|a: int| 0 <= a < made@.len() implies mana_total(widen(#[trigger] made@[a]))
            <= MOST_ADDED by {
            lemma_yields_small(faces, p.card as int, a);
            assert(wides(made@)[a] == widen(made@[a]));
        }
        from.push(made);
    }
    assert(sourced(from@) =~= sources(v, gone));
    from
}

// Spec: PLAY-1, only legal moves are made.
// Why: tapping alone needs an untapped permanent, not a creature just arrived.
pub proof fn lemma_gives_tap(cards: Seq<Face>, field: Seq<Permanent<nat>>, i: int)
    requires
        0 <= i < field.len(),
    ensures
        gives(cards, field, i, seq![Part::Tap]) == (!field[i].tapped && (is_creature(cards, field[i])
            ==> field[i].since_turn_began)),
{
    let cost = seq![Part::Tap];
    assert(cost.drop_last() =~= Seq::empty());
    reveal_with_fuel(taps_in, 2);
    reveal_with_fuel(sacrifices_in, 2);
}

// Spec: SAFE-1, no number overflows.
// Why: what a card adds is what some effect of it adds.
proof fn lemma_yields_small(cards: Seq<Face>, c: int, a: int)
    requires
        tame(cards),
        0 <= c < cards.len(),
        0 <= a < yields(cards[c]).len(),
    ensures
        mana_total(yields(cards[c])[a]) <= MOST_ADDED,
{
    let keep = |x: Ability| taps_mana(x);
    let kept = cards[c].abilities.filter(keep);
    cards[c].abilities.lemma_filter_pred(keep, a);
    cards[c].abilities.lemma_filter_contains_rev(keep, kept[a]);
    let j = choose|j: int| 0 <= j < cards[c].abilities.len() && cards[c].abilities[j] == kept[a];
    assert(small_list(cards[c].abilities[j].effects));
    lemma_added(cards[c].abilities[j].effects);
}

/// The most mana a cost the program asks about may come to.
#[cfg(verus_only)]
pub const MOST_ASKED: usize = 3 * MOST_HELD;

fn same_cost(a: Cost, b: Cost) -> (same: bool)
    ensures
        same == (a@ == b@),
{
    let same = a.generic == b.generic && a.pips.w == b.pips.w && a.pips.u == b.pips.u && a.pips.b
        == b.pips.b && a.pips.r == b.pips.r && a.pips.g == b.pips.g;
    proof {
        if same {
            assert(a@.pips =~= b@.pips);
        } else {
            assert(a@ != b@) by {
                if a@ == b@ {
                    assert(a@.pips.w == b@.pips.w && a@.pips.u == b@.pips.u);
                    assert(a@.pips.b == b@.pips.b && a@.pips.r == b@.pips.r);
                    assert(a@.pips.g == b@.pips.g);
                }
            }
        }
    }
    same
}

/// Whether `costs` has `cost`.
pub open spec fn listed_cost(costs: Seq<Cost>, cost: ManaCost) -> bool {
    exists|j: int| 0 <= j < costs.len() && (#[trigger] costs[j])@ == cost
}

/// Whether the sources pay one of `costs`.
pub open spec fn some_payable(from: Seq<Seq<Five<nat>>>, costs: Seq<Cost>) -> bool {
    exists|j: int| 0 <= j < costs.len() && payable(from, (#[trigger] costs[j])@)
}

fn add_new(original: Vec<Cost>, cost: Cost) -> (more: Vec<Cost>)
    ensures
        forall|c: ManaCost| #[trigger] listed_cost(more@, c) <==> listed_cost(original@, c) || c == cost@,
        forall|j: int|
            0 <= j < more@.len() ==> original@.contains(#[trigger] more@[j]) || more@[j] == cost,
{
    let ghost had = original@;
    let mut costs = original;
    let mut j = 0;
    while j < costs.len()
        invariant
            j <= costs@.len(),
            costs@ == had,
            had == original@,
        decreases costs@.len() - j,
    {
        if same_cost(costs[j], cost) {
            assert(costs@[j as int]@ == cost@);
            assert(listed_cost(costs@, cost@));
            assert forall|c: ManaCost| #[trigger] listed_cost(costs@, c) <==> listed_cost(had, c) || c == cost@ by {}
            assert forall|x: int| 0 <= x < costs@.len() implies had.contains(
                #[trigger] costs@[x],
            ) by {
                assert(had[x] == costs@[x]);
            }
            return costs;
        }
        j += 1;
    }
    costs.push(cost);
    assert forall|c: ManaCost| #[trigger] listed_cost(costs@, c) <==> listed_cost(had, c) || c == cost@ by {
        if listed_cost(had, c) {
            let x = choose|x: int| 0 <= x < had.len() && (#[trigger] had[x])@ == c;
            assert(costs@[x] == had[x]);
        }
        if c == cost@ {
            assert(costs@[had.len() as int] == cost);
        }
    }
    assert forall|x: int| 0 <= x < costs@.len() implies had.contains(#[trigger] costs@[x])
        || costs@[x] == cost by {
        if x < had.len() {
            assert(had[x] == costs@[x]);
        }
    }
    costs
}

/// Whether one ability of each of some sources pays `cost`: what may still be
/// left to pay is followed source by source.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
fn payable_of(from: &[Vec<Five<usize>>], cost: Cost) -> (can: bool)
    requires
        cost@.total() <= MOST_ASKED,
        modest(from@),
    ensures
        can == payable(sourced(from@), cost@),
{
    let ghost all = sourced(from@);
    let mut front = vec![cost];
    let mut i = 0;
    assert(all.skip(0) =~= all);
    assert(some_payable(all, front@) == payable(all, cost@)) by {
        if payable(all, cost@) {
            assert(front@[0] == cost);
        }
    }
    while i < from.len()
        invariant
            i <= from@.len(),
            all == sourced(from@),
            modest(from@),
            cost@.total() <= MOST_ASKED,
            forall|j: int| 0 <= j < front@.len() ==> (#[trigger] front@[j])@.total() <= cost@.total(),
            some_payable(all.skip(i as int), front@) == payable(all, cost@),
        decreases from@.len() - i,
    {
        let source = from[i].as_slice();
        let ghost here = all.skip(i as int);
        let ghost after = all.skip(i + 1);
        assert(here.drop_first() =~= after);
        assert(here[0] == wides(source@));
        // Every cost stays, the source left alone.
        let mut next = vstd::slice::slice_to_vec(front.as_slice());
        assert(next@ =~= front@);
        let mut j = 0;
        while j < front.len()
            invariant
                i < from@.len(),
                source@ == from@[i as int]@,
                modest(from@),
                cost@.total() <= MOST_ASKED,
                j <= front@.len(),
                forall|x: int|
                    0 <= x < front@.len() ==> (#[trigger] front@[x])@.total() <= cost@.total(),
                forall|x: int|
                    0 <= x < next@.len() ==> (#[trigger] next@[x])@.total() <= cost@.total(),
                forall|c: ManaCost| listed_cost(front@, c) ==> #[trigger] listed_cost(next@, c),
                forall|x: int, a: int|
                    0 <= x < j && 0 <= a < source@.len() ==> listed_cost(
                        next@,
                        #[trigger] rest(front@[x]@, widen(source@[a])),
                    ),
                forall|c: ManaCost|
                    #[trigger] listed_cost(next@, c) ==> listed_cost(front@, c) || exists|
                        x: int,
                        a: int,
                    |
                        0 <= x < front@.len() && 0 <= a < source@.len() && c == #[trigger] rest(
                            front@[x]@,
                            widen(source@[a]),
                        ),
            decreases front@.len() - j,
        {
            let mut a = 0;
            while a < source.len()
                invariant
                    i < from@.len(),
                    source@ == from@[i as int]@,
                    modest(from@),
                    cost@.total() <= MOST_ASKED,
                    j < front@.len(),
                    a <= source@.len(),
                    forall|x: int|
                        0 <= x < front@.len() ==> (#[trigger] front@[x])@.total() <= cost@.total(),
                    forall|x: int|
                        0 <= x < next@.len() ==> (#[trigger] next@[x])@.total() <= cost@.total(),
                    forall|c: ManaCost| listed_cost(front@, c) ==> #[trigger] listed_cost(next@, c),
                    forall|x: int, b: int|
                        (0 <= x < j && 0 <= b < source@.len()) || (x == j && 0 <= b < a)
                            ==> listed_cost(next@, #[trigger] rest(front@[x]@, widen(source@[b]))),
                    forall|c: ManaCost|
                        #[trigger] listed_cost(next@, c) ==> listed_cost(front@, c) || exists|
                            x: int,
                            b: int,
                        |
                            0 <= x < front@.len() && 0 <= b < source@.len() && c == #[trigger] rest(
                                front@[x]@,
                                widen(source@[b]),
                            ),
                decreases source@.len() - a,
            {
                assert(mana_total(widen(from@[i as int]@[a as int])) <= MOST_ADDED);
                let left = left_over(front[j], source[a]);
                let ghost had = next@;
                next = add_new(next, left);
                assert forall|x: int| 0 <= x < next@.len() implies (#[trigger] next@[x])@.total()
                    <= cost@.total() by {
                    if had.contains(next@[x]) {
                        let y = choose|y: int| 0 <= y < had.len() && had[y] == next@[x];
                        assert(had[y]@.total() <= cost@.total());
                    }
                }
                a += 1;
            }
            j += 1;
        }
        proof {
            // The same costs are payable from here as before.
            if some_payable(here, front@) {
                let x = choose|x: int| 0 <= x < front@.len() && payable(here, (#[trigger] front@[x])@);
                let c = front@[x]@;
                assert(listed_cost(front@, c));
                if payable(after, c) {
                    assert(listed_cost(next@, c));
                } else {
                    let a = choose|a: int|
                        0 <= a < here[0].len() && payable(after, rest(c, #[trigger] here[0][a]));
                    assert(here[0][a] == widen(source@[a]));
                    assert(listed_cost(next@, rest(front@[x]@, widen(source@[a]))));
                }
                assert(some_payable(after, next@));
            }
            if some_payable(after, next@) {
                let y = choose|y: int| 0 <= y < next@.len() && payable(after, (#[trigger] next@[y])@);
                let c = next@[y]@;
                assert(listed_cost(next@, c));
                if listed_cost(front@, c) {
                    let x = choose|x: int| 0 <= x < front@.len() && (#[trigger] front@[x])@ == c;
                    assert(payable(here, front@[x]@));
                } else {
                    let (x, a) = choose|x: int, a: int|
                        0 <= x < front@.len() && 0 <= a < source@.len() && c == #[trigger] rest(
                            front@[x]@,
                            widen(source@[a]),
                        );
                    assert(here[0][a] == widen(source@[a]));
                    assert(payable(after, rest(front@[x]@, here[0][a])));
                    assert(payable(here, front@[x]@));
                }
                assert(some_payable(here, front@));
            }
        }
        front = next;
        i += 1;
    }
    assert(all.skip(i as int) =~= Seq::empty());
    let mut j = 0;
    while j < front.len()
        invariant
            j <= front@.len(),
            all == sourced(from@),
            some_payable(Seq::empty(), front@) == payable(all, cost@),
            forall|x: int| 0 <= x < front@.len() ==> (#[trigger] front@[x])@.total() <= cost@.total(),
            cost@.total() <= MOST_ASKED,
            forall|x: int| 0 <= x < j ==> (#[trigger] front@[x])@.total() != 0,
        decreases front@.len() - j,
    {
        assert(front@[j as int]@.total() <= cost@.total());
        if total_of(front[j]) == 0 {
            assert(payable(Seq::<Seq<Five<nat>>>::empty(), front@[j as int]@));
            assert(some_payable(Seq::empty(), front@));
            return true;
        }
        j += 1;
    }
    false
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
fn creatures_held(seen: &Seen) -> (queue: Vec<usize>)
    requires ready(*seen),
    ensures
        cards_of(queue@) == candidates(seen.sight()),
        queue@.len() <= mine(seen.sight()).hand.len(),
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
{
    proof { lemma_mine(*seen); }
    let catalog = &seen.game.catalog;
    let ghost v = seen.sight();
    let ghost faces = faces_of(catalog.cards@);
    let ghost held = mine(v).hand;
    let ghost order = cards_of(catalog.ranked@);
    let ghost all = creature_runs(v, order);
    proof {
        lemma_candidates_fit(faces, held);
        lemma_total_le(all.map_values(|run: (nat, nat)| run.1),
            runs(faces, held, order).map_values(|run: (nat, nat)| run.1));
        lemma_listing_len(all);
        assert(candidates(v) =~= listing(all));
    }
    let mut queue: Vec<usize> = Vec::new();
    let mut i = 0;
    assert(cards_of(queue@) =~= listing(all.take(0)));
    while i < catalog.ranked.len()
        invariant
            i <= catalog.ranked@.len(),
            catalog.wf(),
            faces == faces_of(catalog.cards@),
            ready(*seen),
            catalog.cards@ == seen.game.catalog.cards@,
            v == seen.sight(),
            held == mine(v).hand,
            order == cards_of(catalog.ranked@),
            all == creature_runs(v, order),
            listing(all).len() <= held.len(),
            cards_of(queue@) == listing(all.take(i as int)),
            forall|j: int| 0 <= j < queue@.len() ==> #[trigger] queue@[j] < catalog.cards@.len(),
        decreases catalog.ranked@.len() - i,
    {
        let card = catalog.ranked[i];
        assert(order[i as int] == card as nat);
        assert(faces[card as int] == catalog.cards@[card as int]@);
        let count = if matches!(catalog.cards[card].kind, Kind::Creature) {
            available_of(seen, card)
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
fn plan_of(held: Cost, seen: &Seen, queue: &[usize]) -> (chosen: Vec<usize>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        queue@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
    ensures
        cards_of(chosen@) == walk(held@, seen.sight(), cards_of(queue@), Seq::empty()),
        chosen@.len() <= queue@.len(),
        forall|i: int|
            0 <= i < chosen@.len() ==> #[trigger] chosen@[i] < seen.game.catalog.cards@.len(),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let ghost all = cards_of(queue@);
    let cards = seen.game.catalog.cards.as_slice();
    let mut chosen: Vec<usize> = Vec::new();
    let mut i = 0;
    assert(cards_of(chosen@) =~= Seq::empty());
    assert(all.skip(0) =~= all);
    while i < queue.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            held@.total() <= MOST_HELD,
            i <= queue@.len() <= MOST_CARDS,
            faces == faces_of(cards@),
            faces == state_of(seen.game).cards,
            cards@ == seen.game.catalog.cards@,
            all == cards_of(queue@),
            tame(faces),
            forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < cards@.len(),
            chosen@.len() <= i,
            forall|j: int| 0 <= j < chosen@.len() ==> #[trigger] chosen@[j] < cards@.len(),
            walk(held@, v, all.skip(i as int), cards_of(chosen@)) == walk(held@, v, all, Seq::empty()),
        decreases queue@.len() - i,
    {
        let ghost before = chosen@;
        assert(all.skip(i as int).drop_first() =~= all.skip(i + 1));
        chosen.push(queue[i]);
        assert(cards_of(chosen@) =~= cards_of(before).push(all[i as int]));
        let cost = combined(cards, chosen.as_slice(), 0);
        assert(cards_of(chosen@).skip(0) =~= cards_of(chosen@));
        if !counts_of(held, seen, cost, None) {
            chosen.pop();
            assert(chosen@ =~= before);
        }
        i += 1;
    }
    assert(all.skip(i as int) =~= Seq::empty());
    chosen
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

// ---- Playable lands. ----

/// What the sources must pay for `cost` and what is held back.
fn due_of(held: Cost, seen: &Seen, cost: Cost) -> (due: Cost)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        cost@.total() <= MOST_HELD,
    ensures
        due@ == crate::strategy::due(held@, seen.sight(), cost@),
        due@.total() <= held@.total() + cost@.total(),
{
    proof {
        lemma_mine(*seen);
    }
    let (k, _) = seen.seats();
    left_over(add_costs(cost, held), seen.game.seats[k].pool)
}

/// Expand the requested counts in card order, bounded by the hand.
fn held_of(wanted: &[usize], Ghost(hand): Ghost<Seq<HandCard<nat>>>) -> (list: Vec<usize>)
    requires
        forall|c: int| 0 <= c < wanted@.len() ==> #[trigger] wanted@[c] <= copies_in(hand, c as nat),
    ensures
        cards_of(list@) == listing(marked_copies(wanted@)),
        list@.len() <= hand.len(),
        forall|i: int| 0 <= i < list@.len() ==> #[trigger] list@[i] < wanted@.len(),
{
    let ghost all = marked_copies(wanted@);
    proof {
        lemma_listing_len(all);
        lemma_count_bound(all.map_values(|run: (nat, nat)| run.1), hand);
    }
    let mut list: Vec<usize> = Vec::new();
    let mut card = 0;
    assert(cards_of(list@) =~= listing(all.take(0)));
    while card < wanted.len()
        invariant
            card <= wanted@.len(),
            all == marked_copies(wanted@),
            listing(all).len() <= hand.len(),
            cards_of(list@) == listing(all.take(card as int)),
            forall|j: int| 0 <= j < list@.len() ==> #[trigger] list@[j] < wanted@.len(),
        decreases wanted@.len() - card,
    {
        let count = wanted[card];
        assert(all[card as int] == (card as nat, count as nat));
        let mut copy = 0;
        while copy < count
            invariant
                copy <= count,
                card < wanted@.len(),
                cards_of(list@) == listing(all.take(card as int)) + Seq::new(
                    copy as nat,
                    |j: int| card as nat,
                ),
                forall|j: int| 0 <= j < list@.len() ==> #[trigger] list@[j] < wanted@.len(),
            decreases count - copy,
        {
            let ghost had = list@;
            list.push(card);
            assert(cards_of(list@) =~= cards_of(had).push(card as nat));
            copy += 1;
            assert(cards_of(list@) =~= listing(all.take(card as int)) + Seq::new(
                copy as nat,
                |j: int| card as nat,
            ));
        }
        assert(all.take(card + 1).drop_last() =~= all.take(card as int));
        card += 1;
    }
    proof {
        assert(all.take(card as int) =~= all);
        assert(cards_of(list@).len() == list@.len());
    }
    list
}

pub open spec fn marked_copies(wanted: Seq<usize>) -> Seq<(nat, nat)> {
    Seq::new(wanted.len(), |c: int| (c as nat, wanted[c] as nat))
}

/// Count a new legend once, and one already controlled zero times.
fn available_of(seen: &Seen, c: usize) -> (n: usize)
    requires ready(*seen), c < seen.game.catalog.cards@.len(),
    ensures n == available(seen.sight(), c as nat),
{
    proof { lemma_mine(*seen); }
    let (k, _) = seen.seats();
    let held = copies_held(seen.game.seats[k].hand.as_slice(), c);
    let card = &seen.game.catalog.cards[c];
    assert(seen.sight().game.cards[c as int] == card@);
    if !card.supertypes.legendary || held == 0 {
        held
    } else if seen.game.duplicate_legend_of(k, c) {
        0
    } else if matches!(card.kind, Kind::Creature) && card.toughness == 0 {
        held
    } else {
        1
    }
}

/// The lands held that could be played for mana now.
fn playable_of(seen: &Seen) -> (lands: Vec<usize>)
    requires
        ready(*seen),
    ensures
        cards_of(lands@) == playable_lands(seen.sight()),
        lands@.len() <= MOST_CARDS,
        forall|i: int|
            0 <= i < lands@.len() ==> #[trigger] lands@[i] < seen.game.catalog.cards@.len(),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, _) = seen.seats();
    assert(v.game.stack.len() == seen.game.stack@.len());
    let main = matches!(seen.game.phase, Phase::FirstMain | Phase::SecondMain) && seat_index(
        seen.game.active,
    ) == k && seen.game.stack.is_empty() && seen.game.priority.is_some();
    assert(main == (own_main(v.game, v.me) && v.game.priority is Some));
    if !main {
        let lands: Vec<usize> = Vec::new();
        assert(cards_of(lands@) =~= Seq::empty());
        return lands;
    }
    let cards = seen.game.catalog.cards.as_slice();
    let mut wanted: Vec<usize> = Vec::new();
    while wanted.len() < cards.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            faces == faces_of(cards@),
            faces == v.game.cards,
            cards@ == seen.game.catalog.cards@,
            wanted@.len() <= cards@.len(),
            forall|c: int| 0 <= c < wanted@.len() ==> #[trigger] wanted@[c] == land_copies(v, c as nat),
        decreases cards@.len() - wanted@.len(),
    {
        let c = wanted.len();
        assert(faces[c as int] == cards@[c as int]@);
        let made = yields_of(&cards[c]);
        assert(wides(made@).len() == made@.len());
        wanted.push(if matches!(cards[c].kind, Kind::Land) && !made.is_empty() {
            available_of(seen, c)
        } else { 0 });
    }
    let lands = held_of(wanted.as_slice(), Ghost(mine(v).hand));
    assert(marked_copies(wanted@) =~= land_runs(v));
    lands
}

pub open spec fn each_cards(all: Seq<Vec<usize>>) -> Seq<Seq<nat>> {
    all.map_values(|taken: Vec<usize>| cards_of(taken@))
}

/// The ways of taking `n` of `list` from `start` on, earliest first.
fn takings_of(list: &[usize], start: usize, n: usize, Ghost(most): Ghost<nat>) -> (all: Vec<Vec<usize>>)
    requires
        start <= list@.len(),
        forall|i: int| 0 <= i < list@.len() ==> #[trigger] list@[i] < most,
    ensures
        each_cards(all@) == takings(cards_of(list@).skip(start as int), n as nat),
        forall|j: int, i: int|
            0 <= j < all@.len() && 0 <= i < all@[j]@.len() ==> #[trigger] all@[j]@[i] < most,
        forall|j: int| 0 <= j < all@.len() ==> (#[trigger] all@[j])@.len() == n,
    decreases list@.len() - start,
{
    let ghost here = cards_of(list@).skip(start as int);
    let mut all: Vec<Vec<usize>> = Vec::new();
    if n == 0 {
        all.push(Vec::new());
        assert(cards_of(all@[0]@) =~= Seq::empty());
        assert(each_cards(all@) =~= takings(here, 0));
        return all;
    }
    if start == list.len() {
        assert(each_cards(all@) =~= takings(here, n as nat));
        return all;
    }
    assert(here.drop_first() =~= cards_of(list@).skip(start + 1));
    assert(here[0] == list@[start as int] as nat);
    let ghost first = list@[start as int] as nat;
    let with = takings_of(list, start + 1, n - 1, Ghost(most));
    let without = takings_of(list, start + 1, n, Ghost(most));
    let ghost prepend = |taken: Seq<nat>| seq![first] + taken;
    let mut j = 0;
    while j < with.len()
        invariant
            start < list@.len(),
            n > 0,
            first == list@[start as int] as nat,
            list@[start as int] < most,
            prepend == (|taken: Seq<nat>| seq![first] + taken),
            j <= with@.len(),
            all@.len() == j,
            forall|x: int| 0 <= x < j ==> cards_of((#[trigger] all@[x])@) == prepend(cards_of(with@[x]@)),
            forall|x: int, i: int|
                0 <= x < all@.len() && 0 <= i < all@[x]@.len() ==> #[trigger] all@[x]@[i] < most,
            forall|x: int| 0 <= x < all@.len() ==> (#[trigger] all@[x])@.len() == n,
            forall|x: int, i: int|
                0 <= x < with@.len() && 0 <= i < with@[x]@.len() ==> #[trigger] with@[x]@[i] < most,
            forall|x: int| 0 <= x < with@.len() ==> (#[trigger] with@[x])@.len() == n - 1,
        decreases with@.len() - j,
    {
        let mut taken: Vec<usize> = Vec::new();
        taken.push(list[start]);
        let mut i = 0;
        while i < with[j].len()
            invariant
                start < list@.len(),
                j < with@.len(),
                i <= with@[j as int]@.len(),
                taken@ == seq![list@[start as int]] + with@[j as int]@.take(i as int),
                list@[start as int] < most,
                forall|x: int, i: int|
                    0 <= x < with@.len() && 0 <= i < with@[x]@.len() ==> #[trigger] with@[x]@[i] < most,
            decreases with@[j as int]@.len() - i,
        {
            taken.push(with[j][i]);
            i += 1;
            assert(taken@ =~= seq![list@[start as int]] + with@[j as int]@.take(i as int));
        }
        assert(with@[j as int]@.take(i as int) =~= with@[j as int]@);
        assert(cards_of(taken@) =~= prepend(cards_of(with@[j as int]@)));
        all.push(taken);
        j += 1;
    }
    let ghost front = all@;
    let mut j = 0;
    while j < without.len()
        invariant
            j <= without@.len(),
            all@ == front + all@.skip(front.len() as int),
            all@.len() == front.len() + j,
            forall|x: int|
                0 <= x < j ==> cards_of((#[trigger] all@[front.len() + x])@) == cards_of(without@[x]@),
            forall|x: int| 0 <= x < front.len() ==> #[trigger] all@[x] == front[x],
            forall|x: int, i: int|
                0 <= x < all@.len() && 0 <= i < all@[x]@.len() ==> #[trigger] all@[x]@[i] < most,
            forall|x: int| 0 <= x < all@.len() ==> (#[trigger] all@[x])@.len() == n,
            forall|x: int, i: int|
                0 <= x < without@.len() && 0 <= i < without@[x]@.len() ==> #[trigger] without@[x]@[i]
                    < most,
            forall|x: int| 0 <= x < without@.len() ==> (#[trigger] without@[x])@.len() == n,
        decreases without@.len() - j,
    {
        let taken = vstd::slice::slice_to_vec(without[j].as_slice());
        assert(taken@ =~= without@[j as int]@);
        let ghost had = all@;
        all.push(taken);
        assert(all@ =~= front + all@.skip(front.len() as int));
        assert forall|x: int| 0 <= x < j + 1 implies cards_of((#[trigger] all@[front.len() + x])@)
            == cards_of(without@[x]@) by {
            if x < j {
                assert(all@[front.len() + x] == had[front.len() + x]);
            }
        }
        j += 1;
    }
    proof {
        let a = takings(here.drop_first(), (n - 1) as nat).map_values(prepend);
        let b = takings(here.drop_first(), n as nat);
        assert(each_cards(with@) == takings(here.drop_first(), (n - 1) as nat));
        assert(each_cards(without@) == b);
        assert(a.len() == each_cards(with@).len() == with@.len());
        assert(b.len() == without@.len());
        assert forall|x: int| 0 <= x < all@.len() implies #[trigger] each_cards(all@)[x] == (a + b)[x] by {
            if x < front.len() {
                assert(all@[x] == front[x]);
                assert(each_cards(with@)[x] == cards_of(with@[x]@));
            } else {
                let y = x - front.len();
                assert(all@[front.len() + y] == all@[x]);
                assert(each_cards(without@)[y] == cards_of(without@[y]@));
            }
        }
        assert(each_cards(all@) =~= a + b);
        assert(takings(here, n as nat) == a + b);
    }
    all
}

/// Whether the sources and these lands pay `due`.
fn pays_of(seen: &Seen, from: &[Vec<Five<usize>>], lands: &[usize], due: Cost) -> (can: bool)
    requires
        ready(*seen),
        modest(from@),
        due@.total() <= MOST_ASKED,
        forall|i: int|
            0 <= i < lands@.len() ==> #[trigger] lands@[i] < seen.game.catalog.cards@.len(),
    ensures
        can == pays(state_of(seen.game).cards, sourced(from@), cards_of(lands@), due@),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost faces = state_of(seen.game).cards;
    let mut all: Vec<Vec<Five<usize>>> = Vec::new();
    let mut i = 0;
    while i < from.len()
        invariant
            i <= from@.len(),
            modest(from@),
            all@.len() == i,
            modest(all@),
            forall|x: int| 0 <= x < i ==> (#[trigger] all@[x])@ == from@[x]@,
        decreases from@.len() - i,
    {
        let source = vstd::slice::slice_to_vec(from[i].as_slice());
        assert(source@ =~= from@[i as int]@);
        all.push(source);
        i += 1;
    }
    let mut j = 0;
    while j < lands.len()
        invariant
            ready(*seen),
            faces == state_of(seen.game).cards,
            faces == faces_of(seen.game.catalog.cards@),
            j <= lands@.len(),
            forall|i: int|
                0 <= i < lands@.len() ==> #[trigger] lands@[i] < seen.game.catalog.cards@.len(),
            all@.len() == from@.len() + j,
            modest(all@),
            forall|x: int| 0 <= x < from@.len() ==> (#[trigger] all@[x])@ == from@[x]@,
            forall|x: int|
                0 <= x < j ==> wides((#[trigger] all@[from@.len() + x])@) == yields(
                    faces[lands@[x] as int],
                ),
        decreases lands@.len() - j,
    {
        let c = lands[j];
        assert(faces[c as int] == seen.game.catalog.cards@[c as int]@);
        let made = yields_of(&seen.game.catalog.cards[c]);
        assert(tame(faces));
        assert forall|a: int| 0 <= a < made@.len() implies mana_total(widen(#[trigger] made@[a]))
            <= MOST_ADDED by {
            lemma_yields_small(faces, c as int, a);
            assert(wides(made@)[a] == widen(made@[a]));
        }
        all.push(made);
        j += 1;
    }
    assert(sourced(all@) =~= sourced(from@) + land_yields(faces, cards_of(lands@))) by {
        let want = sourced(from@) + land_yields(faces, cards_of(lands@));
        assert forall|x: int| 0 <= x < all@.len() implies #[trigger] sourced(all@)[x] == want[x] by {
            if x >= from@.len() {
                let y = x - from@.len();
                assert(all@[from@.len() + y] == all@[x]);
            }
        }
    }
    payable_of(all.as_slice(), due)
}

/// How few lands must be played for the sources to pay `due`, and the ways of
/// taking that many.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
fn fewest_of(seen: &Seen, from: &[Vec<Five<usize>>], due: Cost) -> (found: Option<Vec<Vec<usize>>>)
    requires
        ready(*seen),
        modest(from@),
        due@.total() <= MOST_ASKED,
    ensures
        match found {
            Some(all) => {
                &&& fewest(seen.sight(), sourced(from@), due@) matches Some(n)
                &&& each_cards(all@) == takings(playable_lands(seen.sight()), n as nat)
                &&& exists|j: int|
                    0 <= j < all@.len() && #[trigger] pays(
                        state_of(seen.game).cards,
                        sourced(from@),
                        each_cards(all@)[j],
                        due@,
                    )
                &&& forall|j: int, i: int|
                    0 <= j < all@.len() && 0 <= i < all@[j]@.len() ==> #[trigger] all@[j]@[i]
                        < seen.game.catalog.cards@.len()
                &&& forall|j: int| 0 <= j < all@.len() ==> (#[trigger] all@[j])@.len() == n
            },
            None => fewest(seen.sight(), sourced(from@), due@) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let ghost held = playable_lands(v);
    let ghost sources = sourced(from@);
    let lands = playable_of(seen);
    let (k, _) = seen.seats();
    let seat = &seen.game.seats[k];
    let left = seat.land_allowance.saturating_sub(seat.lands_played);
    assert(left == plays_left(mine(v)));
    let most = least_number(left, lands.len());
    assert(cards_of(lands@).len() == lands@.len());
    let ghost holds = |n: int| funded_by(faces, sources, takings(held, n as nat), due@);
    let ghost span = smaller(plays_left(mine(v)), held.len()) + 1;
    assert(fewest(v, sources, due@) == first(span, holds));
    let mut n = 0;
    while n <= most
        invariant
            ready(*seen),
            v == seen.sight(),
            faces == state_of(seen.game).cards,
            sources == sourced(from@),
            modest(from@),
            due@.total() <= MOST_ASKED,
            held == cards_of(lands@),
            held == playable_lands(v),
            forall|i: int|
                0 <= i < lands@.len() ==> #[trigger] lands@[i] < seen.game.catalog.cards@.len(),
            most <= MOST_CARDS,
            span == most + 1,
            n <= most + 1,
            holds == (|n: int| funded_by(faces, sources, takings(held, n as nat), due@)),
            fewest(v, sources, due@) == first(span, holds),
            forall|x: int| 0 <= x < n ==> !#[trigger] holds(x),
        decreases most + 1 - n,
    {
        let all = takings_of(lands.as_slice(), 0, n, Ghost(seen.game.catalog.cards@.len()));
        assert(cards_of(lands@).skip(0) =~= held);
        let mut j = 0;
        while j < all.len()
            invariant
                ready(*seen),
                v == seen.sight(),
                faces == v.game.cards,
                faces == state_of(seen.game).cards,
                fewest(v, sources, due@) == first(span, holds),
                sources == sourced(from@),
                modest(from@),
                due@.total() <= MOST_ASKED,
                j <= all@.len(),
                span == most + 1,
                n <= most,
                holds == (|n: int| funded_by(faces, sources, takings(held, n as nat), due@)),
                forall|x: int| 0 <= x < n ==> !#[trigger] holds(x),
                held == playable_lands(v),
                each_cards(all@) == takings(held, n as nat),
                each_cards(all@).len() == all@.len(),
                forall|x: int| 0 <= x < all@.len() ==> (#[trigger] all@[x])@.len() == n,
                forall|x: int, i: int|
                    0 <= x < all@.len() && 0 <= i < all@[x]@.len() ==> #[trigger] all@[x]@[i]
                        < seen.game.catalog.cards@.len(),
                forall|x: int|
                    0 <= x < j ==> !#[trigger] pays(faces, sources, each_cards(all@)[x], due@),
            decreases all@.len() - j,
        {
            assert(each_cards(all@)[j as int] == cards_of(all@[j as int]@));
            assert forall|i: int| 0 <= i < all@[j as int]@.len() implies #[trigger] all@[j as int]@[i]
                < seen.game.catalog.cards@.len() by {}
            if pays_of(seen, from, all[j].as_slice(), due) {
                proof {
                    assert(pays(faces, sources, each_cards(all@)[j as int], due@));
                    let rows = takings(held, n as nat);
                    assert(j < rows.len());
                    assert(exists|i: int| 0 <= i < rows.len() && pays(faces, sources, #[trigger] rows[i], due@));
                    assert(funded_by(faces, sources, rows, due@));
                    assert(takings(held, (n as int) as nat) == rows);
                    assert(holds(n as int));
                    lemma_first(span, holds);
                    lemma_first_some(span, holds, n as int);
                    assert(first(span, holds) == Some(n as int));
                }
                return Some(all);
            }
            j += 1;
        }
        assert(!holds(n as int));
        n += 1;
    }
    proof {
        lemma_first(span, holds);
    }
    None
}

/// Whether a cost counts: payable with the sources and the lands that can be
/// played.
fn counts_of(held: Cost, seen: &Seen, cost: Cost, source: Option<usize>) -> (can: bool)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        cost@.total() <= MOST_HELD,
    ensures
        can == counts(
            held@,
            seen.sight(),
            cost@,
            match source {
                Some(i) => Some(i as int),
                None => None,
            },
        ),
{
    let from = sources_of(seen, source);
    fewest_of(seen, from.as_slice(), due_of(held, seen, cost)).is_some()
}

/// How many spells held, other than those `used`, are payable with these lands.
fn others_of(held: Cost, seen: &Seen, from: &[Vec<Five<usize>>], used: &[usize], lands: &[usize]) -> (n:
    usize)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        modest(from@),
        forall|i: int|
            0 <= i < lands@.len() ==> #[trigger] lands@[i] < seen.game.catalog.cards@.len(),
    ensures
        n == others(held@, seen.sight(), sourced(from@), cards_of(used@), cards_of(lands@)),
        n <= MOST_CARDS,
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, _) = seen.seats();
    let cards = seen.game.catalog.cards.as_slice();
    let hand = seen.game.seats[k].hand.as_slice();
    let ghost each = Seq::new(
        faces.len(),
        |c: int|
            if is_spell(faces[c]) && pays(
                faces,
                sourced(from@),
                cards_of(lands@),
                crate::strategy::due(held@, v, faces[c].cost),
            ) {
                let copies = copies_in(mine(v).hand, c as nat);
                let gone = cards_of(used@).to_multiset().count(c as nat);
                if gone < copies {
                    (copies - gone) as nat
                } else {
                    0
                }
            } else {
                0
            },
    );
    proof {
        lemma_count_bound(each, mine(v).hand);
        assert(each.take(0) =~= Seq::empty());
    }
    let mut n: usize = 0;
    let mut c = 0;
    while c < cards.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            held@.total() <= MOST_HELD,
            modest(from@),
            faces == faces_of(cards@),
            faces == state_of(seen.game).cards,
            cards@ == seen.game.catalog.cards@,
            hand_of(hand@) == mine(v).hand,
            hand@.len() <= MOST_CARDS,
            forall|i: int|
                0 <= i < lands@.len() ==> #[trigger] lands@[i] < seen.game.catalog.cards@.len(),
            each == Seq::new(
                faces.len(),
                |c: int|
                    if is_spell(faces[c]) && pays(
                        faces,
                        sourced(from@),
                        cards_of(lands@),
                        crate::strategy::due(held@, v, faces[c].cost),
                    ) {
                        let copies = copies_in(mine(v).hand, c as nat);
                        let gone = cards_of(used@).to_multiset().count(c as nat);
                        if gone < copies {
                            (copies - gone) as nat
                        } else {
                            0
                        }
                    } else {
                        0
                    },
            ),
            total(each) <= hand@.len(),
            c <= cards@.len(),
            n == total(each.take(c as int)),
        decreases cards@.len() - c,
    {
        assert(faces[c as int] == cards@[c as int]@);
        assert(tame(faces));
        assert(faces[c as int].cost.total() <= MOST_COST);
        proof {
            assert(each.take(c + 1).drop_last() =~= each.take(c as int));
            lemma_total_take(each, c + 1);
        }
        if !matches!(cards[c].kind, Kind::Land) && pays_of(
            seen,
            from,
            lands,
            due_of(held, seen, cards[c].cost),
        ) {
            let copies = copies_held(hand, c);
            let gone = times(used, c);
            if gone < copies {
                n += copies - gone;
            }
        }
        c += 1;
    }
    assert(each.take(c as int) =~= each);
    n
}

/// How often `card` is in `list`.
fn times(list: &[usize], card: usize) -> (n: usize)
    ensures
        n == cards_of(list@).to_multiset().count(card as nat),
{
    let ghost all = cards_of(list@);
    let mut n = 0;
    let mut i = 0;
    proof {
        broadcast use group_to_multiset_ensures;

        assert(all.take(0) =~= Seq::empty());
        assert(all.take(0).to_multiset().len() == 0);
    }
    while i < list.len()
        invariant
            i <= list@.len(),
            all == cards_of(list@),
            n == all.take(i as int).to_multiset().count(card as nat),
            n <= i,
        decreases list@.len() - i,
    {
        proof {
            broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

            assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
            assert(all[i as int] == list@[i as int] as nat);
        }
        if list[i] == card {
            n += 1;
        }
        i += 1;
    }
    assert(all.take(i as int) =~= all);
    n
}

/// The lands to play before paying `cost`.
fn lands_needed_of(
    held: Cost,
    seen: &Seen,
    from: &[Vec<Five<usize>>],
    cost: Cost,
    used: &[usize],
) -> (found: Option<Vec<usize>>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        cost@.total() <= MOST_HELD,
        modest(from@),
    ensures
        match found {
            Some(lands) => lands_needed(held@, seen.sight(), sourced(from@), cost@, cards_of(used@))
                == Some(cards_of(lands@)) && forall|i: int|
                0 <= i < lands@.len() ==> #[trigger] lands@[i] < seen.game.catalog.cards@.len(),
            None => lands_needed(held@, seen.sight(), sourced(from@), cost@, cards_of(used@)) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let due = due_of(held, seen, cost);
    let all = fewest_of(seen, from, due)?;
    let ghost list = each_cards(all@);
    let ghost wanted = Seq::new(
        list.len(),
        |j: int|
            if pays(faces, sourced(from@), list[j], due@) {
                Some(seq![-(others(held@, v, sourced(from@), cards_of(used@), list[j]) as int)])
            } else {
                None
            },
    );
    let mut keys: Vec<Option<Vec<i128>>> = Vec::new();
    while keys.len() < all.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            faces == state_of(seen.game).cards,
            held@.total() <= MOST_HELD,
            modest(from@),
            due@.total() <= MOST_ASKED,
            list == each_cards(all@),
            forall|j: int, i: int|
                0 <= j < all@.len() && 0 <= i < all@[j]@.len() ==> #[trigger] all@[j]@[i]
                    < seen.game.catalog.cards@.len(),
            wanted == Seq::new(
                list.len(),
                |j: int|
                    if pays(faces, sourced(from@), list[j], due@) {
                        Some(
                            seq![-(others(held@, v, sourced(from@), cards_of(used@), list[j]) as int)],
                        )
                    } else {
                        None
                    },
            ),
            keys@.len() <= all@.len(),
            keys_of(keys@) == wanted.take(keys@.len() as int),
        decreases all@.len() - keys@.len(),
    {
        let j = keys.len();
        assert(list[j as int] == cards_of(all@[j as int]@));
        assert forall|i: int| 0 <= i < all@[j as int]@.len() implies #[trigger] all@[j as int]@[i]
            < seen.game.catalog.cards@.len() by {}
        let key = if pays_of(seen, from, all[j].as_slice(), due) {
            let n = others_of(held, seen, from, used, all[j].as_slice());
            let key = vec![-(n as i128)];
            assert(ints(key@) =~= seq![-(n as int)]);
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
        let j = choose|j: int|
            0 <= j < all@.len() && #[trigger] pays(faces, sourced(from@), list[j], due@);
        lemma_least_some(wanted, j);
    }
    let best = least_of(keys.as_slice()).unwrap();
    let taken = vstd::slice::slice_to_vec(all[best].as_slice());
    assert(taken@ =~= all@[best as int]@);
    assert(list[best as int] == cards_of(all@[best as int]@));
    Some(taken)
}

/// Play the first of the lands needed, if any are.
fn land_first_of(held: Cost, seen: &Seen, from: &[Vec<Five<usize>>], cost: Cost, used: &[usize]) -> (m:
    Option<Action>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        cost@.total() <= MOST_HELD,
        modest(from@),
    ensures
        match m {
            Some(m) => land_first(held@, seen.sight(), sourced(from@), cost@, cards_of(used@)) == Some(
                m@,
            ),
            None => land_first(held@, seen.sight(), sourced(from@), cost@, cards_of(used@)) is None,
        },
{
    let lands = lands_needed_of(held, seen, from, cost, used)?;
    if lands.is_empty() {
        assert(cards_of(lands@).len() == 0);
        None
    } else {
        assert(cards_of(lands@)[0] == lands@[0] as nat);
        Some(Action::PlayLand(lands[0]))
    }
}

fn one_of(k: usize) -> (mana: Five<usize>)
    requires
        k < 5,
    ensures
        widen(mana) == one(k as int),
{
    let mana = Five {
        w: if k == 0 { 1usize } else { 0 },
        u: if k == 1 { 1 } else { 0 },
        b: if k == 2 { 1 } else { 0 },
        r: if k == 3 { 1 } else { 0 },
        g: if k == 4 { 1 } else { 0 },
    };
    assert(widen(mana) =~= one(k as int));
    mana
}

fn count_in(mana: Five<usize>, k: usize) -> (n: usize)
    requires
        k < 5,
    ensures
        n == widen(mana).at(k as int),
{
    if k == 0 {
        mana.w
    } else if k == 1 {
        mana.u
    } else if k == 2 {
        mana.b
    } else if k == 3 {
        mana.r
    } else {
        mana.g
    }
}

fn plus(a: Five<usize>, b: Five<usize>) -> (sum: Five<usize>)
    requires
        mana_total(widen(a)) + mana_total(widen(b)) <= usize::MAX,
    ensures
        widen(sum) == five(|k: int| widen(a).at(k) + widen(b).at(k)),
        mana_total(widen(sum)) == mana_total(widen(a)) + mana_total(widen(b)),
{
    let sum = Five { w: a.w + b.w, u: a.u + b.u, b: a.b + b.b, r: a.r + b.r, g: a.g + b.g };
    assert(widen(sum) =~= five(|k: int| widen(a).at(k) + widen(b).at(k)));
    sum
}

/// The mana of the pool set aside for `cost`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn set_aside_of(from: &[Vec<Five<usize>>], pool: Five<usize>, cost: Cost, later: Cost) -> (aside:
    Five<usize>)
    requires
        later@.total() <= 2 * MOST_HELD,
        cost@.total() <= MOST_HELD,
        mana_total(widen(pool)) <= MOST_POOL + MOST_ADDED,
        modest(from@),
    ensures
        widen(aside) == set_aside(sourced(from@), widen(pool), cost@, later@),
        forall|k: int| 0 <= k < 5 ==> #[trigger] widen(aside).at(k) <= widen(pool).at(k),
        mana_total(widen(aside)) <= cost@.total(),
{
    let pips = cost.pips;
    let letters = Five {
        w: least_number(pips.w, pool.w),
        u: least_number(pips.u, pool.u),
        b: least_number(pips.b, pool.b),
        r: least_number(pips.r, pool.r),
        g: least_number(pips.g, pool.g),
    };
    let free = Five {
        w: pool.w - letters.w,
        u: pool.u - letters.u,
        b: pool.b - letters.b,
        r: pool.r - letters.r,
        g: pool.g - letters.g,
    };
    let ghost want_letters = five(|k: int| smaller(cost@.pips.at(k), widen(pool).at(k)));
    let ghost want_free = five(|k: int| (widen(pool).at(k) - want_letters.at(k)) as nat);
    assert(widen(letters) =~= want_letters);
    assert(widen(free) =~= want_free);
    let short = Cost {
        generic: 0,
        pips: Five {
            w: pips.w - letters.w,
            u: pips.u - letters.u,
            b: pips.b - letters.b,
            r: pips.r - letters.r,
            g: pips.g - letters.g,
        },
    };
    assert(short@ == ManaCost { generic: 0, pips: rest(cost@, want_letters).pips }) by {
        assert(short@.pips =~= rest(cost@, want_letters).pips);
    }
    let other = add_costs(later, short);
    assert(other@.total() + cost.generic <= 3 * MOST_HELD);
    let ghost sources = sourced(from@);
    let mut left = free;
    let mut taken = Five { w: 0usize, u: 0, b: 0, r: 0, g: 0 };
    let mut n = cost.generic;
    proof {
        let whole = spend_generic(sources, want_free, n as nat, other@);
        assert(five(|i: int| widen(taken).at(i) + whole.at(i)) =~= whole);
    }
    while n > 0
        invariant_except_break
            five(
                |i: int|
                    widen(taken).at(i) + spend_generic(sources, widen(left), n as nat, other@).at(i),
            ) =~= spend_generic(sources, want_free, cost.generic as nat, other@),
        invariant
            other@.total() <= 3 * MOST_HELD,
            other@.total() + n <= 3 * MOST_HELD,
            cost@.total() <= MOST_HELD,
            modest(from@),
            sources == sourced(from@),
            n <= cost.generic,
            want_free == widen(free),
            mana_total(widen(taken)) <= MOST_HELD,
            mana_total(widen(taken)) + n == cost.generic,
            forall|k: int|
                0 <= k < 5 ==> #[trigger] widen(taken).at(k) + widen(left).at(k) == widen(free).at(k),
            mana_total(widen(free)) <= MOST_POOL + MOST_ADDED,
        ensures
            widen(taken) =~= spend_generic(sources, want_free, cost.generic as nat, other@),
        decreases n,
    {
        let ghost under = |k: int| five(|i: int| (widen(left).at(i) - one(k).at(i)) as nat);
        let ghost keeps = |k: int|
            widen(left).at(k) > 0 && payable(
                sources,
                rest(generic((n - 1) as nat).add(other@), under(k)),
            );
        let mut good: Vec<bool> = Vec::new();
        while good.len() < 5
            invariant
                other@.total() <= 3 * MOST_HELD,
                other@.total() + n <= 3 * MOST_HELD,
                cost@.total() <= MOST_HELD,
                modest(from@),
                sources == sourced(from@),
                n <= cost.generic,
                n > 0,
                mana_total(widen(left)) <= MOST_POOL + MOST_ADDED,
                under == (|k: int| five(|i: int| (widen(left).at(i) - one(k).at(i)) as nat)),
                keeps == (|k: int|
                    widen(left).at(k) > 0 && payable(
                        sources,
                        rest(generic((n - 1) as nat).add(other@), under(k)),
                    )),
                good@.len() <= 5,
                forall|k: int| 0 <= k < good@.len() ==> #[trigger] good@[k] == keeps(k),
            decreases 5 - good@.len(),
        {
            let k = good.len();
            let mut fine = false;
            if count_in(left, k) > 0 {
                let one = one_of(k);
                let without = Five {
                    w: left.w - one.w,
                    u: left.u - one.u,
                    b: left.b - one.b,
                    r: left.r - one.r,
                    g: left.g - one.g,
                };
                assert(widen(without) =~= under(k as int));
                let fewer = Cost { generic: n - 1, pips: Five { w: 0, u: 0, b: 0, r: 0, g: 0 } };
                assert(fewer@.pips =~= generic((n - 1) as nat).pips);
                let due = left_over_more(add_costs(fewer, other), without);
                assert(due@.total() <= MOST_ASKED);
                fine = payable_of(from, due);
            }
            good.push(fine);
        }
        proof {
            lemma_marked(good@, 5, keeps);
        }
        let Some(k) = first_of(good.as_slice()) else {
            assert(spend_generic(sources, widen(left), n as nat, other@) == no_mana());
            assert(widen(taken) =~= spend_generic(sources, want_free, cost.generic as nat, other@));
            break;
        };
        assert(keeps(k as int));
        let one = one_of(k);
        let ghost before = taken;
        let ghost had = left;
        left = Five {
            w: left.w - one.w,
            u: left.u - one.u,
            b: left.b - one.b,
            r: left.r - one.r,
            g: left.g - one.g,
        };
        assert(widen(left) =~= under(k as int)) by {
            assert(under(k as int) =~= five(
                |i: int| (widen(had).at(i) - crate::strategy::one(k as int).at(i)) as nat,
            ));
        }
        taken = plus(taken, one);
        n -= 1;
        proof {
            let more = spend_generic(sources, widen(left), n as nat, other@);
            let now = spend_generic(sources, widen(had), (n + 1) as nat, other@);
            assert(first(5, keeps) == Some(k as int));
            assert(now =~= five(|i: int| crate::strategy::one(k as int).at(i) + more.at(i)));
            assert(widen(taken) =~= five(|i: int| widen(before).at(i) + widen(one).at(i)));
            assert(five(|i: int| widen(taken).at(i) + more.at(i)) =~= five(
                |i: int| widen(before).at(i) + now.at(i),
            ));
        }
    }
    let aside = Five {
        w: letters.w + taken.w,
        u: letters.u + taken.u,
        b: letters.b + taken.b,
        r: letters.r + taken.r,
        g: letters.g + taken.g,
    };
    assert(widen(aside) =~= set_aside(sources, widen(pool), cost@, later@));
    aside
}

/// The first ability of my permanent at `i` whose mana serves.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
fn mana_ability_of(
    seen: &Seen,
    from: &[Vec<Five<usize>>],
    cost: Cost,
    later: Cost,
    colour: Option<usize>,
    i: usize,
) -> (found: Option<usize>)
    requires
        ready(*seen),
        cost@.total() <= 1_000_000_000,
        later@.total() <= 2 * MOST_HELD,
        modest(from@),
        from@.len() == mine(seen.sight()).battlefield.len(),
        i < from@.len(),
        colour matches Some(k) ==> k < 5,
    ensures
        ({
            let v = seen.sight();
            let card = mine(v).battlefield[i as int].card as int;
            let k = match colour {
                Some(k) => Some(k as int),
                None => None,
            };
            match found {
                Some(a) => mana_ability(v, sourced(from@), cost@, later@, k, i as int) == Some(a as int)
                    && a < v.game.cards[card].abilities.len() && taps_mana(
                    v.game.cards[card].abilities[a as int],
                ) && sourced(from@)[i as int].len() > 0 && fits_payment(
                    sourced(from@),
                    mine(v).pool,
                    cost@,
                    later@,
                    k,
                    i as int,
                    added(v.game.cards[card].abilities[a as int].effects),
                ),
                None => mana_ability(v, sourced(from@), cost@, later@, k, i as int) is None,
            }
        }),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost field = mine(v).battlefield;
    let ghost faces = v.game.cards;
    let ghost sources = sourced(from@);
    let ghost kind = match colour {
        Some(k) => Some(k as int),
        None => None,
    };
    let (k, _) = seen.seats();
    let p = seen.game.seats[k].battlefield[i];
    assert(field[i as int] == permanent(p));
    assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[k as int].battlefield@[i as int]));
    let pool = seen.game.seats[k].pool;
    let card = &seen.game.catalog.cards[p.card];
    assert(faces[p.card as int] == card@);
    let ghost abilities = card@.abilities;
    let ghost good = |a: int|
        sources[i as int].len() > 0 && taps_mana(abilities[a]) && fits_payment(
            sources,
            mine(v).pool,
            cost@,
            later@,
            kind,
            i as int,
            added(abilities[a].effects),
        );
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < card.abilities.len()
        invariant
            ready(*seen),
                cost@.total() <= 1_000_000_000,
            later@.total() <= 2 * MOST_HELD,
            modest(from@),
            i < from@.len(),
            sources == sourced(from@),
            colour matches Some(k) ==> k < 5,
            kind == match colour {
                Some(k) => Some(k as int),
                None => None::<int>,
            },
            widen(pool) == mine(v).pool,
            mana_total(widen(pool)) <= MOST_POOL,
            faces == state_of(seen.game).cards,
            p.card < faces.len(),
            faces[p.card as int] == card@,
            abilities == card@.abilities,
            good == (|a: int|
                sources[i as int].len() > 0 && taps_mana(abilities[a]) && fits_payment(
                    sources,
                    mine(v).pool,
                    cost@,
                    later@,
                    kind,
                    i as int,
                    added(abilities[a].effects),
                )),
            marks@.len() <= card.abilities@.len(),
            forall|a: int| 0 <= a < marks@.len() ==> #[trigger] marks@[a] == good(a),
        decreases card.abilities@.len() - marks@.len(),
    {
        let a = marks.len();
        let skill = &card.abilities[a];
        assert(abilities[a as int] == skill@);
        assert(tame(faces));
        assert(small_list(faces[p.card as int].abilities[a as int].effects));
        let mut mark = false;
        assert(sources[i as int].len() == from@[i as int]@.len());
        if let (false, Some(output)) = (from[i].is_empty(), tapped_for(skill)) {
            let adds = match colour {
                Some(c) => count_in(output, c) > 0,
                None => true,
            };
            if adds {
                let more = plus(pool, output);
                let mut others: Vec<Vec<Five<usize>>> = Vec::new();
                while others.len() < from.len()
                    invariant
                        others@.len() <= from@.len(),
                        modest(from@),
                        modest(others@),
                        i < from@.len(),
                        forall|x: int|
                            0 <= x < others@.len() ==> (#[trigger] others@[x])@ == if x == i {
                                Seq::<Five<usize>>::empty()
                            } else {
                                from@[x]@
                            },
                    decreases from@.len() - others@.len(),
                {
                    let x = others.len();
                    let source = if x == i {
                        Vec::new()
                    } else {
                        let copy = vstd::slice::slice_to_vec(from[x].as_slice());
                        assert(copy@ =~= from@[x as int]@);
                        copy
                    };
                    others.push(source);
                }
                assert(sourced(others@) =~= sources.update(i as int, Seq::empty())) by {
                    assert forall|x: int| 0 <= x < others@.len() implies #[trigger] sourced(
                        others@,
                    )[x] == sources.update(i as int, Seq::empty())[x] by {
                        if x == i {
                            assert(wides(others@[x]@) =~= Seq::empty());
                        }
                    }
                }
                let aside = set_aside_of(others.as_slice(), more, cost, later);
                assert(widen(aside).at(0) <= widen(more).at(0) && widen(aside).at(1) <= widen(
                    more,
                ).at(1) && widen(aside).at(2) <= widen(more).at(2));
                assert(widen(aside).at(3) <= widen(more).at(3) && widen(aside).at(4) <= widen(
                    more,
                ).at(4));
                let surplus = Five {
                    w: more.w - aside.w,
                    u: more.u - aside.u,
                    b: more.b - aside.b,
                    r: more.r - aside.r,
                    g: more.g - aside.g,
                };
                assert(widen(surplus) =~= five(
                    |k: int| (widen(more).at(k) - widen(aside).at(k)) as nat,
                ));
                let due = add_costs(
                    left_over_more(cost, aside),
                    left_over_more(later, surplus),
                );
                mark = payable_of(others.as_slice(), due);
            }
        }
        marks.push(mark);
    }
    proof {
        lemma_marked(marks@, abilities.len(), good);
    }
    first_of(marks.as_slice())
}

/// [`left_over`] of a pool an ability has just added to.
fn left_over_more(cost: Cost, pool: Five<usize>) -> (left: Cost)
    requires
        mana_total(widen(pool)) <= MOST_POOL + MOST_ADDED,
        cost@.total() <= usize::MAX,
    ensures
        left@ == rest(cost@, widen(pool)),
        left@.total() <= cost@.total(),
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

/// The next move towards a use that costs `cost`.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
fn toward_of(
    held: Cost,
    seen: &Seen,
    cost: Cost,
    later: Cost,
    used: &[usize],
    source: Option<usize>,
    deed: Deal,
) -> (m: Action)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        later@.total() <= MOST_HELD / 2,
        cost@.total() <= 1_000_000_000,
        source matches Some(i) ==> i < mine(seen.sight()).battlefield.len(),
    ensures
        m@ == toward(
            held@,
            seen.sight(),
            cost@,
            later@,
            cards_of(used@),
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
    let (k, _) = seen.seats();
    let pool = seen.game.seats[k].pool;
    let from = sources_of(seen, source);
    let ghost sources = sourced(from@);
    let other = add_costs(later, held);
    let aside = set_aside_of(from.as_slice(), pool, cost, other);
    if let Some(play) = land_first_of(held, seen, from.as_slice(), add_costs(cost, later), used) {
        return play;
    }
    let left = left_over(cost, aside);
    if total_of(left) == 0 {
        return match deed {
            Deal::Cast(card, target) => Action::Cast(card, aside, target),
            Deal::Activate(number, ability, target) => Action::Activate(
                number,
                ability,
                aside,
                target,
            ),
        };
    }
    let colour = wanted_colour_of(left);
    let ghost kind = match colour {
        Some(c) => Some(c as int),
        None => None,
    };
    assert(kind == wanted_colour(left@, 0));
    let field = seen.game.seats[k].battlefield.as_slice();
    let ghost there = mine(v).battlefield;
    let ghost wanted = mana_keys(v, sources, cost@, other@, kind);
    let mut keys: Vec<Option<Vec<i128>>> = Vec::new();
    while keys.len() < field.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            held@.total() <= MOST_HELD,
            cost@.total() <= 1_000_000_000,
            other@.total() <= 2 * MOST_HELD,
            modest(from@),
            sources == sourced(from@),
            from@.len() == there.len(),
            there == mine(v).battlefield,
            there == field_of(field@),
            colour matches Some(c) ==> c < 5,
            kind == match colour {
                Some(c) => Some(c as int),
                None => None::<int>,
            },
            wanted == mana_keys(v, sources, cost@, other@, kind),
            keys@.len() <= field@.len(),
            keys_of(keys@) == wanted.take(keys@.len() as int),
        decreases field@.len() - keys@.len(),
    {
        let i = keys.len();
        let p = field[i];
        assert(there[i as int] == permanent(p));
        let key = if mana_ability_of(seen, from.as_slice(), cost, other, colour, i).is_some() {
            let key = vec![p.card as i128, p.number as i128];
            assert(ints(key@) =~= by_card()(there[i as int]));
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
    let Some(i) = least_of(keys.as_slice()) else { return Action::Pass };
    let ability = mana_ability_of(seen, from.as_slice(), cost, other, colour, i).unwrap();
    assert(there[i as int] == permanent(field@[i as int]));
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

// ---- Which instant, which ability. ----

/// What an ability is wanted for.
#[derive(Clone, Copy)]
pub enum Need {
    Kills(usize),
    /// To kill a creature, by sacrificing one.
    Throws,
}

pub open spec fn needed_by(v: Sight, need: Need, i: int, a: Ability) -> bool {
    match need {
        Need::Kills(life) => damage_total(a.effects) > 0 && damage_total(a.effects) >= life,
        Need::Throws => throws(v)(i, a),
    }
}

/// Whether every effect of the list with a target may affect the permanent.
fn exposes_it(seen: &Seen, effects: &[Deed], p: Permanent<usize>) -> (does: bool)
    requires
        ready(*seen),
        small_list(deeds(effects@)),
        p.card < seen.game.catalog.cards@.len(),
    ensures
        does == exposed(state_of(seen.game).cards, deeds(effects@), permanent(p)),
{
    let cards = seen.game.catalog.cards.as_slice();
    let card = &cards[p.card];
    assert(faces_of(cards@)[p.card as int] == card@);
    if card.keywords.hexproof || p.granted.hexproof || !matches!(card.kind, Kind::Creature) {
        return false;
    }
    let ghost all = deeds(effects@);
    let mut j = 0;
    while j < effects.len()
        invariant
            ready(*seen),
            j <= effects@.len(),
            all == deeds(effects@),
            p.card < seen.game.catalog.cards@.len(),
            forall|i: int|
                0 <= i < j && #[trigger] all[i] is Destroy ==> can_target(
                    state_of(seen.game).cards,
                    all[i],
                    permanent(p),
                ),
        decreases effects@.len() - j,
    {
        assert(all[j as int] == effects@[j as int]@);
        if matches!(effects[j], Deed::Destroy(..)) && !seen.game.targets(effects[j], p) {
            assert(all[j as int] is Destroy);
            return false;
        }
        j += 1;
    }
    true
}

/// Whether the list destroys or can kill the permanent.
fn hits_it(seen: &Seen, effects: &[Deed], p: Permanent<usize>, touch: bool) -> (does: bool)
    requires
        ready(*seen),
        p.damage <= MOST_DAMAGE,
        p.bonus_toughness <= MOST_POWER,
        small_list(deeds(effects@)),
        p.card < seen.game.catalog.cards@.len(),
    ensures
        does == hits(state_of(seen.game).cards, deeds(effects@), permanent(p), touch),
{
    let cards = seen.game.catalog.cards.as_slice();
    let card = &cards[p.card];
    assert(faces_of(cards@)[p.card as int] == card@);
    let destroys = destroying(effects);
    let damage = damage_of(effects);
    if !exposes_it(seen, effects, p) || card.keywords.indestructible || p.granted.indestructible
        || !(destroys || damage > 0) {
        return false;
    }
    destroys || touch || p.damage + damage >= card.toughness + p.bonus_toughness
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

/// The place of the strongest creature of the opponent that the list hits.
fn victim_of(seen: &Seen, effects: &[Deed], touch: bool) -> (found: Option<usize>)
    requires
        ready(*seen),
        small_list(deeds(effects@)),
    ensures
        match found {
            Some(i) => victim(seen.sight(), deeds(effects@), touch) == Some(i as int) && i < theirs(
                seen.sight(),
            ).battlefield.len(),
            None => victim(seen.sight(), deeds(effects@), touch) is None,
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
    let ghost holds = |p: Permanent<nat>| hits(cards, deeds(effects@), p, touch);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            ready(*seen),
            small_list(deeds(effects@)),
            j == 1 - place(seen.me),
            field@ == seen.game.seats@[j as int].battlefield@,
            other == field_of(field@),
            cards == state_of(seen.game).cards,
            holds == (|p: Permanent<nat>| hits(cards, deeds(effects@), p, touch)),
            marks@.len() <= field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(other[i]),
        decreases field@.len() - marks@.len(),
    {
        let i = marks.len();
        let p = field[i];
        assert(other[i as int] == permanent(p));
        assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[j as int].battlefield@[i as int]));
        assert(seen.game.seats@[j as int].battlefield@[i as int].damage <= MOST_DAMAGE);
        marks.push(hits_it(seen, effects, p, touch));
    }
    pick_keyed(seen, j, marks.as_slice(), By::Strength, Ghost(holds))
}

/// The strongest creature the card gets rid of, among those against which it
/// counts.
fn prey_of(held: Cost, seen: &Seen, c: usize) -> (found: Option<usize>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        c < seen.game.catalog.cards@.len(),
    ensures
        match found {
            Some(i) => prey(held@, seen.sight(), c as int) == Some(i as int) && i < theirs(
                seen.sight(),
            ).battlefield.len(),
            None => prey(held@, seen.sight(), c as int) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let ghost other = theirs(v).battlefield;
    let (_, j) = seen.seats();
    let field = seen.game.seats[j].battlefield.as_slice();
    let card = &seen.game.catalog.cards[c];
    assert(faces[c as int] == card@);
    assert(tame(faces));
    assert(small_list(faces[c as int].effects));
    let effects = card.effects.as_slice();
    let ghost holds = |p: Permanent<nat>| hits(faces, faces[c as int].effects, p, false)
        && counts(held@, v, cast_price(v.game, c as int, Some(Target::Creature(p.number))), None);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            held@.total() <= MOST_HELD,
            c < seen.game.catalog.cards@.len(),
            j == 1 - place(seen.me),
            field@ == seen.game.seats@[j as int].battlefield@,
            other == field_of(field@),
            faces == state_of(seen.game).cards,
            faces == v.game.cards,
            deeds(effects@) == faces[c as int].effects,
            small_list(deeds(effects@)),
            holds == (|p: Permanent<nat>| hits(faces, faces[c as int].effects, p, false)
                && counts(held@, v, cast_price(v.game, c as int, Some(Target::Creature(p.number))), None)),
            marks@.len() <= field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(other[i]),
        decreases field@.len() - marks@.len(),
    {
        let i = marks.len();
        let p = field[i];
        assert(other[i as int] == permanent(p));
        assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[j as int].battlefield@[i as int]));
        assert(seen.game.seats@[j as int].battlefield@[i as int].damage <= MOST_DAMAGE);
        let mark = hits_it(seen, effects, p, false)
            && counts_of(held, seen, price_of(seen, c, Some(Target::Creature(p.number))), None);
        marks.push(mark);
    }
    pick_keyed(seen, j, marks.as_slice(), By::Strength, Ghost(holds))
}

/// The target of the wish, on which the price may hang.
fn price_target_of(held: Cost, seen: &Seen, wish: Wish, c: usize) -> (target: Option<Target<usize>>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        c < seen.game.catalog.cards@.len(),
    ensures
        target_in(target) == price_target(held@, seen.sight(), wish, c as int),
{
    proof { lemma_mine(*seen); }
    let (mine, theirs) = seen.seats();
    let (seat, i) = match wish {
        Wish::Pumps => (mine, fighting_of(seen)?),
        Wish::Removes | Wish::Damages => (theirs, prey_of(held, seen, c)?),
        _ => return None,
    };
    Some(creature_in(seen, seat, i))
}

/// An instant held that serves the wish and can be paid: the first in card
/// order.
fn instant_of(
    held: Cost,
    seen: &Seen,
    wish: Wish,
) -> (found: Option<usize>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
    ensures
        match found {
            Some(c) => instant(held@, seen.sight(), wish) == Some(c as int) && c
                < seen.game.catalog.cards@.len(),
            None => instant(held@, seen.sight(), wish) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, j) = seen.seats();
    let cards = seen.game.catalog.cards.as_slice();
    let hand = seen.game.seats[k].hand.as_slice();
    let ghost good = |c: int| wanted_instant(held@, v, wish, c);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < cards.len()
        invariant
            ready(*seen),
            held@.total() <= MOST_HELD,
            v == seen.sight(),
            faces == faces_of(cards@),
            cards@ == seen.game.catalog.cards@,
            hand_of(hand@) == mine(v).hand,
            good == (|c: int| wanted_instant(held@, v, wish, c)),
            j < 2,
            seen.game.seats@[j as int].life == theirs(v).life,
            marks@.len() <= cards@.len(),
            forall|c: int| 0 <= c < marks@.len() ==> #[trigger] marks@[c] == good(c),
        decreases cards@.len() - marks@.len(),
    {
        let c = marks.len();
        let card = &cards[c];
        assert(faces[c as int] == card@);
        assert(tame(faces));
        assert(faces[c as int].cost.total() <= MOST_COST);
        let mark = if let (Kind::Instant, true) = (card.kind, copies_held(hand, c) > 0) {
            let effects = card.effects.as_slice();
            assert(small_list(faces[c as int].effects));
            let target = price_target_of(held, seen, wish, c);
            let suitable = match wish {
                Wish::Kills => {
                    let damage = damage_of(effects);
                    damage > 0 && damage >= seen.game.seats[j].life
                },
                Wish::Removes => target.is_some(),
                Wish::Prepare => boosting(effects),
                Wish::Pumps => boosting(effects) && target.is_some(),
                Wish::Damages => damage_of(effects) > 0,
            };
            suitable && counts_of(held, seen, price_of(seen, c, target), None)
        } else {
            false
        };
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

/// [`own_source`] as the code finds it.
fn own_source_of(held: Cost, cost: &[Item], i: usize) -> (source: Option<usize>)
    requires
        held@.total() <= MOST_HELD,
    ensures
        match source {
            Some(j) => j == i && own_source(held@, parts(cost@), i as int) == Some(i as int),
            None => own_source(held@, parts(cost@), i as int) is None,
        },
{
    let pips = held.pips;
    if held.generic + pips.w + pips.u + pips.b + pips.r + pips.g > 0 {
        return Some(i);
    }
    let ghost all = parts(cost@);
    let mut j = 0;
    while j < cost.len()
        invariant
            j <= cost@.len(),
            all == parts(cost@),
            forall|k: int| 0 <= k < j ==> #[trigger] all[k] != Part::Tap,
        decreases cost@.len() - j,
    {
        assert(all[j as int] == cost@[j as int]@);
        if matches!(cost[j], Item::Tap) {
            return Some(i);
        }
        j += 1;
    }
    None
}

/// The first ability of my permanent at `i` that serves the need and can be
/// used now.
fn usable_of(
    held: Cost,
    seen: &Seen,
    i: usize,
    need: Need,
    Ghost(suits): Ghost<spec_fn(int, Ability) -> bool>,
) -> (found: Option<usize>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        i < mine(seen.sight()).battlefield.len(),
        forall|n: int, a: Ability| #[trigger] suits(n, a) == needed_by(seen.sight(), need, n, a),
    ensures
        ({
            let card = mine(seen.sight()).battlefield[i as int].card as int;
            match found {
                Some(a) => usable(held@, seen.sight(), i as int, suits) == Some(a as int) && a
                    < state_of(seen.game).cards[card].abilities.len() && suits(
                    i as int, state_of(seen.game).cards[card].abilities[a as int],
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
        suits(i as int, abilities[a]) && gives(faces, field, i as int, abilities[a].cost) && counts(
            held@,
            v,
            mana_in(abilities[a].cost),
            own_source(held@, abilities[a].cost, i as int),
        );
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < card.abilities.len()
        invariant
            ready(*seen),
            held@.total() <= MOST_HELD,
            forall|n: int, a: Ability| #[trigger] suits(n, a) == needed_by(seen.sight(), need, n, a),
            v == seen.sight(),
            field == mine(v).battlefield,
            faces == state_of(seen.game).cards,
            i < field.len(),
            field[i as int] == permanent(p),
            p.card < faces.len(),
            faces[p.card as int] == card@,
            abilities == card@.abilities,
            good == (|a: int|
                suits(i as int, abilities[a]) && gives(faces, field, i as int, abilities[a].cost) && counts(
                    held@,
                    v,
                    mana_in(abilities[a].cost),
                    own_source(held@, abilities[a].cost, i as int),
                )),
            marks@.len() <= card.abilities@.len(),
            forall|a: int| 0 <= a < marks@.len() ==> #[trigger] marks@[a] == good(a),
        decreases card.abilities@.len() - marks@.len(),
    {
        let a = marks.len();
        let skill = &card.abilities[a];
        assert(abilities[a as int] == skill@);
        assert(tame(faces));
        assert(small_list(faces[p.card as int].abilities[a as int].effects));
        assert(mana_in(faces[p.card as int].abilities[a as int].cost).total() <= 1_000_000_000);
        let wanted = match need {
            Need::Kills(life) => {
                let damage = damage_of(skill.effects.as_slice());
                damage > 0 && damage >= life
            },
            Need::Throws => asks_sacrifice(skill.cost.as_slice()) && damage_of(skill.effects.as_slice()) > 0
                && victim_of(
                seen,
                skill.effects.as_slice(),
                card.keywords.deathtouch || p.granted.deathtouch,
            ).is_some(),
        };
        assert(wanted == suits(i as int, abilities[a as int]));
        let mark = wanted && gives_it(seen, skill.cost.as_slice(), i) && counts_of(
            held,
            seen,
            mana_in_of(skill.cost.as_slice()),
            own_source_of(held, skill.cost.as_slice(), i),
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
pub open spec fn source_keys(
    held: ManaCost,
    v: Sight,
    creatures: bool,
    suits: spec_fn(int, Ability) -> bool,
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
    Ghost(suits): Ghost<spec_fn(int, Ability) -> bool>,
) -> (found: Option<usize>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        forall|n: int, a: Ability| #[trigger] suits(n, a) == needed_by(seen.sight(), need, n, a),
    ensures
        ({
            let v = seen.sight();
            let keys = source_keys(held@, v, creatures, suits);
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
            forall|n: int, a: Ability| #[trigger] suits(n, a) == needed_by(seen.sight(), need, n, a),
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
    let empty: Vec<usize> = Vec::new();
    assert(cards_of(empty@) =~= Seq::empty());
    let source = own_source_of(held, card.abilities[ability].cost.as_slice(), i);
    toward_of(
        held,
        seen,
        cost,
        NOTHING,
        empty.as_slice(),
        source,
        Deal::Activate(p.number, ability, Some(target)),
    )
}

fn tapped_here(field: &[Permanent<usize>], number: usize) -> (yes: bool)
    ensures
        yes == tapped_on(field_of(field@), number as nat),
{
    let i = find_on(field, number);
    if i == field.len() {
        return false;
    }
    assert(field_of(field@)[i as int] == permanent(field@[i as int]));
    field[i].tapped
}

fn price_of(seen: &Seen, c: usize, target: Option<Target<usize>>) -> (price: Cost)
    requires
        ready(*seen),
        c < seen.game.catalog.cards@.len(),
    ensures
        price@ == cast_price(seen.sight().game, c as int, target_in(target)),
        price@.total() <= MOST_COST,
{
    let card = &seen.game.catalog.cards[c];
    let ghost faces = state_of(seen.game).cards;
    assert(faces[c as int] == card@);
    assert(tame(faces));
    assert(faces[c as int].cost.total() <= MOST_COST);
    let mut price = card.cost;
    if let Some(Target::Creature(number)) = target {
        let tapped = card.discount != 0 && (tapped_here(seen.game.seats[0].battlefield.as_slice(), number)
            || tapped_here(seen.game.seats[1].battlefield.as_slice(), number));
        if tapped {
            price.generic = price.generic.saturating_sub(card.discount);
        }
    }
    price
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
    let price = price_of(seen, c, target);
    let used = vec![c];
    assert(cards_of(used@) =~= seq![c as nat]);
    toward_of(held, seen, price, NOTHING, used.as_slice(), None, Deal::Cast(c, target))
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
    let ghost kills = |es: Seq<Effect>| damage_total(es) > 0 && damage_total(es) >= last;
    let face: Target<usize> = Target::Player(seen.me.other());
    match instant_of(held, seen, Wish::Kills) {
        Some(c) => Some(casting_of(held, seen, c, Some(face))),
        None => {
            let ghost suits = |_: int, a: Ability| kills(a.effects);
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
                ) =~= source_keys(held, v, false, suits));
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
    match instant_of(held, seen, Wish::Removes) {
        Some(c) => {
            proof {
                lemma_instant(held@, v, Wish::Removes);
            }
            let i = prey_of(held, seen, c).unwrap();
            Some(casting_of(held, seen, c, Some(creature_in(seen, j, i))))
        },
        None => {
            let ghost suits = throws(v);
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
                assert(ours =~= source_keys(held@, v, true, suits));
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
                    assert(small_list(faces[p.card as int].abilities[a as int].effects));
                    let effects = card.abilities[a].effects.as_slice();
                    let at = victim_of(seen, effects, card.keywords.deathtouch || p.granted.deathtouch).unwrap();
                    Some(using_of(held, seen, i, a, creature_in(seen, j, at)))
                },
                None => None,
            }
        },
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: the instant chosen is one the strategy wishes for.
pub proof fn lemma_instant(held: ManaCost, v: Sight, wish: Wish)
    ensures
        instant(held, v, wish) matches Some(c) ==> 0 <= c < v.game.cards.len()
            && wanted_instant(held, v, wish, c),
{
    lemma_first(v.game.cards.len(), |c: int| wanted_instant(held, v, wish, c));
}

// Spec: PLAY-1, only legal moves are made.
// Why: true positions all have the same key, so the earliest one wins.
pub proof fn lemma_first(n: nat, holds: spec_fn(int) -> bool)
    ensures
        first(n, holds) matches Some(i) ==> {
            &&& 0 <= i < n && holds(i)
            &&& forall|j: int| 0 <= j < i ==> !#[trigger] holds(j)
        },
    decreases n,
{
    if n > 0 {
        let prev = (n - 1) as nat;
        lemma_first(prev, holds);
        let keys = |i: int| if holds(i) { Some(Seq::<int>::empty()) } else { None };
        let all = Seq::new(n, keys);
        assert(all.drop_last() =~= Seq::new(prev, keys));
        if first(prev, holds) is None {
            assert forall|j: int| 0 <= j < prev implies !#[trigger] holds(j) by {
                if holds(j) {
                    lemma_first_some(prev, holds, j);
                }
            }
        } else {
            let i = first(prev, holds)->0;
            assert(all[i] == Some(Seq::<int>::empty()));
            assert(lex_le(Seq::<int>::empty(), Seq::<int>::empty()));
        }
    }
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

/// Mark attackers or opposing blockers. During attack preparation, also
/// retain tapped mana creatures while the pool holds mana.
fn ready_creatures(seen: &Seen, k: usize, to_attack: bool, preparing_attack: bool) -> (marks: Vec<bool>)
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
                    if preparing_attack {
                        preparing(cards, state_of(seen.game).player(seen.sight().me).pool, field[i])
                    } else {
                        may_attack(cards, field[i])
                    }
                } else {
                    is_creature(cards, field[i]) && !field[i].tapped
                }
        }),
{
    let ghost all = field_of(seen.game.seats@[k as int].battlefield@);
    let ghost faces = state_of(seen.game).cards;
    let field = seen.game.seats[k].battlefield.as_slice();
    let (me, _) = seen.seats();
    let pool = seen.game.seats[me].pool;
    proof {
        lemma_mine(*seen);
    }
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            ready(*seen),
            all == field_of(field@),
            widen(pool) == mine(seen.sight()).pool,
            faces == faces_of(seen.game.catalog.cards@),
            marks@.len() <= field@.len(),
            forall|i: int|
                0 <= i < marks@.len() ==> #[trigger] marks@[i] == if to_attack {
                    if preparing_attack {
                        preparing(faces, mine(seen.sight()).pool, all[i])
                    } else {
                        may_attack(faces, all[i])
                    }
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
        let eligible = creature && p.since_turn_began && !seen.game.catalog.cards[p.card].keywords.defender;
        let mark = !p.tapped && if to_attack { eligible && matches!(p.combat, Combat::Idle) } else { creature };
        let paying = to_attack && preparing_attack && eligible
            && (pool.w > 0 || pool.u > 0 || pool.b > 0 || pool.r > 0 || pool.g > 0)
            && !yields_of(&seen.game.catalog.cards[p.card]).is_empty();
        marks.push(mark || paying);
    }
    marks
}

/// Whether an attack is in prospect.
fn prepares_of(seen: &Seen, k: usize) -> (can: bool)
    requires
        ready(*seen),
        k == place(seen.me),
    ensures
        can == prepares(seen.sight()),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let ghost field = mine(v).battlefield;
    let marks = ready_creatures(seen, k, true, true);
    let now = seen.game.seats[k].battlefield.as_slice();
    let mut one = false;
    let mut i = 0;
    while i < marks.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            faces == v.game.cards,
            faces == faces_of(seen.game.catalog.cards@),
            field == mine(v).battlefield,
            field == field_of(now@),
            marks@.len() == field.len(),
            forall|x: int| 0 <= x < field.len() ==> #[trigger] marks@[x] == preparing(faces, mine(v).pool, field[x]),
            i <= marks@.len(),
            one == exists|x: int| 0 <= x < i && preparing(faces, mine(v).pool, #[trigger] field[x]),
            forall|x: int| 0 <= x < i && preparing(faces, mine(v).pool, #[trigger] field[x])
                ==> faces[field[x].card as int].keywords.needs_companion,
            forall|x: int, y: int| 0 <= x < i && 0 <= y < i && preparing(faces, mine(v).pool, #[trigger] field[x])
                && preparing(faces, mine(v).pool, #[trigger] field[y]) ==> x == y,
        decreases marks@.len() - i,
    {
        if marks[i] {
            let p = now[i];
            assert(field[i as int] == permanent(p));
            assert(preparing(faces, mine(v).pool, field[i as int]));
            assert(is_creature(faces, field[i as int]));
            assert(faces[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
            if !seen.game.catalog.cards[p.card].keywords.needs_companion {
                return true;
            }
            if one {
                proof {
                    let x = choose|x: int| 0 <= x < i && preparing(faces, mine(v).pool, #[trigger] field[x]);
                    assert(x != i);
                }
                return true;
            }
            one = true;
        }
        i += 1;
    }
    false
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
    let blockers = ready_creatures(seen, j, false, false);
    let some = prepares_of(seen, k) && any_marked(blockers.as_slice());
    proof {
        let other = theirs(v).battlefield;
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

/// Every spell held, each copy, in card order.
fn spells_of(cards: &[Card], hand: &[HandCard<usize>]) -> (queue: Vec<usize>)
    requires
        hand@.len() <= MOST_CARDS,
    ensures
        cards_of(queue@) == spells_held(faces_of(cards@), hand_of(hand@)),
        queue@.len() <= hand@.len(),
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < cards@.len(),
{
    let ghost faces = faces_of(cards@);
    let mut wanted: Vec<usize> = Vec::new();
    while wanted.len() < cards.len()
        invariant
            faces == faces_of(cards@),
            wanted@.len() <= cards@.len(),
            forall|c: int| 0 <= c < wanted@.len() ==> #[trigger] wanted@[c] ==
                if is_spell(faces[c]) { copies_in(hand_of(hand@), c as nat) } else { 0 },
        decreases cards@.len() - wanted@.len(),
    {
        let c = wanted.len();
        assert(faces[c as int] == cards@[c as int]@);
        wanted.push(if matches!(cards[c].kind, Kind::Land) { 0 } else { copies_held(hand, c) });
    }
    let queue = held_of(wanted.as_slice(), Ghost(hand_of(hand@)));
    assert(marked_copies(wanted@) =~= Seq::new(faces.len(), |c: int|
        (c as nat, if is_spell(faces[c]) { copies_in(hand_of(hand@), c as nat) } else { 0 })));
    queue
}

/// Some spell of my deck, or those held together, could not be paid for.
fn land_wanted_of(seen: &Seen, from: &[Vec<Five<usize>>]) -> (wanted: bool)
    requires
        ready(*seen),
        modest(from@),
        sourced(from@) == sources(seen.sight(), None),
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
    let spells = spells_of(cards, seen.game.seats[k].hand.as_slice());
    let together = combined(cards, spells.as_slice(), 0);
    assert(cards_of(spells@).skip(0) =~= cards_of(spells@));
    if !payable_of(from, together) {
        return true;
    }
    let mut c = 0;
    while c < cards.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            faces == v.game.cards,
            faces == faces_of(cards@),
            cards@ == seen.game.catalog.cards@,
            modest(from@),
            sourced(from@) == sources(v, None),
            mine_deck == mine(v).deck,
            mine_deck == cards_of(deck@),
            c <= cards@.len(),
            forall|d: int|
                0 <= d < c ==> !(is_spell(#[trigger] faces[d]) && d < mine_deck.len() && mine_deck[d]
                    > 0 && !payable(sources(v, None), faces[d].cost)),
        decreases cards@.len() - c,
    {
        assert(faces[c as int] == cards@[c as int]@);
        assert(tame(faces));
        assert(faces[c as int].cost.total() <= MOST_COST);
        if c < deck.len() && !matches!(cards[c].kind, Kind::Land) && deck[c] > 0 && !payable_of(from, cards[c].cost) {
            assert(is_spell(faces[c as int]) && mine_deck[c as int] > 0);
            return true;
        }
        c += 1;
    }
    false
}

/// How many of the sources can add the colour `k`.
fn supply_of(from: &[Vec<Five<usize>>], k: usize) -> (n: usize)
    requires
        k < 5,
    ensures
        n == supply(sourced(from@), k as int),
        n <= from@.len(),
{
    let ghost all = sourced(from@);
    let ghost keep = |source: Seq<Five<nat>>|
        exists|a: int| 0 <= a < source.len() && (#[trigger] source[a]).at(k as int) > 0;
    let mut n = 0;
    let mut i = 0;
    proof {
        reveal(Seq::filter);
        assert(all.take(0).filter(keep) =~= Seq::empty());
    }
    while i < from.len()
        invariant
            k < 5,
            i <= from@.len(),
            all == sourced(from@),
            keep == (|source: Seq<Five<nat>>|
                exists|a: int| 0 <= a < source.len() && (#[trigger] source[a]).at(k as int) > 0),
            n == all.take(i as int).filter(keep).len(),
            n <= i,
        decreases from@.len() - i,
    {
        let source = from[i].as_slice();
        let ghost here = all[i as int];
        assert(here == wides(source@));
        let mut a = 0;
        let mut adds = false;
        while a < source.len()
            invariant
                k < 5,
                a <= source@.len(),
                here == wides(source@),
                adds == exists|b: int| 0 <= b < a && (#[trigger] here[b]).at(k as int) > 0,
            decreases source@.len() - a,
        {
            assert(here[a as int] == widen(source@[a as int]));
            if count_in(source[a], k) > 0 {
                adds = true;
            }
            a += 1;
        }
        assert(adds == keep(here));
        proof {
            assert(all.take(i + 1) =~= all.take(i as int).push(here));
            lemma_filter_added(all.take(i as int), here, keep);
        }
        if adds {
            n += 1;
        }
        i += 1;
    }
    assert(all.take(i as int) =~= all);
    n
}

/// `a * (d + 1) + m`, with a land of card `land` counted as on the
/// battlefield.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
fn worth_of(seen: &Seen, land: usize) -> (worth: usize)
    requires
        ready(*seen),
        land < seen.game.catalog.cards@.len(),
    ensures
        worth == crate::strategy::worth(seen.sight(), land as nat),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, _) = seen.seats();
    let cards = seen.game.catalog.cards.as_slice();
    let hand = seen.game.seats[k].hand.as_slice();
    let mut from = sources_of(seen, None);
    let ghost before = from@;
    assert(faces[land as int] == cards@[land as int]@);
    let made = yields_of(&cards[land]);
    assert(tame(faces));
    assert forall|a: int| 0 <= a < made@.len() implies mana_total(widen(#[trigger] made@[a]))
        <= MOST_ADDED by {
        lemma_yields_small(faces, land as int, a);
        assert(wides(made@)[a] == widen(made@[a]));
    }
    from.push(made);
    assert(sourced(from@) =~= sources(v, None).push(yields(faces[land as int]))) by {
        assert(sourced(from@) =~= sourced(before).push(wides(made@)));
    }
    let spells = spells_of(cards, hand);
    let held = combined(cards, spells.as_slice(), 0);
    assert(cards_of(spells@).skip(0) =~= cards_of(spells@));
    // The spells held that could then be paid for, one card at a time.
    let ghost sources = sourced(from@);
    assert(held@ == together(faces, spells_held(faces, mine(v).hand)));
    let ghost good = |c: int| is_spell(faces[c]) && payable(sources, faces[c].cost);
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
        lemma_count_bound(each, mine(v).hand);
    }
    while c < cards.len()
        invariant
            ready(*seen),
            faces == faces_of(cards@),
            cards@ == seen.game.catalog.cards@,
            modest(from@),
            sources == sourced(from@),
            hand_of(hand@) == mine(v).hand,
            hand@.len() <= MOST_CARDS,
            good == (|c: int|
                is_spell(faces[c]) && payable(sources, faces[c].cost)),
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
            sources == crate::strategy::sources(v, None).push(yields(faces[land as int])),
            held@ == together(faces, spells_held(faces, mine(v).hand)),
            v == seen.sight(),
            faces == v.game.cards,
            land < faces.len(),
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
        if !matches!(cards[c].kind, Kind::Land) && payable_of(
            from.as_slice(),
            cards[c].cost,
        ) {
            a += copies_held(hand, c);
        }
        c += 1;
    }
    assert(each.take(c as int) =~= each);
    assert(sources == crate::strategy::sources(v, None).push(yields(faces[land as int])));
    let pips = held.pips;
    let d = pips.w + pips.u + pips.b + pips.r + pips.g;
    let m = least_number(supply_of(from.as_slice(), 0), pips.w) + least_number(
        supply_of(from.as_slice(), 1),
        pips.u,
    ) + least_number(supply_of(from.as_slice(), 2), pips.b) + least_number(
        supply_of(from.as_slice(), 3),
        pips.r,
    ) + least_number(supply_of(from.as_slice(), 4), pips.g);
    proof {
        assert(held@.total() <= MOST_COST * MOST_CARDS);
        assert(a * (d + 1) <= MOST_CARDS * (MOST_COST * MOST_CARDS + 1)) by (nonlinear_arith)
            requires
                a <= MOST_CARDS,
                d <= MOST_COST * MOST_CARDS,
        ;
    }
    assert(d == mana_total(held@.pips));
    assert(a == total(each));
    assert(m == smaller(supply(sources, 0), held@.pips.w)
        + smaller(supply(sources, 1), held@.pips.u)
        + smaller(supply(sources, 2), held@.pips.b)
        + smaller(supply(sources, 3), held@.pips.r)
        + smaller(supply(sources, 4), held@.pips.g));
    assert(each =~= Seq::new(faces.len(), |c: int|
        if is_spell(faces[c]) && payable(sources, faces[c].cost) {
            copies_in(mine(v).hand, c as nat)
        } else {
            0
        }));
    assert((a as nat) * (d as nat + 1) + m as nat == crate::strategy::worth(v, land as nat));
    a * (d + 1) + m
}

// Spec: SAFE-1, no number overflows.
// Why: the copies of the different cards are no more than the hand.
proof fn lemma_count_bound(counts: Seq<nat>, hand: Seq<HandCard<nat>>)
    requires
        forall|i: int| 0 <= i < counts.len() ==> #[trigger] counts[i] <= copies_in(hand, i as nat),
    ensures
        total(counts) <= hand.len(),
{
    let n = counts.len();
    let order = Seq::new(n, |c: int| c as nat);
    let blank = Face {
        discount: 0,
        artifact: false,
        supertypes: NO_SUPERTYPES,
        keywords: NO_KEYWORDS,
        name: Seq::empty(),
        kind: Kind::Creature,
        cost: ManaCost::zero(),
        colors: Five { w: false, u: false, b: false, r: false, g: false },
        power: 0,
        toughness: 0,
        abilities: Seq::empty(),
        effects: Seq::empty(),
    };
    let every = Seq::new(n, |c: int| blank);
    lemma_copies_bound(every, hand, order);
    lemma_total_le(
        counts,
        runs(every, hand, order).map_values(|run: (nat, nat)| run.1),
    );
}

/// Is an untapped copy of this legend controlled?
fn untapped_legend_of(seen: &Seen, c: usize) -> (untapped: bool)
    requires ready(*seen), c < seen.game.catalog.cards@.len(),
    ensures untapped == untapped_legend(seen.sight(), c as nat),
{
    proof { lemma_mine(*seen); }
    let (k, _) = seen.seats();
    if !seen.game.catalog.cards[c].supertypes.legendary {
        assert(seen.sight().game.cards[c as int] == seen.game.catalog.cards@[c as int]@);
        return false;
    }
    assert(seen.sight().game.cards[c as int] == seen.game.catalog.cards@[c as int]@);
    let field = &seen.game.seats[k].battlefield;
    let ghost ps = mine(seen.sight()).battlefield;
    let mut i = 0;
    while i < field.len()
        invariant
            i <= field@.len(),
            field@ == seen.game.seats@[k as int].battlefield@,
            ps == mine(seen.sight()).battlefield,
            ps == field_of(field@),
            seen.sight().game.cards[c as int].supertypes.legendary,
            forall|j: int| 0 <= j < i ==> (#[trigger] ps[j]).card != c || ps[j].tapped,
        decreases field@.len() - i,
    {
        assert(ps[i as int] == permanent(field@[i as int]));
        if field[i].card == c && !field[i].tapped {
            assert(exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).card == c && !ps[j].tapped);
            return true;
        }
        i += 1;
    }
    false
}

/// The best land step 9 may play; ties go to the earlier.
// Verus cannot follow a closure without its specification.
#[allow(clippy::manual_map)]
fn best_land_of(seen: &Seen) -> (best: Option<usize>)
    requires
        ready(*seen),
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
    let cards = seen.game.catalog.cards.as_slice();
    let mut best: Option<(usize, usize)> = None;
    let mut c = 0;
    while c < cards.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            faces == faces_of(cards@),
            faces == state_of(seen.game).cards,
            cards@ == seen.game.catalog.cards@,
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
        let made = yields_of(card);
        assert(wides(made@).len() == made@.len());
        let (k, _) = seen.seats();
        if matches!(card.kind, Kind::Land) && !made.is_empty() && copies_held(
            seen.game.seats[k].hand.as_slice(),
            c,
        ) > 0 && !untapped_legend_of(seen, c) {
            let w = worth_of(seen, c);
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

/// At the end of my turn, play a land if one is still wanted.
// Verus takes no constructor as a function.
#[allow(clippy::manual_map)]
fn land_of(seen: &Seen) -> (m: Option<Action>)
    requires
        ready(*seen),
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
    assert(v.game.stack.len() == seen.game.stack@.len());
    if !(matches!(seen.game.phase, Phase::SecondMain) && seat_index(seen.game.active) == k
        && seen.game.stack.is_empty() && seat.lands_played < seat.land_allowance) {
        return None;
    }
    let from = sources_of(seen, None);
    if !land_wanted_of(seen, from.as_slice()) {
        return None;
    }
    match best_land_of(seen) {
        Some(card) => Some(Action::PlayLand(card)),
        None => None,
    }
}

/// Before attacking, play the lands the first pump spell that counts needs.
fn ready_of(held: Cost, seen: &Seen) -> (m: Option<Action>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
    ensures
        match m {
            Some(m) => ready_pump(held@, seen.sight()) == Some(m@),
            None => ready_pump(held@, seen.sight()) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, _) = seen.seats();
    assert(v.game.stack.len() == seen.game.stack@.len());
    if !(matches!(seen.game.phase, Phase::FirstMain) && seat_index(seen.game.active) == k
        && seen.game.stack.is_empty()) {
        return None;
    }
    if !prepares_of(seen, k) {
        return None;
    }
    let c = instant_of(held, seen, Wish::Prepare)?;
    let card = &seen.game.catalog.cards[c];
    assert(faces[c as int] == card@);
    assert(tame(faces));
    assert(faces[c as int].cost.total() <= MOST_COST);
    let from = sources_of(seen, None);
    let used = vec![c];
    assert(cards_of(used@) =~= seq![c as nat]);
    land_first_of(held, seen, from.as_slice(), card.cost, used.as_slice())
}

/// What the mana leaves to pay of the first creature of `queue` that does not
/// count now but would after adding `mana` for `cost`.
fn unlocked_of(held: Cost, seen: &Seen, cost: Cost, mana: Five<usize>, queue: &[usize]) -> (left:
    Option<Cost>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        cost@.total() <= MOST_COST,
        mana_total(widen(mana)) <= MOST_ADDED,
        cards_of(queue@) == candidates(seen.sight()),
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
    ensures
        match left {
            Some(left) => {
                let v = seen.sight();
                &&& unlocked(held@, v, cost@, widen(mana)) matches Some(i) && left@ == rest(
                    v.game.cards[candidates(v)[i] as int].cost,
                    widen(mana),
                )
                &&& left@.total() <= MOST_COST
            },
            None => unlocked(held@, seen.sight(), cost@, widen(mana)) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let cards = seen.game.catalog.cards.as_slice();
    let ghost order = candidates(v);
    assert(order.len() == queue@.len());
    let ghost holds = |i: int| unlocks(held@, v, cost@, widen(mana), i);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < queue.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            held@.total() <= MOST_HELD,
            cost@.total() <= MOST_COST,
            mana_total(widen(mana)) <= MOST_ADDED,
            faces == faces_of(cards@),
            faces == state_of(seen.game).cards,
            cards@ == seen.game.catalog.cards@,
            order == cards_of(queue@),
            order.len() == queue@.len(),
            faces == v.game.cards,
            order == candidates(v),
            forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < cards@.len(),
            holds == (|i: int| unlocks(held@, v, cost@, widen(mana), i)),
            marks@.len() <= queue@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(i),
        decreases queue@.len() - marks@.len(),
    {
        let i = marks.len();
        let c = queue[i];
        assert(order[i as int] == c as nat);
        assert(faces[c as int] == cards@[c as int]@);
        assert(tame(faces));
        assert(faces[c as int].cost.total() <= MOST_COST);
        let mut mark = false;
        if !counts_of(held, seen, cards[c].cost, None) {
            let both = add_costs(cost, left_over_more(cards[c].cost, mana));
            mark = counts_of(held, seen, both, None);
        }
        marks.push(mark);
    }
    proof {
        lemma_marked(marks@, queue@.len(), holds);
    }
    let i = first_of(marks.as_slice())?;
    let c = queue[i];
    assert(order[i as int] == c as nat);
    assert(faces[c as int] == cards@[c as int]@);
    assert(tame(faces));
    assert(faces[c as int].cost.total() <= MOST_COST);
    Some(left_over_more(cards[c].cost, mana))
}

/// Whether casting the mana spell at the target brings a creature within reach.
fn works_of(held: Cost, seen: &Seen, c: usize, target: Option<Target<usize>>, queue: &[usize]) -> (does: bool)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        c < seen.game.catalog.cards@.len(),
        cards_of(queue@) == candidates(seen.sight()),
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
    ensures
        does == works(held@, seen.sight(), c as int, target_in(target)),
{
    proof {
        lemma_mine(*seen);
    }
    let card = &seen.game.catalog.cards[c];
    let ghost faces = seen.sight().game.cards;
    assert(faces[c as int] == card@);
    assert(tame(faces));
    assert(small_list(faces[c as int].effects));
    let mana = added_of(card.effects.as_slice());
    let price = price_of(seen, c, target);
    unlocked_of(held, seen, price, mana, queue).is_some() && counts_of(held, seen, price, None)
}

/// The strongest creature of the opponent the mana spell serves at, whether or
/// not it gets rid of it: `None` when there is none.
#[verifier::loop_isolation(false)]
fn surviving_target_of(held: Cost, seen: &Seen, c: usize, queue: &[usize]) -> (found: Option<Option<Target<usize>>>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        c < seen.game.catalog.cards@.len(),
        cards_of(queue@) == candidates(seen.sight()),
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
    ensures
        ({
            let v = seen.sight();
            let cards = v.game.cards;
            let effects = cards[c as int].effects;
            let holds = |p: Permanent<nat>| exposed(cards, effects, p)
                && works(held@, v, c as int, Some(Target::Creature(p.number)));
            match found {
                Some(target) => pick(theirs(v).battlefield, holds, strongest_first(cards)) matches Some(i)
                    && target_in(target) == Some(creature_at(theirs(v).battlefield, i))
                    && works(held@, v, c as int, target_in(target)),
                None => pick(theirs(v).battlefield, holds, strongest_first(cards)) is None,
            }
        }),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (_, j) = seen.seats();
    let card = &seen.game.catalog.cards[c];
    assert(faces[c as int] == card@);
    assert(tame(faces));
    assert(small_list(faces[c as int].effects));
    let effects = card.effects.as_slice();
    let field = seen.game.seats[j].battlefield.as_slice();
    let ghost all = field_of(field@);
    let ghost holds = |p: Permanent<nat>| exposed(faces, faces[c as int].effects, p)
        && works(held@, v, c as int, Some(Target::Creature(p.number)));
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            marks@.len() <= field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(all[i]),
        decreases field@.len() - marks@.len(),
    {
        let i = marks.len();
        let p = field[i];
        assert(all[i as int] == permanent(p));
        assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[j as int].battlefield@[i as int]));
        marks.push(
            p.card < seen.game.catalog.cards.len() && exposes_it(seen, effects, p)
                && works_of(held, seen, c, Some(Target::Creature(p.number)), queue),
        );
    }
    let i = pick_keyed(seen, j, marks.as_slice(), By::Strength, Ghost(holds))?;
    Some(Some(creature_in(seen, j, i)))
}

/// What the mana spell is cast at, if it serves.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
fn ritual_target_of(held: Cost, seen: &Seen, c: usize, queue: &[usize]) -> (found: Option<Option<Target<usize>>>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        c < seen.game.catalog.cards@.len(),
        cards_of(queue@) == candidates(seen.sight()),
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
    ensures
        match found {
            Some(target) => ritual_target(held@, seen.sight(), c as int) == Some(target_in(target))
                && works(held@, seen.sight(), c as int, target_in(target)),
            None => ritual_target(held@, seen.sight(), c as int) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let (k, j) = seen.seats();
    let card = &seen.game.catalog.cards[c];
    assert(faces[c as int] == card@);
    assert(tame(faces));
    assert(small_list(faces[c as int].effects));
    let effects = card.effects.as_slice();
    if adds_only(effects) {
        return if works_of(held, seen, c, None, queue) { Some(None) } else { None };
    }
    let removes = destroying(effects);
    let aimed = removes || damage_of(effects) > 0;
    let seat = if aimed { j } else { k };
    let field = seen.game.seats[seat].battlefield.as_slice();
    let ghost all = field_of(field@);
    let ghost holds = if aimed {
        |p: Permanent<nat>| hits(faces, faces[c as int].effects, p, false)
            && works(held@, v, c as int, Some(Target::Creature(p.number)))
    } else {
        |p: Permanent<nat>| is_creature(faces, p)
    };
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            held@.total() <= MOST_HELD,
            c < seen.game.catalog.cards@.len(),
            cards_of(queue@) == candidates(v),
            forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < seen.game.catalog.cards@.len(),
            seat < 2,
            field@ == seen.game.seats@[seat as int].battlefield@,
            all == field_of(field@),
            faces == state_of(seen.game).cards,
            faces == v.game.cards,
            deeds(effects@) == faces[c as int].effects,
            small_list(deeds(effects@)),
            holds == (if aimed {
                |p: Permanent<nat>| hits(faces, faces[c as int].effects, p, false)
                    && works(held@, v, c as int, Some(Target::Creature(p.number)))
            } else {
                |p: Permanent<nat>| is_creature(faces, p)
            }),
            marks@.len() <= field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(all[i]),
        decreases field@.len() - marks@.len(),
    {
        let i = marks.len();
        let p = field[i];
        assert(all[i as int] == permanent(p));
        assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[seat as int].battlefield@[i as int]));
        assert(seen.game.seats@[seat as int].battlefield@[i as int].damage <= MOST_DAMAGE);
        let mark = if aimed {
            hits_it(seen, effects, p, false)
                && works_of(held, seen, c, Some(Target::Creature(p.number)), queue)
        } else {
            assert(p.card < faces.len() ==> faces[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
            p.card < seen.game.catalog.cards.len() && matches!(seen.game.catalog.cards[p.card].kind, Kind::Creature)
        };
        marks.push(mark);
    }
    if aimed {
        match pick_keyed(seen, seat, marks.as_slice(), By::Strength, Ghost(holds)) {
            Some(i) => Some(Some(creature_in(seen, seat, i))),
            None => {
                let face = Some(Target::Player(seen.me.other()));
                if !removes && works_of(held, seen, c, face, queue) {
                    Some(face)
                } else if !boosting(effects) {
                    surviving_target_of(held, seen, c, queue)
                } else {
                    None
                }
            },
        }
    } else {
        let i = pick_keyed(seen, seat, marks.as_slice(), By::Card, Ghost(holds))?;
        let target = Some(creature_in(seen, seat, i));
        if works_of(held, seen, c, target, queue) { Some(target) } else { None }
    }
}

/// Whether the list has an effect that adds mana.
fn adding(effects: &[Deed]) -> (does: bool)
    ensures
        does == adds_mana(deeds(effects@)),
{
    let ghost all = deeds(effects@);
    let mut j = 0;
    while j < effects.len()
        invariant
            j <= effects@.len(),
            all == deeds(effects@),
            forall|i: int| 0 <= i < j ==> !(#[trigger] all[i] is AddMana),
        decreases effects@.len() - j,
    {
        assert(all[j as int] == effects@[j as int]@);
        if matches!(effects[j], Deed::AddMana(_)) {
            assert(all[j as int] is AddMana);
            return true;
        }
        j += 1;
    }
    false
}

/// In a second main, cast a mana spell that brings a creature within reach.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
fn ritual_of(held: Cost, seen: &Seen) -> (m: Option<Action>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
    ensures
        match m {
            Some(m) => ritual(held@, seen.sight()) == Some(m@),
            None => ritual(held@, seen.sight()) is None,
        },
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    assert(v.game.stack.len() == seen.game.stack@.len());
    let (k, _) = seen.seats();
    if !(matches!(seen.game.phase, Phase::SecondMain) && seat_index(seen.game.active) == k
        && seen.game.stack.is_empty()) {
        return None;
    }
    let cards = seen.game.catalog.cards.as_slice();
    let hand = seen.game.seats[k].hand.as_slice();
    let queue = creatures_held(seen);
    let ghost holds = |c: int| brings(held@, v, c);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < cards.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            held@.total() <= MOST_HELD,
            faces == faces_of(cards@),
            faces == state_of(seen.game).cards,
            cards@ == seen.game.catalog.cards@,
            hand_of(hand@) == mine(v).hand,
            holds == (|c: int| brings(held@, v, c)),
            cards_of(queue@) == candidates(v),
            forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < cards@.len(),
            marks@.len() <= cards@.len(),
            forall|c: int| 0 <= c < marks@.len() ==> #[trigger] marks@[c] == holds(c),
        decreases cards@.len() - marks@.len(),
    {
        let c = marks.len();
        assert(faces[c as int] == cards@[c as int]@);
        let mark = matches!(cards[c].kind, Kind::Instant) && copies_held(hand, c) > 0
            && adding(cards[c].effects.as_slice())
            && ritual_target_of(held, seen, c, queue.as_slice()).is_some();
        marks.push(mark);
    }
    proof {
        lemma_marked(marks@, faces.len(), holds);
    }
    let c = first_of(marks.as_slice())?;
    assert(holds(c as int));
    assert(faces[c as int] == cards@[c as int]@);
    assert(tame(faces));
    assert(small_list(faces[c as int].effects));
    let mana = added_of(cards[c].effects.as_slice());
    let target = ritual_target_of(held, seen, c, queue.as_slice())?;
    let price = price_of(seen, c, target);
    let later = unlocked_of(held, seen, price, mana, queue.as_slice())?;
    let used = vec![c];
    assert(cards_of(used@) =~= seq![c as nat]);
    Some(toward_of(held, seen, price, later, used.as_slice(), None, Deal::Cast(c, target)))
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
    pick_keyed(seen, k, marks.as_slice(), By::Card, Ghost(holds))
}

/// The orders permanents are taken in.
#[derive(Clone, Copy)]
enum By {
    Card,
    Strength,
    Hurt,
    Reach,
}

spec fn key_of(by: By, cards: Seq<Face>) -> spec_fn(Permanent<nat>) -> Seq<int> {
    match by {
        By::Card => by_card(),
        By::Strength => strongest_first(cards),
        By::Hurt => by_hurt(cards),
        By::Reach => by_reach(cards),
    }
}

/// The first, in the order, of the permanents of seat `k` that are marked.
fn pick_keyed(
    seen: &Seen,
    k: usize,
    marks: &[bool],
    by: By,
    Ghost(holds): Ghost<spec_fn(Permanent<nat>) -> bool>,
) -> (found: Option<usize>)
    requires
        ready(*seen),
        k < 2,
        marks@.len() == seen.game.seats@[k as int].battlefield@.len(),
        forall|i: int|
            0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(
                field_of(seen.game.seats@[k as int].battlefield@)[i],
            ),
    ensures
        ({
            let field = field_of(seen.game.seats@[k as int].battlefield@);
            let key = key_of(by, state_of(seen.game).cards);
            match found {
                Some(i) => pick(field, holds, key) == Some(i as int) && i < field.len() && holds(
                    field[i as int],
                ),
                None => pick(field, holds, key) is None,
            }
        }),
{
    proof {
        lemma_mine(*seen);
    }
    let field = seen.game.seats[k].battlefield.as_slice();
    let ghost all = field_of(field@);
    let ghost cards = state_of(seen.game).cards;
    let ghost order = key_of(by, cards);
    let ghost wanted = Seq::new(
        all.len(),
        |i: int|
            if holds(all[i]) {
                Some(order(all[i]))
            } else {
                None
            },
    );
    let mut keys: Vec<Option<Vec<i128>>> = Vec::new();
    while keys.len() < field.len()
        invariant
            ready(*seen),
            k < 2,
            field@ == seen.game.seats@[k as int].battlefield@,
            all == field_of(field@),
            cards == state_of(seen.game).cards,
            cards == faces_of(seen.game.catalog.cards@),
            order == key_of(by, cards),
            marks@.len() == field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(all[i]),
            wanted == Seq::new(
                all.len(),
                |i: int|
                    if holds(all[i]) {
                        Some(order(all[i]))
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
        assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[k as int].battlefield@[i as int]));
        let key = if marks[i] {
            let card = &seen.game.catalog.cards[p.card];
            assert(cards[p.card as int] == card@);
            let key = match by {
                By::Card => vec![p.card as i128, p.number as i128],
                By::Strength => vec![-((card.power + p.bonus_power) as i128), p.card as i128, p.number as i128],
                By::Hurt => {
                    let strikes: i128 = if card.keywords.double_strike { 2 } else { 1 };
                    let power = (card.power + p.bonus_power) as i128;
                    vec![-(strikes * power), p.card as i128, p.number as i128]
                },
                By::Reach => {
                    let reaches: i128 = if card.keywords.flying || card.keywords.reach { 1 } else { 0 };
                    vec![reaches, p.card as i128, p.number as i128]
                },
            };
            assert(ints(key@) =~= order(all[i as int]));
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
        lemma_pick(all, holds, order, wanted);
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
    match instant_of(held, seen, Wish::Pumps) {
        Some(c) => {
            proof {
                lemma_instant(held@, v, Wish::Pumps);
            }
            let target = price_target_of(held, seen, Wish::Pumps, c);
            Some(casting_of(held, seen, c, target))
        },
        None => None,
    }
}

fn creatures_of(held: Cost, seen: &Seen, queue: &[usize]) -> (m: Option<Action>)
    requires
        ready(*seen),
        held@.total() <= MOST_HELD,
        cards_of(queue@) == candidates(seen.sight()),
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
    let chosen = plan_of(held, seen, queue);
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
            chosen.as_slice(),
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
    match instant_of(held, seen, Wish::Damages) {
        Some(c) => {
            proof {
                lemma_instant(held@, v, Wish::Damages);
            }
            let target = match price_target_of(held, seen, Wish::Damages, c) {
                Some(target) => target,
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
    hide(ready_pump);
    hide(ritual);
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
    if let Some(m) = ready_of(held, seen) {
        return m;
    }
    if let Some(m) = pump_of(held, seen) {
        return m;
    }
    if let Some(m) = ritual_of(held, seen) {
        return m;
    }
    let queue = creatures_held(seen);
    if let Some(m) = creatures_of(held, seen, queue.as_slice()) {
        return m;
    }
    if let Some(m) = burn_of(held, seen) {
        return m;
    }
    if let Some(m) = land_of(seen) {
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
    let marks = ready_creatures(seen, k, true, false);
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

/// The blocks planned, as places on the defending and the attacking field.
spec fn blocks_at(
    field: Seq<Permanent<nat>>,
    attackers: Seq<Permanent<nat>>,
    plan: Seq<(usize, usize)>,
) -> Seq<(Permanent<nat>, Permanent<nat>)> {
    Seq::new(plan.len(), |x: int| (field[plan[x].0 as int], attackers[plan[x].1 as int]))
}

spec fn placed(plan: Seq<(usize, usize)>, blockers: nat, attackers: nat) -> bool {
    forall|x: int| 0 <= x < plan.len() ==> (#[trigger] plan[x]).0 < blockers && plan[x].1 < attackers
}

/// The first open blocker of the attacker in place `a`.
fn spare_of(seen: &Seen, a: usize, plan: &[(usize, usize)], alone_ok: bool) -> (found: Option<usize>)
    requires
        ready(*seen),
        a < seen.game.seats@[1 - place(seen.me)].battlefield@.len(),
        placed(
            plan@,
            seen.game.seats@[place(seen.me) as int].battlefield@.len(),
            seen.game.seats@[1 - place(seen.me)].battlefield@.len(),
        ),
    ensures
        ({
            let v = seen.sight();
            let cards = v.game.cards;
            let field = mine(v).battlefield;
            let attackers = theirs(v).battlefield;
            let holds = open_blocker(cards, attackers[a as int], blocks_at(field, attackers, plan@), alone_ok);
            match found {
                Some(b) => pick(field, holds, by_reach(cards)) == Some(b as int) && b < field.len(),
                None => pick(field, holds, by_reach(cards)) is None,
            }
        }),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let ghost ours = mine(v).battlefield;
    let ghost others = theirs(v).battlefield;
    let ghost taken = blocks_at(ours, others, plan@);
    let (k, j) = seen.seats();
    let field = seen.game.seats[k].battlefield.as_slice();
    let p = seen.game.seats[j].battlefield[a];
    assert(others[a as int] == permanent(p));
    assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[j as int].battlefield@[a as int]));
    assert(faces[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
    let flying = seen.game.catalog.cards[p.card].keywords.flying;
    let ghost holds = open_blocker(faces, others[a as int], taken, alone_ok);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            ready(*seen),
            k == place(seen.me),
            field@ == seen.game.seats@[k as int].battlefield@,
            ours == field_of(field@),
            faces == faces_of(seen.game.catalog.cards@),
            flying == faces[others[a as int].card as int].keywords.flying,
            taken == blocks_at(ours, others, plan@),
            placed(plan@, field@.len(), others.len()),
            holds == open_blocker(faces, others[a as int], taken, alone_ok),
            marks@.len() <= field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(ours[i]),
        decreases field@.len() - marks@.len(),
    {
        let q = field[marks.len()];
        assert(ours[marks@.len() as int] == permanent(q));
        assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[k as int].battlefield@[marks@.len() as int]));
        let card = &seen.game.catalog.cards[q.card];
        assert(faces[q.card as int] == card@);
        let mut used = false;
        let mut x = 0;
        while x < plan.len()
            invariant
                x <= plan@.len(),
                field@.len() == ours.len(),
                ours == field_of(field@),
                taken == blocks_at(ours, others, plan@),
                placed(plan@, field@.len(), others.len()),
                used == exists|y: int| 0 <= y < x && (#[trigger] taken[y]).0.number == q.number as nat,
            decreases plan@.len() - x,
        {
            let at = plan[x].0;
            assert(ours[at as int] == permanent(field@[at as int]));
            assert(taken[x as int].0 == ours[at as int]);
            if field[at].number == q.number {
                used = true;
            }
            x += 1;
        }
        let free = matches!(card.kind, Kind::Creature) && !q.tapped
            && (alone_ok || !card.keywords.needs_companion)
            && (!flying || card.keywords.flying || card.keywords.reach) && !used;
        marks.push(free);
    }
    pick_keyed(seen, k, marks.as_slice(), By::Reach, Ghost(holds))
}

/// One blocker for each attacker in turn, the most hurtful first.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn pairing_of(seen: &Seen, alone_ok: bool) -> (plan: Vec<(usize, usize)>)
    requires
        ready(*seen),
    ensures
        ({
            let v = seen.sight();
            let field = mine(v).battlefield;
            let attackers = theirs(v).battlefield;
            &&& placed(plan@, field.len(), attackers.len())
            &&& blocks_at(field, attackers, plan@)
                == pairing(v.game.cards, attackers, field, alone_ok, attackers.len()).1
        }),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let ghost ours = mine(v).battlefield;
    let ghost others = theirs(v).battlefield;
    let (_, j) = seen.seats();
    let attackers = seen.game.seats[j].battlefield.as_slice();
    let mut plan: Vec<(usize, usize)> = Vec::new();
    let mut gone: Vec<usize> = Vec::new();
    let mut n = 0;
    assert(blocks_at(ours, others, plan@) =~= Seq::empty());
    assert(numbers(gone@) =~= Seq::empty());
    while n < attackers.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            faces == v.game.cards,
            faces == faces_of(seen.game.catalog.cards@),
            ours == mine(v).battlefield,
            others == theirs(v).battlefield,
            j == 1 - place(seen.me),
            attackers@ == seen.game.seats@[j as int].battlefield@,
            others == field_of(attackers@),
            n <= attackers@.len(),
            placed(plan@, ours.len(), others.len()),
            (numbers(gone@), blocks_at(ours, others, plan@))
                == pairing(faces, others, ours, alone_ok, n as nat),
        decreases attackers@.len() - n,
    {
        let ghost holds = awaiting(faces, numbers(gone@));
        let mut marks: Vec<bool> = Vec::new();
        while marks.len() < attackers.len()
            invariant
                ready(*seen),
                faces == faces_of(seen.game.catalog.cards@),
                j < 2,
                attackers@ == seen.game.seats@[j as int].battlefield@,
                others == field_of(attackers@),
                holds == awaiting(faces, numbers(gone@)),
                marks@.len() <= attackers@.len(),
                forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(others[i]),
            decreases attackers@.len() - marks@.len(),
        {
            let p = attackers[marks.len()];
            assert(others[marks@.len() as int] == permanent(p));
            assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[j as int].battlefield@[marks@.len() as int]));
            assert(faces[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
            let mut done = false;
            let mut x = 0;
            while x < gone.len()
                invariant
                    x <= gone@.len(),
                    done == exists|y: int| 0 <= y < x && #[trigger] gone@[y] == p.number,
                decreases gone@.len() - x,
            {
                if gone[x] == p.number {
                    done = true;
                }
                x += 1;
            }
            assert(done == numbers(gone@).contains(p.number as nat)) by {
                if done {
                    let y = choose|y: int| 0 <= y < gone@.len() && #[trigger] gone@[y] == p.number;
                    assert(numbers(gone@)[y] == p.number as nat);
                }
                if numbers(gone@).contains(p.number as nat) {
                    let y = choose|y: int|
                        0 <= y < numbers(gone@).len() && #[trigger] numbers(gone@)[y] == p.number as nat;
                    assert(gone@[y] == p.number);
                }
            }
            marks.push(matches!(seen.game.catalog.cards[p.card].kind, Kind::Creature)
                && matches!(p.combat, Combat::Attacking { .. }) && !done);
        }
        if let Some(a) = pick_keyed(seen, j, marks.as_slice(), By::Hurt, Ghost(holds)) {
            let p = attackers[a];
            assert(others[a as int] == permanent(p));
            let found = spare_of(seen, a, plan.as_slice(), alone_ok);
            let ghost had = plan@;
            let ghost went = gone@;
            gone.push(p.number);
            assert(numbers(gone@) =~= numbers(went).push(p.number as nat));
            if let Some(b) = found {
                plan.push((b, a));
                assert(blocks_at(ours, others, plan@)
                    =~= blocks_at(ours, others, had).push((ours[b as int], others[a as int])));
            }
        }
        n += 1;
    }
    plan
}

spec fn numbers(list: Seq<usize>) -> Seq<nat> {
    list.map_values(|n: usize| n as nat)
}

/// The most hurtful attacker that two creatures can block, with those two.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn doubled_of(seen: &Seen) -> (plan: Vec<(usize, usize)>)
    requires
        ready(*seen),
    ensures
        ({
            let v = seen.sight();
            let field = mine(v).battlefield;
            let attackers = theirs(v).battlefield;
            &&& placed(plan@, field.len(), attackers.len())
            &&& blocks_at(field, attackers, plan@) == doubled(v.game.cards, attackers, field)
        }),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let ghost faces = v.game.cards;
    let ghost ours = mine(v).battlefield;
    let ghost others = theirs(v).battlefield;
    let (_, j) = seen.seats();
    let attackers = seen.game.seats[j].battlefield.as_slice();
    let ghost holds = |p: Permanent<nat>| is_creature(faces, p) && p.combat is Attacking
        && two_on(faces, p, ours).len() > 0;
    let mut marks: Vec<bool> = Vec::new();
    let mut pairs: Vec<Vec<(usize, usize)>> = Vec::new();
    while marks.len() < attackers.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            faces == v.game.cards,
            faces == faces_of(seen.game.catalog.cards@),
            ours == mine(v).battlefield,
            others == theirs(v).battlefield,
            j == 1 - place(seen.me),
            attackers@ == seen.game.seats@[j as int].battlefield@,
            others == field_of(attackers@),
            holds == (|p: Permanent<nat>| is_creature(faces, p) && p.combat is Attacking
                && two_on(faces, p, ours).len() > 0),
            marks@.len() <= attackers@.len(),
            pairs@.len() == marks@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(others[i]),
            forall|i: int| 0 <= i < pairs@.len() ==> {
                &&& placed((#[trigger] pairs@[i])@, ours.len(), others.len())
                &&& blocks_at(ours, others, pairs@[i]@) == two_on(faces, others[i], ours)
            },
        decreases attackers@.len() - marks@.len(),
    {
        let a = marks.len();
        let p = attackers[a];
        assert(others[a as int] == permanent(p));
        assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[j as int].battlefield@[a as int]));
        assert(faces[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
        let mut two: Vec<(usize, usize)> = Vec::new();
        let none: Vec<(usize, usize)> = Vec::new();
        assert(blocks_at(ours, others, none@) =~= Seq::empty());
        if let Some(b) = spare_of(seen, a, none.as_slice(), true) {
            let one = vec![(b, a)];
            assert(blocks_at(ours, others, one@) =~= seq![(ours[b as int], others[a as int])]);
            if let Some(c) = spare_of(seen, a, one.as_slice(), true) {
                two.push((b, a));
                two.push((c, a));
                assert(blocks_at(ours, others, two@)
                    =~= seq![(ours[b as int], others[a as int])].push((ours[c as int], others[a as int])));
            }
        }
        assert(blocks_at(ours, others, two@) =~= two_on(faces, others[a as int], ours));
        marks.push(matches!(seen.game.catalog.cards[p.card].kind, Kind::Creature)
            && matches!(p.combat, Combat::Attacking { .. }) && !two.is_empty());
        pairs.push(two);
    }
    match pick_keyed(seen, j, marks.as_slice(), By::Hurt, Ghost(holds)) {
        Some(a) => {
            pairs.swap_remove(a)
        },
        None => {
            let none: Vec<(usize, usize)> = Vec::new();
            assert(blocks_at(ours, others, none@) =~= Seq::empty());
            none
        },
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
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
    let ghost ours = mine(v).battlefield;
    let (k, j) = seen.seats();
    let attackers = seen.game.seats[j].battlefield.as_slice();
    let field = seen.game.seats[k].battlefield.as_slice();
    let ghost theirs_now = theirs(v).battlefield;
    let mut plan = pairing_of(seen, true);
    let ghost all = blocks_at(ours, theirs_now, plan@);
    if plan.len() == 1 {
        let b = plan[0].0;
        assert(all[0].0 == ours[b as int]);
        assert(ours[b as int] == permanent(field@[b as int]));
        assert(fine(faces_of(seen.game.catalog.cards@), seen.game.seats@[k as int].battlefield@[b as int]));
        let p = field[b];
        assert(faces[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
        if seen.game.catalog.cards[p.card].keywords.needs_companion {
            let without = pairing_of(seen, false);
            plan = if without.is_empty() { doubled_of(seen) } else { without };
        }
    }
    let ghost chosen = blocks_at(ours, theirs_now, plan@);
    assert(chosen == block_plan(v));
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < plan.len()
        invariant
            ours == field_of(field@),
            chosen == blocks_at(ours, theirs_now, plan@),
            placed(plan@, ours.len(), theirs_now.len()),
            marks@.len() <= plan@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == (chosen[i].0.combat is Idle),
        decreases plan@.len() - marks@.len(),
    {
        let b = plan[marks.len()].0;
        assert(chosen[marks@.len() as int].0 == ours[b as int]);
        assert(ours[b as int] == permanent(field@[b as int]));
        marks.push(matches!(field[b].combat, Combat::Idle));
    }
    proof {
        lemma_marked(marks@, chosen.len(), |i: int| chosen[i].0.combat is Idle);
    }
    match first_of(marks.as_slice()) {
        Some(x) => {
            let (b, t) = plan[x];
            assert(chosen[x as int] == (ours[b as int], theirs_now[t as int]));
            assert(ours[b as int] == permanent(field@[b as int]));
            assert(theirs_now[t as int] == permanent(attackers@[t as int]));
            Action::Block(field[b].number, attackers[t].number)
        },
        None => Action::Done,
    }
}

/// Find a legal target even if the only attacker is already blocked.
fn partner_target(seen: &Seen, p: Permanent<usize>) -> (target: Option<usize>)
    requires
        ready(*seen),
        p.card < seen.game.catalog.cards@.len(),
    ensures ({
        let s = state_of(seen.game);
        let field = s.player(s.active).battlefield;
        let holds = |i: int| can_intercept(s.cards, permanent(p), field[i]);
        match target {
            Some(i) => first(field.len(), holds) == Some(i as int) && i < field.len() && holds(i as int),
            None => first(field.len(), holds) is None && !(exists|i: int| 0 <= i < field.len() &&
                can_intercept(s.cards, permanent(p), #[trigger] field[i])),
        }
    }),
{
    let k = seat_index(seen.game.active);
    let field = seen.game.seats[k].battlefield.as_slice();
    let ghost s = state_of(seen.game);
    let ghost all = s.player(s.active).battlefield;
    let ghost holds = |i: int| can_intercept(s.cards, permanent(p), all[i]);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            ready(*seen),
            k < 2,
            field@ == seen.game.seats@[k as int].battlefield@,
            p.card < seen.game.catalog.cards@.len(),
            s == state_of(seen.game),
            all == field_of(field@),
            holds == (|i: int| can_intercept(s.cards, permanent(p), all[i])),
            marks@.len() <= field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(i),
        decreases field@.len() - marks@.len(),
    {
        let q = field[marks.len()];
        assert(all[marks@.len() as int] == permanent(q));
        assert(fine(s.cards, q));
        assert(s.cards[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
        assert(s.cards[q.card as int] == seen.game.catalog.cards@[q.card as int]@);
        let kw = seen.game.catalog.cards[p.card].keywords;
        marks.push(matches!(q.combat, Combat::Attacking { .. }) &&
            (!seen.game.catalog.cards[q.card].keywords.flying || kw.reach || kw.flying));
    }
    proof { lemma_marked(marks@, all.len(), holds); }
    let result = first_of(marks.as_slice());
    proof {
        if let Some(i) = result {
            assert(marks@[i as int]);
            assert(holds(i as int));
        } else {
            assert forall|i: int| 0 <= i < all.len() implies
                !can_intercept(s.cards, permanent(p), #[trigger] all[i]) by {
                assert(!marks@[i]);
            }
        }
    }
    result
}

/// Look for another eligible creature only when a declaration needs a partner.
fn partner_of(seen: &Seen, except: usize) -> (other: Option<usize>)
    requires ready(*seen),
    ensures ({
        let v = seen.sight();
        let field = mine(v).battlefield;
        let holds = |j: int| j != except && can_join(v.game, field[j]);
        &&& (other is Some) == partner_available(v.game, field, except as int)
        &&& match other {
            Some(i) => first(field.len(), holds) == Some(i as int) && i < field.len() && holds(i as int),
            None => first(field.len(), holds) is None,
        }
    }),
{
    proof { lemma_mine(*seen); }
    let (k, _) = seen.seats();
    let field = seen.game.seats[k].battlefield.as_slice();
    let ghost v = seen.sight();
    let ghost all = mine(v).battlefield;
    let ghost holds = |i: int| i != except && can_join(v.game, all[i]);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            ready(*seen),
            k < 2,
            field@ == seen.game.seats@[k as int].battlefield@,
            v == seen.sight(),
            all == field_of(field@),
            holds == (|i: int| i != except && can_join(v.game, all[i])),
            marks@.len() <= field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(i),
        decreases field@.len() - marks@.len(),
    {
        let i = marks.len();
        let p = field[i];
        assert(all[i as int] == permanent(p));
        assert(fine(v.game.cards, p));
        assert(v.game.cards[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
        let card = &seen.game.catalog.cards[p.card];
        let free = i != except && matches!(card.kind, Kind::Creature) && !p.tapped && matches!(p.combat, Combat::Idle);
        let eligible = if !free {
            false
        } else if matches!(seen.game.phase, Phase::DeclareAttackers) {
            p.since_turn_began && !card.keywords.defender
        } else {
            let target = partner_target(seen, p);
            proof {
                let attackers = v.game.player(v.game.active).battlefield;
                if let Some(a) = target {
                    assert(can_intercept(v.game.cards, permanent(p), attackers[a as int]));
                    assert(can_join(v.game, permanent(p)));
                }
            }
            target.is_some()
        };
        marks.push(eligible);
    }
    proof { lemma_marked(marks@, all.len(), holds); }
    let result = first_of(marks.as_slice());
    proof {
        if let Some(i) = result {
            assert(marks@[i as int]);
            assert(holds(i as int));
            assert(partner_available(v.game, all, except as int));
        } else if partner_available(v.game, all, except as int) {
            let i = choose|i: int| 0 <= i < all.len() && i != except &&
                can_join(v.game, #[trigger] all[i]);
            assert(!marks@[i]);
        }
    }
    result
}

/// Keep the ordinary choice unless a creature would be left alone.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn paired_of(seen: &Seen, proposed: Action) -> (m: Action)
    requires ready(*seen),
    ensures m@ == paired(seen.sight(), proposed@),
{
    proof { lemma_mine(*seen); }
    let (k, _) = seen.seats();
    let field = seen.game.seats[k].battlefield.as_slice();
    let ghost v = seen.sight();
    let ghost all = mine(v).battlefield;
    let number = match proposed {
        Action::Attack(n) | Action::Block(n, _) => Some(n),
        _ => None,
    };
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            all == field_of(field@),
            marks@.len() <= field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == !(all[i].combat is Idle),
        decreases field@.len() - marks@.len(),
    {
        let p = field[marks.len()];
        assert(all[marks@.len() as int] == permanent(p));
        marks.push(!matches!(p.combat, Combat::Idle));
    }
    proof { lemma_marked(marks@, all.len(), |i: int| !(all[i].combat is Idle)); }
    let i = if let Some(n) = number {
        let index = find_on(field, n);
        // A proposed creature is on the field.
        if index == field.len() { return Action::Done; }
        index
    } else {
        match first_of(marks.as_slice()) {
            Some(index) => index,
            None => return Action::Done,
        }
    };
    let p = field[i];
    assert(all[i as int] == permanent(p));
    assert(fine(v.game.cards, p));
    assert(v.game.cards[p.card as int] == seen.game.catalog.cards@[p.card as int]@);
    let dependent = seen.game.catalog.cards[p.card].keywords.needs_companion;
    marks.set(i, false);
    let already = any_marked(marks.as_slice());
    proof {
        if already {
            let j = choose|j: int| 0 <= j < marks@.len() && #[trigger] marks@[j];
            assert(j != i && !(all[j].combat is Idle));
        } else if in_combat(all, i as int) {
            let j = choose|j: int| 0 <= j < all.len() && j != i && !((#[trigger] all[j]).combat is Idle);
            assert(!marks@[j]);
        }
    }
    if !dependent || already {
        return if number.is_some() { proposed } else { Action::Done };
    }
    let Some(j) = partner_of(seen, i) else { return Action::Done; };
    if number.is_some() {
        return proposed;
    }
    let q = field[j];
    assert(all[j as int] == permanent(q));
    // The ordinary choice of attacker already takes any partner there is.
    if matches!(seen.game.phase, Phase::DeclareAttackers) { return Action::Attack(q.number); }
    assert(fine(v.game.cards, q));
    let Some(a) = partner_target(seen, q) else { return unreached(); };
    let active = seat_index(seen.game.active);
    let attackers = seen.game.seats[active].battlefield.as_slice();
    assert(v.game.player(v.game.active).battlefield == field_of(attackers@));
    assert(field_of(attackers@)[a as int] == permanent(attackers[a as int]));
    Action::Block(q.number, attackers[a].number)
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
    let ghost holds = |i: int| needs_point(v.game, all[i]);
    let mut marks: Vec<bool> = Vec::new();
    while marks.len() < field.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            j < 2,
            field@ == seen.game.seats@[j as int].battlefield@,
            all == field_of(field@),
            holds == (|i: int| needs_point(v.game, all[i])),
            marks@.len() <= field@.len(),
            forall|i: int| 0 <= i < marks@.len() ==> #[trigger] marks@[i] == holds(i),
        decreases field@.len() - marks@.len(),
    {
        let p = field[marks.len()];
        assert(all[marks@.len() as int] == permanent(p));
        marks.push(seen.game.needs_point(p));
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
        None => Action::Done,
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

fn legend_of(seen: &Seen) -> (m: Action)
    requires
        ready(*seen),
    ensures
        m@ == kept_legend(seen.sight()),
{
    proof {
        lemma_mine(*seen);
    }
    let ghost v = seen.sight();
    let (k, _) = seen.seats();
    let field = seen.game.seats[k].battlefield.as_slice();
    let ghost all = mine(v).battlefield;
    let ghost cards = v.game.cards;
    let ghost wanted = Seq::new(
        all.len(),
        |i: int|
            if shares(cards, all, i) {
                Some(seq![if all[i].tapped { 1int } else { 0 }, -(all[i].number as int)])
            } else {
                None
            },
    );
    assert forall|x: int| 0 <= x < field@.len() implies (#[trigger] field@[x]).card
        < seen.game.catalog.cards@.len() by {
        assert(all[x] == permanent(field@[x]));
    }
    let mut keys: Vec<Option<Vec<i128>>> = Vec::new();
    while keys.len() < field.len()
        invariant
            ready(*seen),
            v == seen.sight(),
            k < 2,
            all == mine(v).battlefield,
            cards == v.game.cards,
            field@ == seen.game.seats@[k as int].battlefield@,
            all == field_of(field@),
            cards == state_of(seen.game).cards,
            forall|x: int|
                0 <= x < field@.len() ==> (#[trigger] field@[x]).card
                    < seen.game.catalog.cards@.len(),
            wanted == Seq::new(
                all.len(),
                |i: int|
                    if shares(cards, all, i) {
                        Some(seq![if all[i].tapped { 1int } else { 0 }, -(all[i].number as int)])
                    } else {
                        None
                    },
            ),
            keys@.len() <= field@.len(),
            keys_of(keys@) == wanted.take(keys@.len() as int),
        decreases field@.len() - keys@.len(),
    {
        let i = keys.len();
        assert(all[i as int] == permanent(field@[i as int]));
        let key = if seen.game.shared_at(k, i) {
            let tapped: i128 = if field[i].tapped {
                1
            } else {
                0
            };
            let parts = vec![tapped, -(field[i].number as i128)];
            assert(ints(parts@) =~= seq![
                if all[i as int].tapped { 1int } else { 0 },
                -(all[i as int].number as int),
            ]);
            Some(parts)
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
    let Some(i) = least_of(keys.as_slice()) else { return Action::Pass };
    assert(all[i as int] == permanent(field@[i as int]));
    Action::Keep(field[i].number)
}

// Spec: SAFE-1, no number overflows.
// Why: what is seen of a state within bounds is within them.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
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
        &&& seen.game.seats@[k].battlefield@[i].damage <= MOST_DAMAGE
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
        assert(permanent_bounded(s.cards, combat_limit(s), field[i], budget(s), s.stack.len()));
        assert(cards_known(s.cards.len(), s.player(side)));
        assert(p.card < s.cards.len());
        assert(s.cards[p.card as int].power <= 20);
        assert(field[i].damage <= combat_limit(s) + MOST_ADDED * budget(s));
    }
    assert(g.a.battlefield.len() <= zones(g, turn_game::Side::A));
    assert(g.b.battlefield.len() <= zones(g, turn_game::Side::B));
    assert(shaped(seen.game));
    assert(tame(g.cards));
    assert(life_limit(g) == life_limit(s));
    assert(g.a.life == seen.game.seats@[0].life && g.b.life == seen.game.seats@[1].life);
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
            Some(_) => {
                proof {
                    lemma_mine(*seen);
                }
                let (k, _) = seen.seats();
                let ghost field = seen.game.seats@[k as int].battlefield@;
                assert forall|x: int| 0 <= x < field.len() implies (#[trigger] field[x]).card
                    < seen.game.catalog.cards@.len() by {
                    assert(mine(seen.sight()).battlefield[x] == permanent(field[x]));
                }
                if seen.game.shares_a_legend(k) {
                    legend_of(seen)
                } else {
                    priority_move(held, seen)
                }
            },
            None => match seen.game.phase {
                Phase::DeclareAttackers => paired_of(seen, attack_of(seen)),
                Phase::DeclareBlockers => paired_of(seen, block_of(seen)),
                Phase::EarlyDamage | Phase::CombatDamage => assign_of(seen),
                Phase::Cleanup => discard_of(seen),
                _ => Action::Pass,
            },
        }
    }
}

} // verus!
