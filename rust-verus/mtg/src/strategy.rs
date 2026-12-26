//! What the player to move knows, and the program's choice from it.

#![cfg_attr(not(verus_only), allow(dead_code))]

use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;
#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::game::Magic;
#[cfg(verus_only)]
use turn_game::spec::winner;
use crate::cards::{Face, Five};
use crate::rules::*;
#[cfg(verus_only)]
use turn_game::Side;

verus! {

/// What a player knows.
pub struct Sight {
    /// The card file.
    pub cards: Seq<Face>,
    pub turn: nat,
    pub phase: Phase,
    pub my_life: nat,
    pub their_life: nat,
    pub my_deck: Seq<nat>,
    pub my_hand: Seq<HandCard<nat>>,
    /// The opponent's hand, as far as it is known.
    pub their_hand: Seq<HandCard<nat>>,
    pub my_battlefield: Seq<Permanent<nat>>,
    pub their_battlefield: Seq<Permanent<nat>>,
    pub my_pool: Five<nat>,
    pub their_pool: Five<nat>,
    pub my_library: nat,
    pub their_library: nat,
    pub my_land_allowance: nat,
    pub my_lands_played: nat,
}

/// Nothing is known of the opponent's cards yet.
pub open spec fn unknown(hand: Seq<HandCard<nat>>) -> Seq<HandCard<nat>> {
    Seq::new(hand.len(), |i: int| HandCard::Unknown)
}

pub open spec fn view(s: State) -> Sight {
    Sight {
        cards: s.cards,
        turn: s.turn,
        phase: s.phase,
        my_life: s.me.life,
        their_life: s.them.life,
        my_deck: s.me.deck,
        my_hand: s.me.hand,
        their_hand: unknown(s.them.hand),
        my_battlefield: s.me.battlefield,
        their_battlefield: s.them.battlefield,
        my_pool: s.me.pool,
        their_pool: s.them.pool,
        my_library: s.me.library.len(),
        their_library: s.them.library.len(),
        my_land_allowance: s.me.land_allowance,
        my_lands_played: s.me.lands_played,
    }
}

/// Whether a permanent is an untapped `card`.
pub open spec fn untapped_card(card: int) -> spec_fn(Permanent<nat>) -> bool {
    |p: Permanent<nat>| !p.tapped && p.card == card
}

/// The untapped lands that make some mana, so many of each card.
pub open spec fn untapped_lands(cards: Seq<Face>, battlefield: Seq<Permanent<nat>>) -> Seq<nat> {
    Seq::new(
        cards.len(),
        |c: int|
            if cards[c].land && meets(makes(cards[c]), any_colour()) {
                battlefield.filter(untapped_card(c)).len()
            } else {
                0
            },
    )
}

pub open spec fn any_colour() -> Five<bool> {
    five(|k: int| true)
}

pub open spec fn meets(a: Five<bool>, b: Five<bool>) -> bool {
    a.w && b.w || a.u && b.u || a.b && b.b || a.r && b.r || a.g && b.g
}

// ---- Which creatures. ----

pub open spec fn smaller(a: nat, b: nat) -> nat {
    if a < b {
        a
    } else {
        b
    }
}

/// What is left of `cost` once the mana in `pool` is counted against it.
pub open spec fn rest(cost: ManaCost, pool: Five<nat>) -> ManaCost {
    let used = five(|k: int| smaller(cost.pips.at(k), pool.at(k)));
    let spare = (mana_total(pool) - mana_total(used)) as nat;
    ManaCost {
        generic: (cost.generic - smaller(cost.generic, spare)) as nat,
        pips: five(|k: int| (cost.pips.at(k) - used.at(k)) as nat),
    }
}

/// The combined cost of the creatures in `list`.
pub open spec fn together(cards: Seq<Face>, list: Seq<nat>) -> ManaCost
    decreases list.len(),
{
    if list.len() == 0 {
        ManaCost::zero()
    } else {
        cards[list[0] as int].cost.add(together(cards, list.drop_first()))
    }
}

/// What lands must still pay for `list`, the pool's mana being for the first.
pub open spec fn needed(cards: Seq<Face>, pool: Five<nat>, list: Seq<nat>) -> ManaCost {
    if list.len() == 0 {
        ManaCost::zero()
    } else {
        rest(cards[list[0] as int].cost, pool).add(together(cards, list.drop_first()))
    }
}

/// What creatures are chosen by: highest power first, then lowest total cost,
/// then card order.
pub open spec fn rank(cards: Seq<Face>, c: nat) -> Seq<int> {
    seq![-(cards[c as int].power as int), cards[c as int].cost.total() as int, c as int]
}

pub open spec fn by_rank(cards: Seq<Face>) -> spec_fn(nat, nat) -> bool {
    |a: nat, b: nat| lex_le(rank(cards, a), rank(cards, b))
}

/// The creature cards held, in the order they are considered.
pub open spec fn candidates(cards: Seq<Face>, hand: Seq<HandCard<nat>>) -> Seq<nat> {
    listing(
        Seq::new(cards.len(), |c: int| c as nat).sort_by(by_rank(cards)).map_values(
            |c: nat|
                (
                    c,
                    if cards[c as int].land {
                        0
                    } else {
                        copies_in(hand, c)
                    },
                ),
        ),
    )
}

/// Goes through `queue`, choosing each one whose cost, combined with those
/// already `chosen`, can be paid.
pub open spec fn walk(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    queue: Seq<nat>,
    chosen: Seq<nat>,
) -> Seq<nat>
    decreases queue.len(),
{
    if queue.len() == 0 {
        chosen
    } else if payable(cards, lands, needed(cards, pool, chosen.push(queue[0]))) {
        walk(cards, lands, pool, queue.drop_first(), chosen.push(queue[0]))
    } else {
        walk(cards, lands, pool, queue.drop_first(), chosen)
    }
}

/// The creatures still to cast, in order.
pub open spec fn plan(v: Sight) -> Seq<nat> {
    walk(
        v.cards,
        untapped_lands(v.cards, v.my_battlefield),
        v.my_pool,
        candidates(v.cards, v.my_hand),
        Seq::empty(),
    )
}

// ---- Making mana. ----

/// The first colour, from `k` on, that `cost` has a letter of.
pub open spec fn wanted_colour(cost: ManaCost, k: int) -> Option<int>
    decreases 5 - k,
{
    if k >= 5 {
        None
    } else if cost.pips.at(k) > 0 {
        Some(k)
    } else {
        wanted_colour(cost, k + 1)
    }
}

/// `cost` less one mana: a letter of colour `k`, or generic.
pub open spec fn less(cost: ManaCost, k: Option<int>) -> ManaCost {
    match k {
        Some(k) => ManaCost {
            pips: five(|i: int| (cost.pips.at(i) - if i == k { 1int } else { 0 }) as nat),
            ..cost
        },
        None => ManaCost { generic: (cost.generic - 1) as nat, ..cost },
    }
}

/// `v` with one fewer of `card`.
pub open spec fn one_fewer(v: Seq<nat>, card: int) -> Seq<nat> {
    v.update(card, (v[card] - 1) as nat)
}

/// Whether tapping a land of card `c` for the colour `k`, or for generic mana if
/// `None`, leaves `after` payable.
pub open spec fn serves(
    cards: Seq<Face>,
    lands: Seq<nat>,
    k: Option<int>,
    after: ManaCost,
    c: int,
) -> bool {
    &&& lands[c] > 0
    &&& k matches Some(k) ==> makes(cards[c]).at(k)
    &&& payable(cards, one_fewer(lands, c), after)
}

/// The first land in card order, from `from` on, that serves.
pub open spec fn first_land(
    cards: Seq<Face>,
    lands: Seq<nat>,
    k: Option<int>,
    after: ManaCost,
    from: int,
) -> Option<int>
    decreases cards.len() - from,
{
    if from >= cards.len() {
        None
    } else if serves(cards, lands, k, after, from) {
        Some(from)
    } else {
        first_land(cards, lands, k, after, from + 1)
    }
}

/// The first colour, from `k` on, that a card makes.
pub open spec fn first_made(makes: Five<bool>, k: int) -> int
    decreases 5 - k,
{
    if k >= 4 || makes.at(k) {
        k
    } else {
        first_made(makes, k + 1)
    }
}

/// Where the earliest untapped permanent of `card` is, from `from` on.
pub open spec fn first_untapped(battlefield: Seq<Permanent<nat>>, card: int, from: int) -> int
    decreases battlefield.len() - from,
{
    if from >= battlefield.len() || (!battlefield[from].tapped && battlefield[from].card == card) {
        from
    } else {
        first_untapped(battlefield, card, from + 1)
    }
}

/// What is taken from `pool` to pay `cost`: each letter's colour, then the rest
/// of the total from what is left, colour by colour.
pub open spec fn spending(pool: Five<nat>, cost: ManaCost) -> Five<nat> {
    let w = smaller((pool.w - cost.pips.w) as nat, cost.generic);
    let u = smaller((pool.u - cost.pips.u) as nat, (cost.generic - w) as nat);
    let b = smaller((pool.b - cost.pips.b) as nat, (cost.generic - w - u) as nat);
    let r = smaller((pool.r - cost.pips.r) as nat, (cost.generic - w - u - b) as nat);
    let g = smaller((pool.g - cost.pips.g) as nat, (cost.generic - w - u - b - r) as nat);
    Five {
        w: cost.pips.w + w,
        u: cost.pips.u + u,
        b: cost.pips.b + b,
        r: cost.pips.r + r,
        g: cost.pips.g + g,
    }
}

/// The next move towards casting the first creature of the plan: make one more
/// mana for it, or cast it.
pub open spec fn casting(v: Sight, plan: Seq<nat>) -> Move {
    let cost = v.cards[plan[0] as int].cost;
    let left = rest(cost, v.my_pool);
    if left.total() == 0 {
        Move::Cast(plan[0], spending(v.my_pool, cost))
    } else {
        let k = wanted_colour(left, 0);
        let lands = untapped_lands(v.cards, v.my_battlefield);
        let after = less(needed(v.cards, v.my_pool, plan), k);
        match first_land(v.cards, lands, k, after, 0) {
            None => Move::Pass,
            Some(c) => Move::Activate(
                first_untapped(v.my_battlefield, c, 0) as nat,
                match k {
                    Some(k) => k,
                    None => first_made(makes(v.cards[c]), 0),
                } as nat,
                no_mana(),
            ),
        }
    }
}

// ---- Which land. ----

/// Some creature of the player's deck, or the creatures held together, could not
/// be paid for with the untapped lands.
pub open spec fn land_wanted(v: Sight) -> bool {
    let lands = untapped_lands(v.cards, v.my_battlefield);
    ||| exists|c: int|
        0 <= c < v.cards.len() && !(#[trigger] v.cards[c]).land && v.my_deck[c] > 0 && !payable(
            v.cards,
            lands,
            v.cards[c].cost,
        )
    ||| !payable(v.cards, lands, together(v.cards, candidates(v.cards, v.my_hand)))
}

/// The number of `lands` that make a colour of `colours`.
pub open spec fn supply(cards: Seq<Face>, lands: Seq<nat>, colours: Five<bool>) -> nat {
    total(
        Seq::new(
            cards.len(),
            |c: int|
                if meets(makes(cards[c]), colours) {
                    lands[c]
                } else {
                    0
                },
        ),
    )
}

pub open spec fn only(k: int) -> Five<bool> {
    five(|i: int| i == k)
}

/// `a * (d + 1) + m`, with a land of card `land` counted as on the battlefield.
pub open spec fn worth(v: Sight, land: nat) -> nat {
    let lands = untapped_lands(v.cards, v.my_battlefield.push(arriving(land)));
    let held = together(v.cards, candidates(v.cards, v.my_hand));
    let a = total(
        Seq::new(
            v.cards.len(),
            |c: int|
                if !v.cards[c].land && payable(v.cards, lands, v.cards[c].cost) {
                    copies_in(v.my_hand, c as nat)
                } else {
                    0
                },
        ),
    );
    let d = mana_total(held.pips);
    let m = smaller(supply(v.cards, lands, only(0)), held.pips.w) + smaller(
        supply(v.cards, lands, only(1)),
        held.pips.u,
    ) + smaller(supply(v.cards, lands, only(2)), held.pips.b) + smaller(
        supply(v.cards, lands, only(3)),
        held.pips.r,
    ) + smaller(supply(v.cards, lands, only(4)), held.pips.g);
    a * (d + 1) + m
}

/// The best land with a mana ability held among the first `upto` cards; ties go
/// to the earlier.
pub open spec fn best_land(v: Sight, upto: nat) -> Option<nat>
    decreases upto,
{
    if upto == 0 {
        None
    } else {
        let c = (upto - 1) as nat;
        let best = best_land(v, c);
        if c < v.cards.len() && v.cards[c as int].land && meets(
            makes(v.cards[c as int]),
            any_colour(),
        ) && copies_in(v.my_hand, c) > 0 && (
        best is None || worth(v, c) > worth(v, best->0)) {
            Some(c)
        } else {
            best
        }
    }
}

// ---- The choice. ----

/// Whether casting has begun this turn: a land is tapped.
pub open spec fn casting_begun(v: Sight) -> bool {
    exists|i: int|
        0 <= i < v.my_battlefield.len() && (#[trigger] v.my_battlefield[i]).tapped
            && v.cards[v.my_battlefield[i].card as int].land
}

/// The land the second main phase plays first, if any: one is wanted and
/// casting has not begun.
pub open spec fn land_play(v: Sight) -> Option<nat> {
    if v.my_lands_played < v.my_land_allowance && !casting_begun(v) && land_wanted(v) {
        best_land(v, v.cards.len())
    } else {
        None
    }
}

/// The program's strategy: it does everything in the second main phase, since
/// nothing it could cast can affect combat. There, a land if one is wanted, then
/// the creatures chosen, each as `casting` says, then pass.
pub open spec fn choice(v: Sight) -> Move {
    let plan = plan(v);
    if !(v.phase is SecondMain) {
        Move::Pass
    } else {
        match land_play(v) {
            Some(card) => Move::PlayLand(card),
            None => if plan.len() > 0 {
                casting(v, plan)
            } else {
                Move::Pass
            },
        }
    }
}

pub struct Greedy;

// ---- A game and a run. ----

pub open spec fn game(cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat) -> Side {
    winner::<Magic, Greedy, Greedy>(opening(cards, a, b, seed, g), Greedy, Greedy)
}

/// The winners of games 0 to `games - 1`.
pub open spec fn run(cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, games: nat) -> Seq<Side>
    decreases games,
{
    if games == 0 {
        Seq::empty()
    } else {
        run(cards, a, b, seed, (games - 1) as nat).push(
            game(cards, a, b, seed, (games - 1) as nat),
        )
    }
}

} // verus!
