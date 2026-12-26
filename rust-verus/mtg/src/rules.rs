//! The rules of the game: what is in it, what may be done and what that does.
//! Which move is chosen is `strategy.rs`.
//!
//! A card is its place in the card file's card order.

#![cfg_attr(not(verus_only), allow(dead_code))]

use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;
#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use seeded_shuffle::spec::shuffled;
#[cfg(verus_only)]
use turn_game::spec::Step;
// Kept in the compiled program, unlike the specifications.
use crate::cards::{Face, Five};
use turn_game::Side;

verus! {

pub const STARTING_LIFE: u8 = 20;

pub const OPENING_HAND: u8 = 7;

pub const LAND_ALLOWANCE: u8 = 1;

// ---- Things in the game. ----

// The program holds cards as `usize`, and these rules speak of them as `nat`.

/// One thing on a battlefield.
#[derive(Clone, Copy)]
pub struct Permanent<C> {
    pub card: C,
    pub tapped: bool,
    /// Whether its controller has had it since their turn began.
    pub since_turn_began: bool,
}

/// A card in a hand, as someone knows it.
#[derive(Clone, Copy)]
pub enum HandCard<C> {
    Known(C),
    Unknown,
}

#[derive(Clone, Copy)]
pub enum Phase {
    Untap,
    Upkeep,
    Draw,
    FirstMain,
    Combat,
    SecondMain,
    End,
}

pub struct Player {
    pub life: nat,
    /// How many copies the deck holds of each card.
    pub deck: Seq<nat>,
    pub hand: Seq<HandCard<nat>>,
    /// Front first.
    pub library: Seq<nat>,
    /// In the order they arrived.
    pub battlefield: Seq<Permanent<nat>>,
    /// Unspent mana, by colour.
    pub pool: Five<nat>,
    /// How many lands this player may play in a turn, and has this turn.
    pub land_allowance: nat,
    pub lands_played: nat,
}

/// A game between two moves.
pub struct State {
    pub cards: Seq<Face>,
    pub mover: Side,
    pub turn: nat,
    pub phase: Phase,
    pub me: Player,
    pub them: Player,
}

pub enum AnyMove<N, M> {
    PlayLand(N),
    /// Use the ability, of the permanent in this place, that adds mana of this
    /// colour, spending this mana from the pool on its cost.
    Activate(N, N, M),
    /// Cast a creature card, spending this mana from the pool.
    Cast(N, M),
    /// Go on to the next phase; in the end phase, end the turn.
    Pass,
}

pub type Move = AnyMove<nat, Five<nat>>;

pub open spec fn no_mana() -> Five<nat> {
    five(|k: int| 0nat)
}

pub open spec fn mana_total(m: Five<nat>) -> nat {
    m.w + m.u + m.b + m.r + m.g
}

// ---- Costs. ----

/// Whether spending `spend` from `pool` pays `cost`: the total exactly, each
/// colour letter with its own mana of that colour.
pub open spec fn pays_mana(pool: Five<nat>, spend: Five<nat>, cost: ManaCost) -> bool {
    &&& mana_total(spend) == cost.total()
    &&& forall|k: int|
        #![trigger spend.at(k)]
        0 <= k < 5 ==> cost.pips.at(k) <= spend.at(k) <= pool.at(k)
}

/// The mana a cost asks for, in all its parts.
pub open spec fn mana_in(cost: Seq<Part>) -> ManaCost
    decreases cost.len(),
{
    if cost.len() == 0 {
        ManaCost::zero()
    } else {
        match cost.last() {
            Part::Mana(mana) => mana_in(cost.drop_last()).add(mana),
            Part::Tap => mana_in(cost.drop_last()),
        }
    }
}

/// How many times a cost asks for its permanent to be tapped.
pub open spec fn taps_in(cost: Seq<Part>) -> nat
    decreases cost.len(),
{
    if cost.len() == 0 {
        0
    } else {
        taps_in(cost.drop_last()) + match cost.last() {
            Part::Tap => 1nat,
            Part::Mana(_) => 0nat,
        }
    }
}

pub open spec fn untapped_at(s: State, place: int) -> bool {
    0 <= place < s.me.battlefield.len() && !s.me.battlefield[place].tapped
}

/// The state after paying every part of a cost of the permanent in `place`,
/// `spend` being the mana spent, or nothing if it cannot be paid so. A permanent
/// can be tapped only once.
pub open spec fn pay(s: State, cost: Seq<Part>, place: int, spend: Five<nat>) -> Option<State> {
    let taps = taps_in(cost);
    if pays_mana(s.me.pool, spend, mana_in(cost)) && (taps == 0 || (taps == 1 && untapped_at(
        s,
        place,
    ))) {
        let pool = five(|k: int| (s.me.pool.at(k) - spend.at(k)) as nat);
        let battlefield = if taps == 0 {
            s.me.battlefield
        } else {
            s.me.battlefield.update(
                place,
                Permanent { tapped: true, ..s.me.battlefield[place] },
            )
        };
        Some(State { me: Player { pool, battlefield, ..s.me }, ..s })
    } else {
        None
    }
}

// ---- Moves. ----
// A land is played. Every other card is cast: it is a spell until it resolves,
// when it becomes a permanent. Nothing can respond yet, so the move that casts a
// spell also resolves it.

/// A card that has been cast and has not yet resolved.
pub struct Spell<C> {
    pub card: C,
}


/// How many cards of `hand` are known to be `card`.
pub open spec fn copies_in(hand: Seq<HandCard<nat>>, card: nat) -> nat {
    hand.to_multiset().count(HandCard::Known(card))
}

/// Whether `card` is in hand and is a land, or is not.
pub open spec fn holds(s: State, card: nat, land: bool) -> bool {
    card < s.cards.len() && s.cards[card as int].land == land && copies_in(s.me.hand, card) > 0
}

/// The cost of the ability, of the permanent in `place`, that adds mana of
/// colour `k`, if it has one.
pub open spec fn ability(s: State, place: int, k: int) -> Option<Seq<Part>> {
    if 0 <= place < s.me.battlefield.len() && 0 <= k < 5 && s.me.battlefield[place].card
        < s.cards.len() {
        s.cards[s.me.battlefield[place].card as int].mana.at(k)
    } else {
        None
    }
}

pub open spec fn main_phase(phase: Phase) -> bool {
    phase is FirstMain || phase is SecondMain
}

/// The legal moves. None is made in the untap phase; lands are played and
/// creatures cast only in a main phase.
pub open spec fn legal(s: State, m: Move) -> bool {
    !(s.phase is Untap) && match m {
        Move::PlayLand(card) => main_phase(s.phase) && holds(s, card, true) && s.me.lands_played
            < s.me.land_allowance,
        Move::Activate(place, colour, spend) => ability(s, place as int, colour as int) is Some
            && pay(s, ability(s, place as int, colour as int)->0, place as int, spend) is Some,
        Move::Cast(card, spend) => main_phase(s.phase) && holds(s, card, false) && pay(
            s,
            casting_cost(s.cards[card as int]),
            0,
            spend,
        ) is Some,
        Move::Pass => true,
    }
}

/// Where the first `card` of `hand` is, from `from` on.
pub open spec fn place_of(hand: Seq<HandCard<nat>>, card: nat, from: int) -> int
    decreases hand.len() - from,
{
    if from >= hand.len() || hand[from] == HandCard::Known(card) {
        from
    } else {
        place_of(hand, card, from + 1)
    }
}

/// `hand` less one `card`.
pub open spec fn without(hand: Seq<HandCard<nat>>, card: nat) -> Seq<HandCard<nat>> {
    hand.remove(place_of(hand, card, 0))
}

/// A card comes onto the battlefield, untapped.
pub open spec fn arriving(card: nat) -> Permanent<nat> {
    Permanent { card, tapped: false, since_turn_began: false }
}

/// Moves the front card of the mover's library to their hand.
pub open spec fn draw(s: State) -> State {
    State {
        me: Player {
            hand: s.me.hand.push(HandCard::Known(s.me.library[0])),
            library: s.me.library.drop_first(),
            ..s.me
        },
        ..s
    }
}

/// The phase changes, and both mana pools empty.
pub open spec fn enter(s: State, phase: Phase) -> State {
    State {
        phase,
        me: Player { pool: no_mana(), ..s.me },
        them: Player { pool: no_mana(), ..s.them },
        ..s
    }
}

/// The mover's permanents untap, and are theirs since the turn began. No land
/// has been played.
pub open spec fn untap(s: State) -> State {
    let battlefield = s.me.battlefield.map_values(
        |p: Permanent<nat>| Permanent { tapped: false, since_turn_began: true, ..p },
    );
    State { me: Player { battlefield, lands_played: 0, ..s.me }, ..s }
}

/// Whether `p` attacks: an untapped creature that its controller has had since
/// the turn began.
pub open spec fn attacks(cards: Seq<Face>, p: Permanent<nat>) -> bool {
    &&& p.card < cards.len()
    &&& !cards[p.card as int].land
    &&& !p.tapped
    &&& p.since_turn_began
}

/// The total power of what attacks.
pub open spec fn strength(cards: Seq<Face>, battlefield: Seq<Permanent<nat>>) -> nat {
    total(
        Seq::new(
            battlefield.len(),
            |i: int|
                if attacks(cards, battlefield[i]) {
                    cards[battlefield[i].card as int].power
                } else {
                    0
                },
        ),
    )
}

/// The opponent loses the attackers' power, and the attackers become tapped.
pub open spec fn combat(s: State) -> State {
    let attack = strength(s.cards, s.me.battlefield);
    let life = if s.them.life > attack {
        (s.them.life - attack) as nat
    } else {
        0
    };
    let battlefield = s.me.battlefield.map_values(
        |p: Permanent<nat>|
            if attacks(s.cards, p) {
                Permanent { tapped: true, ..p }
            } else {
                p
            },
    );
    State { me: Player { battlefield, ..s.me }, them: Player { life, ..s.them }, ..s }
}

/// The other player's turn begins: they untap, and have their upkeep.
pub open spec fn next_turn(s: State) -> State {
    let theirs = State {
        mover: s.mover.spec_other(),
        turn: s.turn + 1,
        me: s.them,
        them: s.me,
        ..s
    };
    enter(untap(enter(theirs, Phase::Untap)), Phase::Upkeep)
}

/// Passing: on to the next phase, with what that phase does first.
pub open spec fn pass(s: State) -> Step<State> {
    match s.phase {
        Phase::Untap => Step::Next(enter(s, Phase::Upkeep)),
        Phase::Upkeep => {
            let s = enter(s, Phase::Draw);
            // The game's first turn has no draw.
            if s.turn == 1 {
                Step::Next(s)
            } else if s.me.library.len() == 0 {
                Step::Won(s.mover.spec_other())
            } else {
                Step::Next(draw(s))
            }
        },
        Phase::Draw => Step::Next(enter(s, Phase::FirstMain)),
        Phase::FirstMain => {
            let s = combat(enter(s, Phase::Combat));
            if s.them.life == 0 {
                Step::Won(s.mover)
            } else {
                Step::Next(s)
            }
        },
        Phase::Combat => Step::Next(enter(s, Phase::SecondMain)),
        Phase::SecondMain => Step::Next(enter(s, Phase::End)),
        Phase::End => Step::Next(next_turn(s)),
    }
}

/// Casting `card`: its cost is paid, and it leaves the hand to be a spell.
pub open spec fn cast(s: State, card: nat, spend: Five<nat>) -> (State, Spell<nat>) {
    let t = pay(s, casting_cost(s.cards[card as int]), 0, spend)->0;
    (State { me: Player { hand: without(t.me.hand, card), ..t.me }, ..t }, Spell { card })
}

/// A resolving spell becomes a creature.
pub open spec fn resolve(s: State, spell: Spell<nat>) -> State {
    let battlefield = s.me.battlefield.push(arriving(spell.card));
    State { me: Player { battlefield, ..s.me }, ..s }
}

pub open spec fn apply(s: State, m: Move) -> Step<State> {
    match m {
        Move::PlayLand(card) => Step::Next(
            State {
                me: Player {
                    hand: without(s.me.hand, card),
                    battlefield: s.me.battlefield.push(arriving(card)),
                    lands_played: s.me.lands_played + 1,
                    ..s.me
                },
                ..s
            },
        ),
        Move::Activate(place, colour, spend) => {
            let cost = ability(s, place as int, colour as int)->0;
            let t = pay(s, cost, place as int, spend)->0;
            let pool = five(
                |k: int|
                    t.me.pool.at(k) + if k == colour {
                        1nat
                    } else {
                        0
                    },
            );
            Step::Next(State { me: Player { pool, ..t.me }, ..t })
        },
        Move::Cast(card, spend) => {
            let (t, spell) = cast(s, card, spend);
            Step::Next(resolve(t, spell))
        },
        Move::Pass => pass(s),
    }
}

// ---- What lowers with every move. ----

/// How many cards a player has, wherever they are.
pub open spec fn owned(p: Player) -> nat {
    p.library.len() + p.hand.len() + p.battlefield.len()
}

pub open spec fn untapped_things(p: Player) -> nat {
    p.battlefield.filter(|x: Permanent<nat>| !x.tapped).len()
}

/// Every ability is paid for, among other things, by tapping: so abilities run
/// out. A card file gives no other kind.
pub open spec fn every_ability_taps(cards: Seq<Face>) -> bool {
    forall|c: int, k: int|
        0 <= c < cards.len() && 0 <= k < 5 ==> (#[trigger] cards[c].mana.at(k) matches Some(cost)
            ==> taps_in(cost) > 0)
}

/// How far a turn has to go.
pub open spec fn phases_left(phase: Phase) -> nat {
    match phase {
        Phase::Untap => 6,
        Phase::Upkeep => 5,
        Phase::Draw => 4,
        Phase::FirstMain => 3,
        Phase::Combat => 2,
        Phase::SecondMain => 1,
        Phase::End => 0,
    }
}

/// Lowered by every legal move. In turn: the cards still to be drawn once this
/// turn has had its draw, the phases left, and what moves within a phase use up.
/// No card ever leaves the game, so each outweighs all that follow it.
pub open spec fn count(s: State) -> nat {
    let bound = 4 * (owned(s.me) + owned(s.them)) + 1;
    let coming: nat = if s.phase is Upkeep && s.turn > 1 {
        1
    } else {
        0
    };
    let draws = (s.me.library.len() + s.them.library.len() + 1 - coming) as nat;
    (draws * 7 + phases_left(s.phase)) * bound + 2 * (s.me.hand.len() + s.them.hand.len())
        + untapped_things(s.me) + untapped_things(s.them)
}

/// What holds of every state that play with a card file's cards can come to.
pub open spec fn playable(s: State) -> bool {
    every_ability_taps(s.cards) && !(s.phase is Untap) && s.turn >= 1
}

// ---- Paying with lands, as the strategy plans it. ----

/// How many there are in all.
pub open spec fn total(v: Seq<nat>) -> nat
    decreases v.len(),
{
    if v.len() == 0 {
        0
    } else {
        total(v.drop_last()) + v.last()
    }
}

/// The set of lands `tap`, so many of each card, can pay `cost`: it has as many
/// lands as the total, and `letters` gives each colour letter its own land that
/// makes that colour.
pub open spec fn assigns(
    cards: Seq<Face>,
    tap: Seq<nat>,
    cost: ManaCost,
    letters: Five<Seq<nat>>,
) -> bool {
    &&& forall|k: int|
        #![trigger letters.at(k)]
        0 <= k < 5 ==> {
            &&& letters.at(k).len() == cards.len()
            &&& total(letters.at(k)) == cost.pips.at(k)
            &&& forall|c: int|
                0 <= c < cards.len() && #[trigger] letters.at(k)[c] > 0 ==> makes(cards[c]).at(k)
        }
    &&& forall|c: int|
        0 <= c < cards.len() ==> letters.w[c] + letters.u[c] + letters.b[c] + letters.r[c]
            + letters.g[c] <= #[trigger] tap[c]
}

pub open spec fn lands_pay(cards: Seq<Face>, tap: Seq<nat>, cost: ManaCost) -> bool {
    &&& tap.len() == cards.len()
    &&& total(tap) == cost.total()
    &&& exists|letters: Five<Seq<nat>>| assigns(cards, tap, cost, letters)
}

/// Whether `tap` is a set of the lands `lands`.
pub open spec fn within(tap: Seq<nat>, lands: Seq<nat>) -> bool {
    &&& tap.len() == lands.len()
    &&& forall|c: int| 0 <= c < tap.len() ==> #[trigger] tap[c] <= lands[c]
}

/// Whether some set of `lands` can pay `cost`.
pub open spec fn payable(cards: Seq<Face>, lands: Seq<nat>, cost: ManaCost) -> bool {
    exists|tap: Seq<nat>| within(tap, lands) && #[trigger] lands_pay(cards, tap, cost)
}

// ---- The deal. ----

/// A player as the game is dealt: `order`, their deck shuffled, into hand and
/// library.
pub open spec fn deal(deck: Seq<nat>, order: Seq<nat>) -> Player {
    let held = if order.len() < OPENING_HAND {
        order.len()
    } else {
        OPENING_HAND as nat
    };
    Player {
        life: STARTING_LIFE as nat,
        deck,
        hand: order.take(held as int).map_values(|card: nat| HandCard::Known(card)),
        library: order.skip(held as int),
        battlefield: Seq::empty(),
        pool: no_mana(),
        land_allowance: LAND_ALLOWANCE as nat,
        lands_played: 0,
    }
}

/// Game `g` as it starts, in the first turn's upkeep: A is shuffled with stream `2g` and B with `2g + 1`; A opens the even
/// games.
pub open spec fn opening(cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat) -> State {
    let a = deal(a, shuffled(card_order(a), seed, (2 * g) as u64));
    let b = deal(b, shuffled(card_order(b), seed, (2 * g + 1) as u64));
    let (mover, me, them) = if g % 2 == 0 {
        (Side::A, a, b)
    } else {
        (Side::B, b, a)
    };
    State { cards, mover, turn: 1, phase: Phase::Upkeep, me, them }
}

} // verus!
