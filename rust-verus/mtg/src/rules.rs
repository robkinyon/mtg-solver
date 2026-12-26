//! The rules of the game. A card is its power: 1 to 20 for a creature, 0 for a
//! blank.

// Without Verus the specifications are erased, and their types look unused.
#![cfg_attr(not(verus_only), allow(dead_code))]

use vstd::multiset::Multiset;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use seeded_shuffle::spec::shuffled;

verus! {

pub const MOST_POWER: u8 = 20;

pub const STARTING_LIFE: u8 = 20;

pub const OPENING_HAND: u8 = 7;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Side {
    A,
    B,
}

impl Side {
    pub open spec fn spec_other(self) -> Side {
        match self {
            Side::A => Side::B,
            Side::B => Side::A,
        }
    }
}

pub struct Player {
    pub life: nat,
    pub hand: Multiset<nat>,
    /// The total power of the creatures on the battlefield.
    pub field: nat,
    /// Front first.
    pub library: Seq<nat>,
}

/// A game between turns.
pub struct State {
    pub mover: Side,
    pub me: Player,
    pub them: Player,
    /// Whether this is the game's first turn.
    pub first: bool,
}

pub enum Step {
    Next(State),
    Won(Side),
}

/// Moves the front card of the mover's library to their hand.
pub open spec fn draw(s: State) -> State {
    State {
        me: Player {
            hand: s.me.hand.insert(s.me.library[0]),
            library: s.me.library.drop_first(),
            ..s.me
        },
        ..s
    }
}

/// The total power of the creatures in `hand` with a power up to `most`.
pub open spec fn power(hand: Multiset<nat>, most: nat) -> nat
    decreases most,
{
    if most == 0 {
        0
    } else {
        power(hand, (most - 1) as nat) + most * hand.count(most)
    }
}

/// Puts every creature in hand onto the battlefield. Blanks stay.
pub open spec fn play_creatures(p: Player) -> Player {
    Player {
        hand: p.hand.filter(|card: nat| !(1 <= card <= MOST_POWER)),
        field: p.field + power(p.hand, MOST_POWER as nat),
        ..p
    }
}

/// Attack and plays, after any draw.
pub open spec fn attack_and_play(s: State) -> Step {
    let life = if s.them.life > s.me.field {
        (s.them.life - s.me.field) as nat
    } else {
        0
    };
    if life == 0 {
        Step::Won(s.mover)
    } else {
        Step::Next(
            State {
                mover: s.mover.spec_other(),
                me: Player { life, ..s.them },
                them: play_creatures(s.me),
                first: false,
            },
        )
    }
}

/// One turn: draw, attack, play. The card drawn is the front of the mover's
/// library.
pub open spec fn turn(s: State) -> Step {
    if s.first {
        attack_and_play(s)
    } else if s.me.library.len() == 0 {
        Step::Won(s.mover.spec_other())
    } else {
        attack_and_play(draw(s))
    }
}

/// What is left to happen: it falls with every turn.
pub open spec fn remaining(s: State) -> nat {
    2 * (s.me.library.len() + s.them.library.len()) + if s.first {
        1nat
    } else {
        0
    }
}

/// The winner of the game played out from `s`.
pub open spec fn winner(s: State) -> Side
    decreases remaining(s),
    via winner_ends
{
    match turn(s) {
        Step::Won(side) => side,
        Step::Next(t) => winner(t),
    }
}

// Spec: GAME-3, every game ends.
// Why: `winner` follows turns until one side has won.
#[verifier::decreases_by]
proof fn winner_ends(s: State) {
    crate::proofs::lemma_turn_ends(s);
}

/// A player as the game is dealt: `cards` shuffled into hand and library.
pub open spec fn deal(cards: Seq<nat>) -> Player {
    let held = if cards.len() < OPENING_HAND {
        cards.len()
    } else {
        OPENING_HAND as nat
    };
    Player {
        life: STARTING_LIFE as nat,
        hand: cards.take(held as int).to_multiset(),
        field: 0,
        library: cards.skip(held as int),
    }
}

/// Game `g`: A is shuffled with stream `2g` and B with `2g + 1`; A opens the
/// even games.
pub open spec fn opening(a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat) -> State {
    let a = deal(shuffled(card_order(a), seed, (2 * g) as u64));
    let b = deal(shuffled(card_order(b), seed, (2 * g + 1) as u64));
    if g % 2 == 0 {
        State { mover: Side::A, me: a, them: b, first: true }
    } else {
        State { mover: Side::B, me: b, them: a, first: true }
    }
}

pub open spec fn game(a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat) -> Side {
    winner(opening(a, b, seed, g))
}

/// The winners of games 0 to `games - 1`.
pub open spec fn run(a: Seq<nat>, b: Seq<nat>, seed: u64, games: nat) -> Seq<Side>
    decreases games,
{
    if games == 0 {
        Seq::empty()
    } else {
        run(a, b, seed, (games - 1) as nat).push(game(a, b, seed, (games - 1) as nat))
    }
}

} // verus!
