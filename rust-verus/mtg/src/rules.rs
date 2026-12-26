//! The rules of the game, as a game for the `turn-game` layer. A card is its
//! power: 1 to 20 for a creature, 0 for a blank. A turn begins with its draw and
//! attack, goes on with plays, and is ended by a move that begins the
//! opponent's.

// Without Verus the specifications are erased, and their types look unused.
#![cfg_attr(not(verus_only), allow(dead_code))]

use vstd::multiset::Multiset;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::game::Creatures;
#[cfg(verus_only)]
use seeded_shuffle::spec::shuffled;
#[cfg(verus_only)]
use turn_game::spec::{winner, Step};
// Kept in the compiled program, unlike the specifications.
use turn_game::Side;

verus! {

pub const MOST_POWER: u8 = 20;

pub const STARTING_LIFE: u8 = 20;

pub const OPENING_HAND: u8 = 7;

pub struct Player {
    pub life: nat,
    pub hand: Multiset<nat>,
    /// The total power of the creatures on the battlefield.
    pub field: nat,
    /// Front first.
    pub library: Seq<nat>,
}

/// A game between two moves.
pub struct State {
    pub mover: Side,
    pub me: Player,
    pub them: Player,
}

#[derive(Clone, Copy)]
pub enum Move {
    /// Put a creature of this power from hand onto the battlefield.
    Play(u8),
    End,
}

/// What the player to move can see.
pub struct Sight {
    pub my_life: nat,
    pub their_life: nat,
    pub my_field: nat,
    pub their_field: nat,
    pub my_library: nat,
    pub their_library: nat,
    pub hand: Multiset<nat>,
}

pub open spec fn view(s: State) -> Sight {
    Sight {
        my_life: s.me.life,
        their_life: s.them.life,
        my_field: s.me.field,
        their_field: s.them.field,
        my_library: s.me.library.len(),
        their_library: s.them.library.len(),
        hand: s.me.hand,
    }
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

/// A turn other than the game's first begins: the mover draws, then attacks with
/// the creatures already on the battlefield.
pub open spec fn begin_turn(s: State) -> Step<State> {
    if s.me.library.len() == 0 {
        Step::Won(s.mover.spec_other())
    } else {
        let life = if s.them.life > s.me.field {
            (s.them.life - s.me.field) as nat
        } else {
            0
        };
        if life == 0 {
            Step::Won(s.mover)
        } else {
            Step::Next(State { them: Player { life, ..s.them }, ..draw(s) })
        }
    }
}

/// The mover puts a creature of `power` onto the battlefield.
pub open spec fn play_creature(s: State, power: u8) -> State {
    State {
        me: Player {
            hand: s.me.hand.remove(power as nat),
            field: s.me.field + power as nat,
            ..s.me
        },
        ..s
    }
}

pub open spec fn apply(s: State, m: Move) -> Step<State> {
    match m {
        Move::Play(power) => Step::Next(play_creature(s, power)),
        Move::End => begin_turn(State { mover: s.mover.spec_other(), me: s.them, them: s.me }),
    }
}

/// A play for each power up to `most` that `hand` holds, highest first.
pub open spec fn plays(hand: Multiset<nat>, most: nat) -> Seq<Move>
    decreases most,
{
    if most == 0 {
        Seq::empty()
    } else {
        let lower = plays(hand, (most - 1) as nat);
        if hand.count(most) > 0 {
            seq![Move::Play(most as u8)] + lower
        } else {
            lower
        }
    }
}

pub open spec fn legal(s: State) -> Seq<Move> {
    plays(s.me.hand, MOST_POWER as nat).push(Move::End)
}

/// The creature cards in `hand`.
pub open spec fn creatures(hand: Multiset<nat>) -> nat {
    (hand.len() - hand.count(0)) as nat
}

/// Lowered by every move: a turn uses up a card of a library, which may join a
/// hand, and a play takes a creature out of one.
pub open spec fn count(s: State) -> nat {
    2 * (s.me.library.len() + s.them.library.len()) + creatures(s.me.hand) + creatures(s.them.hand)
}

/// Play a creature while there is one, the highest power first, then end the
/// turn: the first of the legal moves.
pub struct Greedy;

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

/// Game `g` as it starts, its first turn begun with neither draw nor attack: A
/// is shuffled with stream `2g` and B with `2g + 1`; A opens the even games.
pub open spec fn opening(a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat) -> State {
    let a = deal(shuffled(card_order(a), seed, (2 * g) as u64));
    let b = deal(shuffled(card_order(b), seed, (2 * g + 1) as u64));
    if g % 2 == 0 {
        State { mover: Side::A, me: a, them: b }
    } else {
        State { mover: Side::B, me: b, them: a }
    }
}

pub open spec fn game(a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat) -> Side {
    winner::<Creatures, Greedy, Greedy>(opening(a, b, seed, g), Greedy, Greedy)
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
