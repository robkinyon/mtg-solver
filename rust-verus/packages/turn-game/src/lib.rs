//! Two-player turn games. A game gives its rules as a [`Game`], a player is a
//! [`Strategy`], and [`play_out`] plays from a state to a winner.
//!
//! Chance stays outside: whatever is random is settled in the starting state.

mod exec;
pub mod proofs;
pub mod spec;

pub use exec::play_out;
pub use spec::{Game, Side, Step, Strategy};
