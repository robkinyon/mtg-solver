//! The `mtg` program.

mod cards;
mod casting;
mod catalog;
mod choices;
#[cfg_attr(verus_only, verifier::external)]
mod cli;
mod deck;
mod deck_list;
mod game;
mod greedy;
mod load;
mod mana;
mod moves;
mod proofs;
mod rules;
mod statements;
mod strategy;
mod sums;

use cli::main;
// Verus needs its library in scope to check the crate at all.
#[allow(unused_imports)]
use vstd::prelude::*;
