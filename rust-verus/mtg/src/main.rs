//! The `mtg` program.

mod cards;
mod casting;
mod bounds;
mod catalog;
mod choices;
#[cfg_attr(verus_only, verifier::external)]
mod cli;
mod counting;
mod deck;
mod deck_list;
mod event_proofs;
mod events;
mod game;
mod greedy;
mod holding;
mod invariants;
mod legality;
mod load;
mod mana;
mod owned;
mod parse;
mod proofs;
mod reorder;
mod rules;
mod statements;
mod strategy;
mod sums;

use cli::main;
// Verus needs its library in scope to check the crate at all.
#[allow(unused_imports)]
use vstd::prelude::*;
