//! The `mtg` program.

#[cfg_attr(verus_only, verifier::external)]
mod cli;
mod deck;
mod game;
mod proofs;
mod rules;
mod statements;

use cli::main;
// Verus needs its library in scope to check the crate at all.
#[allow(unused_imports)]
use vstd::prelude::*;
