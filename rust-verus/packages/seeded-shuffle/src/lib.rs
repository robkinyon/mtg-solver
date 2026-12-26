//! Shuffles a list of anything, replayably, from a seed and a stream number.
//!
//! The generator is SplitMix64 with its own way of starting a stream. Verus
//! checks that the code does what [`spec`] says, that no index is out of range
//! or sum overflows (SAFE-1) and that every loop ends (SAFE-2).

mod exec;
pub mod proofs;
pub mod spec;

pub use exec::{shuffle, swap_by, Generator};
