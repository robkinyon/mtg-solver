//! The package run as its users run it, on a list of anything.

use proptest::prelude::*;
use seeded_shuffle::{shuffle, swap_by, Generator};

/// Every sequence of draws for `n` things, the `i`th under `n - i`.
fn every_sequence(n: usize) -> Vec<Vec<usize>> {
    (0..n).fold(vec![Vec::new()], |sequences, i| {
        sequences
            .iter()
            .flat_map(|drawn| {
                (0..n - i).map(move |draw| {
                    let mut drawn = drawn.clone();
                    drawn.push(draw);
                    drawn
                })
            })
            .collect()
    })
}

proptest! {
    /// SHUFFLE-1: the same things, each as often.
    #[test]
    fn keeps_the_things(cards: Vec<u8>, seed: u64, stream: u64) {
        let mut shuffled = cards.clone();
        shuffle(&mut shuffled, seed, stream);
        let mut sorted = cards.clone();
        sorted.sort();
        shuffled.sort();
        prop_assert_eq!(shuffled, sorted);
    }

    /// SHUFFLE-2 and SHUFFLE-4: the positions that move are those that move in
    /// any list of that length with that seed and stream.
    #[test]
    fn moves_positions_whatever_is_in_them(cards: Vec<char>, seed: u64, stream: u64) {
        let mut positions: Vec<usize> = (0..cards.len()).collect();
        shuffle(&mut positions, seed, stream);
        let mut shuffled = cards.clone();
        shuffle(&mut shuffled, seed, stream);
        let moved: Vec<char> = positions.iter().map(|&from| cards[from]).collect();
        prop_assert_eq!(shuffled, moved);
    }

    /// SAFE-1 and SAFE-2 with SHUFFLE-3: every draw ends, under its bound.
    #[test]
    fn draws_are_under_the_bound(bound in 1u64.., seed: u64, stream: u64) {
        let mut generator = Generator::new(seed, stream);
        for _ in 0..16 {
            prop_assert!(generator.below(bound) < bound);
        }
    }

}

/// SHUFFLE-3: each ordering of the positions comes from exactly one sequence of
/// draws.
#[test]
fn draws_and_orderings_match() {
    for n in 0..=6usize {
        let mut orderings: Vec<Vec<usize>> = every_sequence(n)
            .iter()
            .map(|draws| {
                let mut positions: Vec<usize> = (0..n).collect();
                swap_by(&mut positions, draws);
                positions
            })
            .collect();
        orderings.sort();
        orderings.dedup();
        assert_eq!(orderings.len(), (1..=n).product::<usize>());
    }
}
