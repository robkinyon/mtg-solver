//! The `shuffle` command.

use crate::{mtg, refused, vectors};
use proptest::prelude::*;

fn shuffle<'a>(cards: &'a str, seed: &'a str, stream: &'a str) -> [&'a str; 7] {
    ["shuffle", "--cards", cards, "--seed", seed, "--stream", stream]
}

#[test]
fn reproduces_the_vectors() {
    for line in vectors("shuffle.txt") {
        let [cards, seed, stream, order] = &line[..] else {
            panic!("malformed vector {line:?}");
        };
        mtg(&shuffle(cards, seed, stream))
            .success()
            .stdout(format!("{order}\n"));
    }
}

#[test]
fn bad_values() {
    let over = u64::MAX.to_string() + "0";
    for cards in ["", "1,", "a", "-1", "+1", "10001", "5000,5001", &over] {
        refused(&shuffle(cards, "0", "0"));
    }
    for number in ["", "-1", "+1", "1.5", "0x1", &over] {
        refused(&shuffle("1", number, "0"));
        refused(&shuffle("1", "0", number));
    }
    refused(&["shuffle"]);
    refused(&["shuffle", "--cards", "1", "--seed", "0", "--stream"]);
    refused(&["shuffle", "--cards", "1", "--seed", "0"]);
    refused(&["shuffle", "--cards", "1", "--stream", "0"]);
    refused(&["shuffle", "--seed", "0", "--stream", "0"]);
    refused(&["shuffle", "--cards", "1", "--cards", "1", "--seed", "0", "--stream", "0"]);
    refused(&["shuffle", "--help", "--bogus"]);
    refused(&["shuffle", "--version"]);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    /// SHUFFLE-1 and SHUFFLE-2, through the program.
    #[test]
    fn prints_the_deck_reordered_the_same_way_each_time(
        counts in prop::collection::vec(0usize..20, 1..6),
        seed: u64,
        stream: u64,
    ) {
        let cards = counts.iter().map(usize::to_string).collect::<Vec<_>>().join(",");
        let (seed, stream) = (seed.to_string(), stream.to_string());
        let args = shuffle(&cards, &seed, &stream);
        let first = mtg(&args).success().get_output().stdout.clone();
        mtg(&args).success().stdout(first.clone());
        let mut printed: Vec<usize> = String::from_utf8(first)
            .unwrap()
            .split_whitespace()
            .map(|card| card.parse().unwrap())
            .collect();
        printed.sort();
        let deck: Vec<usize> = counts
            .iter()
            .enumerate()
            .flat_map(|(card, &count)| vec![card; count])
            .collect();
        prop_assert_eq!(printed, deck);
    }
}
