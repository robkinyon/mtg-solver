//! The `play` command.

use crate::{mtg, refused, vectors};
use proptest::prelude::*;

fn play<'a>(deck_a: &'a str, deck_b: &'a str, seed: &'a str, games: &'a str) -> [&'a str; 9] {
    [
        "play", "--deck-a", deck_a, "--deck-b", deck_b, "--seed", seed, "--games", games,
    ]
}

/// The line of winners the program prints.
fn winners(deck_a: &str, deck_b: &str, seed: u64, games: usize) -> String {
    let (seed, games) = (seed.to_string(), games.to_string());
    let output = mtg(&play(deck_a, deck_b, &seed, &games)).success();
    let line = String::from_utf8(output.get_output().stdout.clone()).unwrap();
    line.trim_end().to_string()
}

#[test]
fn reproduces_the_vectors() {
    for line in vectors("play.txt") {
        let [deck_a, deck_b, seed, games, expected] = &line[..] else {
            panic!("malformed vector {line:?}");
        };
        mtg(&play(deck_a, deck_b, seed, games))
            .success()
            .stdout(format!("{expected}\n"));
    }
}

#[test]
fn bad_values() {
    let over = u64::MAX.to_string() + "0";
    for deck in [
        "", "1", "1=", "=1", "1=1,", "a=1", "1=-1", "+1=1", "21=1", "256=1", "1=10001",
        "1=5000,2=5001", "1=1,1=1", "1=0,1=0", &over,
    ] {
        refused(&play(deck, "1=1", "0", "1"));
        refused(&play("1=1", deck, "0", "1"));
    }
    for number in ["", "-1", "1.5", &over] {
        refused(&play("1=1", "1=1", number, "1"));
        refused(&play("1=1", "1=1", "0", number));
    }
    refused(&play("1=1", "1=1", "0", "0"));
    refused(&play("1=1", "1=1", "0", "100001"));
    refused(&["play", "--deck-a", "1=1", "--deck-b", "1=1", "--seed", "0"]);
}

/// Deck entries, each power at most once, in any order.
fn entries() -> impl Strategy<Value = Vec<(u8, u16)>> {
    let powers: Vec<u8> = (0..=20).collect();
    prop::sample::subsequence(powers, 1..6)
        .prop_shuffle()
        .prop_flat_map(|powers| {
            let counts = prop::collection::vec(0u16..12, powers.len());
            counts.prop_map(move |counts| powers.iter().copied().zip(counts).collect())
        })
}

fn written(entries: &[(u8, u16)]) -> String {
    let entries: Vec<String> = entries
        .iter()
        .map(|(power, count)| format!("{power}={count}"))
        .collect();
    entries.join(",")
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    /// SAMPLE-1 and GAME-3: every game has one winner, which depends on neither
    /// the number of games nor the order a deck is written in.
    #[test]
    fn a_game_is_fixed_by_its_decks_seed_and_number(
        a in entries(),
        b in entries(),
        seed: u64,
        games in 1usize..30,
        more in 0usize..30,
    ) {
        let short = winners(&written(&a), &written(&b), seed, games);
        prop_assert_eq!(short.len(), games);
        prop_assert!(short.chars().all(|winner| winner == 'A' || winner == 'B'));
        let reversed: Vec<(u8, u16)> = a.iter().rev().copied().collect();
        let long = winners(&written(&reversed), &written(&b), seed, games + more);
        prop_assert_eq!(&long[..games], &short[..]);
    }

    /// GAME-1 and GAME-2: with only blanks, the players draw in turn, the
    /// opener not on the first turn, until one cannot.
    #[test]
    fn with_no_creatures_the_first_empty_library_loses(a in 0u32..30, b in 0u32..30, seed: u64) {
        let printed = winners(&format!("0={a}"), &format!("0={b}"), seed, 2);
        let (a, b) = (a.saturating_sub(7), b.saturating_sub(7));
        // A opens game 0 and B game 1. The other player draws first.
        let first = if b <= a { 'A' } else { 'B' };
        let second = if a <= b { 'B' } else { 'A' };
        prop_assert_eq!(printed, String::from_iter([first, second]));
    }
}
