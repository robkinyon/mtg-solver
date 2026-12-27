//! The `play` command.

use crate::{mtg, refused, vector_file, vectors};
use proptest::prelude::*;

const HEADER: &str = "name\ttype\tcost\ttap_mana\tpower\ttoughness\tcolors";

/// The card file of the test vectors.
fn card_file() -> String {
    vector_file("cards.tsv").to_str().unwrap().to_string()
}

fn play<'a>(
    cards: &'a str,
    deck_a: &'a str,
    deck_b: &'a str,
    seed: &'a str,
    games: &'a str,
) -> [&'a str; 11] {
    [
        "play", "--cards", cards, "--deck-a", deck_a, "--deck-b", deck_b, "--seed", seed,
        "--games", games,
    ]
}

/// The line of winners the program prints.
fn winners(cards: &str, deck_a: &str, deck_b: &str, seed: u64, games: usize) -> String {
    let (seed, games) = (seed.to_string(), games.to_string());
    let output = mtg(&play(cards, deck_a, deck_b, &seed, &games)).success();
    let line = String::from_utf8(output.get_output().stdout.clone()).unwrap();
    line.trim_end().to_string()
}

/// A card file holding `text`, written where the tests keep their files.
fn written_file(name: &str, text: &str) -> String {
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, text).unwrap();
    path.to_str().unwrap().to_string()
}

#[test]
fn reproduces_the_vectors() {
    let cards = card_file();
    for line in vectors("play.txt") {
        let [deck_a, deck_b, seed, games, expected] = &line[..] else {
            panic!("malformed vector {line:?}");
        };
        mtg(&play(&cards, deck_a, deck_b, seed, games))
            .success()
            .stdout(format!("{expected}\n"));
    }
}

#[test]
fn bad_values() {
    let cards = card_file();
    let good = "Jackal=1";
    let over = u64::MAX.to_string() + "0";
    let huge = format!("Jackal={}", u64::MAX);
    for deck in [
        "",
        "Jackal",
        "Jackal=",
        "=1",
        "Jackal=1,",
        "Nobody=1",
        "Jackal=-1",
        "Jackal=+1",
        "Jackal=10001",
        "Jackal=5000,Kite=5001",
        "Jackal=1,Jackal=1",
        "Jackal=0,Jackal=0",
        &huge,
        &over,
    ] {
        refused(&play(&cards, deck, good, "0", "1"));
        refused(&play(&cards, good, deck, "0", "1"));
    }
    for number in ["", "-1", "1.5", &over] {
        refused(&play(&cards, good, good, number, "1"));
        refused(&play(&cards, good, good, "0", number));
    }
    refused(&play(&cards, good, good, "0", "0"));
    refused(&play(&cards, good, good, "0", "100001"));
    refused(&play("no/such/file", good, good, "0", "1"));
    refused(&[
        "play", "--deck-a", good, "--deck-b", good, "--seed", "0", "--games", "1",
    ]);
    refused(&["play", "--cards", &cards, "--deck-a", good, "--deck-b", good]);
}

/// CARDS-1: a file that breaks a rule is refused.
#[test]
fn bad_card_files() {
    let creature = "Cub\tCreature\t1G\t0\t1\t1\tG";
    let land = "Wood\tLand\t0\tG\t0\t0\t0";
    let good = written_file("good.tsv", &format!("{HEADER}\n{creature}\n\n{land}\n"));
    mtg(&play(&good, "Cub=1", "Wood=1", "0", "1")).success();
    let bad_rows = [
        "\tCreature\t1G\t0\t1\t1\tG",
        "a,b\tCreature\t1G\t0\t1\t1\tG",
        "a=b\tCreature\t1G\t0\t1\t1\tG",
        "Cub\tSorcery\t1G\t0\t1\t1\tG",
        "Cub\tCreature\t\t0\t1\t1\tG",
        "Cub\tCreature\tG1\t0\t1\t1\tG",
        "Cub\tCreature\t1X\t0\t1\t1\tG",
        "Cub\tCreature\t0\t0\t20\t0\t0",
        "Cub\tCreature\t10001\t0\t1\t1\tG",
        "Cub\tCreature\t10000G\t0\t1\t1\tG",
        "Cub\tCreature\t1G\tG\t1\t1\tG",
        "Cub\tCreature\t1G\t0\t21\t1\tG",
        "Cub\tCreature\t1G\t0\t1\tx\tG",
        "Cub\tCreature\t1G\t0\t1\t1\tX",
        "Cub\tCreature\t1G\t0\t1\t1\t",
        "Cub\tCreature\t1G\t0\t1\t1",
        "Cub\tCreature\t1G\t0\t1\t1\tG\t0",
        "Wood\tLand\t1\tG\t0\t0\t0",
        "Wood\tLand\t0\tX\t0\t0\t0",
        "Wood\tLand\t0\t\t0\t0\t0",
        "Wood\tLand\t0\tG\t1\t0\t0",
        "Wood\tLand\t0\tG\t0\t1\t0",
    ];
    let texts = bad_rows
        .iter()
        .map(|row| format!("{HEADER}\n{row}\n"))
        .chain([
            String::new(),
            format!("name\n{creature}\n"),
            format!("{HEADER}\n{creature}\n{creature}\n"),
        ]);
    for (number, text) in texts.enumerate() {
        let file = written_file(&format!("bad-{number}.tsv"), &text);
        refused(&play(&file, "Cub=1", "Cub=1", "0", "1"));
    }
}

/// CARDS-2 and CARDS-3: neither the order of the rows nor that of the colour
/// letters changes a game.
#[test]
fn the_order_of_rows_and_letters_changes_nothing() {
    let text = std::fs::read_to_string(card_file()).unwrap();
    let mut rows: Vec<String> = text.lines().skip(1).map(str::to_string).collect();
    rows.reverse();
    let text = format!("{HEADER}\n{}\n", rows.join("\n"))
        .replace("\t2RG\t", "\t2GR\t")
        .replace("\tGR\t", "\tRG\t")
        .replace("\tRG\n", "\tGR\n");
    let shuffled = written_file("reordered.tsv", &text);
    for line in vectors("play.txt") {
        let [deck_a, deck_b, seed, games, expected] = &line[..] else {
            panic!("malformed vector {line:?}");
        };
        mtg(&play(&shuffled, deck_a, deck_b, seed, games))
            .success()
            .stdout(format!("{expected}\n"));
    }
}

/// Every colour, costs of several colours, lands that make two or none, and
/// two cards alike but for one name beginning the other. There is no vector for
/// these, so only what every file must give is checked.
#[test]
fn every_colour_can_be_paid() {
    let rows = [
        "Cub\tCreature\t1U\t0\t2\t2\tU",
        "Cubs\tCreature\t1U\t0\t2\t2\tU",
        "Shade\tCreature\t2B\t0\t3\t2\tB",
        "Pair\tCreature\tUB\t0\t2\t1\tUB",
        "Elder\tCreature\t3UUB\t0\t6\t6\tUB",
        "Guard\tCreature\t1WU\t0\t2\t4\tWU",
        "Wyrm\tCreature\tWUBRG\t0\t9\t9\tWUBRG",
        "Island\tLand\t0\tU\t0\t0\t0",
        "Swamp\tLand\t0\tB\t0\t0\t0",
        "Delta\tLand\t0\tUB\t0\t0\t0",
        "Plains\tLand\t0\tW\t0\t0\t0",
        "Prism\tLand\t0\tGRBUW\t0\t0\t0",
        "Waste\tLand\t0\t0\t0\t0\t0",
    ];
    let file = |name: &str, rows: &[&str]| {
        written_file(name, &format!("{HEADER}\n{}\n", rows.join("\n")))
    };
    let cards = file("colours.tsv", &rows);
    let mut reversed = rows;
    reversed.reverse();
    let other_order = file("colours-reversed.tsv", &reversed);
    let decks = [
        "Cub=6,Cubs=6,Shade=6,Pair=6,Island=8,Swamp=8,Delta=6,Waste=2",
        "Elder=6,Guard=8,Wyrm=4,Cub=6,Island=8,Swamp=4,Plains=6,Prism=8",
        "Shade=10,Pair=10,Swamp=10,Delta=6,Island=6",
    ];
    for deck_a in decks {
        for deck_b in decks {
            let first = winners(&cards, deck_a, deck_b, 9, 40);
            assert_eq!(first.len(), 40);
            assert_eq!(winners(&other_order, deck_a, deck_b, 9, 40), first);
        }
    }
}

/// Deck entries, each card at most once, in any order.
fn entries() -> impl Strategy<Value = Vec<(String, u16)>> {
    let names: Vec<String> = std::fs::read_to_string(card_file())
        .unwrap()
        .lines()
        .skip(1)
        .map(|row| row.split('\t').next().unwrap().to_string())
        .collect();
    prop::sample::subsequence(names, 1..6)
        .prop_shuffle()
        .prop_flat_map(|names| {
            let counts = prop::collection::vec(0u16..12, names.len());
            counts.prop_map(move |counts| names.iter().cloned().zip(counts).collect())
        })
}

fn written(entries: &[(String, u16)]) -> String {
    let entries: Vec<String> = entries
        .iter()
        .map(|(name, count)| format!("{name}={count}"))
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
        let cards = card_file();
        let short = winners(&cards, &written(&a), &written(&b), seed, games);
        prop_assert_eq!(short.len(), games);
        prop_assert!(short.chars().all(|winner| winner == 'A' || winner == 'B'));
        let reversed: Vec<(String, u16)> = a.iter().rev().cloned().collect();
        let long = winners(&cards, &written(&reversed), &written(&b), seed, games + more);
        prop_assert_eq!(&long[..games], &short[..]);
    }

    /// GAME-1 and GAME-2: with only lands, the players draw in turn, the
    /// opener not on the first turn, until one cannot.
    #[test]
    fn with_no_creatures_the_first_empty_library_loses(a in 0u32..30, b in 0u32..30, seed: u64) {
        let deck = |count: u32| format!("Mountain={count}");
        let printed = winners(&card_file(), &deck(a), &deck(b), seed, 2);
        let (a, b) = (a.saturating_sub(7), b.saturating_sub(7));
        // A opens game 0 and B game 1. The other player draws first.
        let first = if b <= a { 'A' } else { 'B' };
        let second = if a <= b { 'B' } else { 'A' };
        prop_assert_eq!(printed, String::from_iter([first, second]));
    }
}
