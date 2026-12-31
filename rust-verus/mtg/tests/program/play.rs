//! The `play` command.

use crate::{mtg, refused, vector_file, vectors};
use proptest::prelude::*;

/// The card file of the test vectors.
fn card_file() -> String {
    vector_file("cards.toml").to_str().unwrap().to_string()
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
    let good = "Test Jackal=1";
    let over = u64::MAX.to_string() + "0";
    let huge = format!("Test Jackal={}", u64::MAX);
    for deck in [
        "",
        "Test Jackal",
        "Test Jackal=",
        "=1",
        "Test Jackal=1,",
        "Nobody=1",
        "Test Jackal=-1",
        "Test Jackal=+1",
        "Test Jackal=10001",
        "Test Jackal=5000,Test Kite=5001",
        "Test Jackal=1,Test Jackal=1",
        "Test Jackal=0,Test Jackal=0",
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

/// A `[[card]]` table.
fn card(name: &str, kind: &str, cost: &str, more: &str) -> String {
    format!("[[card]]\nname = \"{name}\"\ntype = \"{kind}\"\nmana_cost = \"{cost}\"\n{more}\n")
}

fn creature(name: &str, cost: &str, power: u8, toughness: u8) -> String {
    let more = format!("power = {power}\ntoughness = {toughness}\n");
    card(name, "Creature", cost, &more)
}

/// An ability of a `[[card]]`, from the items of its cost and its effect.
fn ability(cost: &str, effect: &str) -> String {
    format!("[[card.ability]]\ncost = [{cost}]\neffect = [{{ {effect} }}]\n")
}

fn land(name: &str, mana: &[&str]) -> String {
    let abilities: String = mana
        .iter()
        .map(|letters| ability("{ tap = true }", &format!("add_mana = \"{letters}\"")))
        .collect();
    card(name, "Land", "0", &abilities)
}

fn instant(name: &str, cost: &str, effect: &str) -> String {
    card(name, "Instant", cost, &format!("effect = [{{ {effect} }}]\n"))
}

/// CARDS-1: a file that breaks a rule is refused.
#[test]
fn bad_card_files() {
    let cub = creature("Cub", "1G", 1, 1);
    let wood = land("Wood", &["G"]);
    let good = written_file("good.toml", &format!("{cub}{wood}"));
    mtg(&play(&good, "Cub=1", "Wood=1", "0", "1")).success();
    let stats = "power = 1\ntoughness = 1\n";
    let tap = "{ tap = true }";
    let bad_cards = [
        creature("", "1G", 1, 1),
        creature("a,b", "1G", 1, 1),
        creature("a=b", "1G", 1, 1),
        card("Cub", "Sorcery", "1G", ""),
        creature("Cub", "", 1, 1),
        creature("Cub", "G1", 1, 1),
        creature("Cub", "1X", 1, 1),
        creature("Cub", "10001", 1, 1),
        creature("Cub", "10000G", 1, 1),
        creature("Cub", "1G", 21, 1),
        card("Cub", "Creature", "1G", "power = 1\n"),
        card("Cub", "Creature", "1G", "power = \"1\"\ntoughness = 1\n"),
        card("Cub", "Creature", "1G", "power = -1\ntoughness = 1\n"),
        card("Cub", "Creature", "1G", "power = 1.5\ntoughness = 1\n"),
        card("Cub", "Creature", "1G", &format!("{stats}colors = \"X\"\n")),
        card("Cub", "Creature", "1G", &format!("{stats}colors = 1\n")),
        card("Cub", "Creature", "1G", &format!("{stats}flying = true\n")),
        card("Cub", "Creature", "1G", &format!("{stats}ability = 1\n")),
        card("Cub", "Creature", "1G", &format!("{stats}ability = [1]\n")),
        land("Wood", &[""]),
        land("Wood", &["X"]),
        land("Wood", &["GGGGGGGGGGGGGGGGGGGGG"]),
        card("Wood", "Land", "1", ""),
        card("Wood", "Land", "0", "power = 1\n"),
        card("Cub", "Creature", "1G", &format!("{stats}{}", ability("", "damage = 1, target = \"any\""))),
        card("Wood", "Land", "0", &ability("{ mana = \"1\" }", "add_mana = \"G\"")),
        card("Wood", "Land", "0", &ability("{ tap = false }", "add_mana = \"G\"")),
        card("Wood", "Land", "0", &ability("{ mana = 1 }, { tap = true }", "add_mana = \"G\"")),
        card("Wood", "Land", "0", &ability("{ mana = \"X\" }, { tap = true }", "add_mana = \"G\"")),
        card("Wood", "Land", "0", &ability("{ tap = true, sacrifice = true }", "add_mana = \"G\"")),
        card("Wood", "Land", "0", &ability(&[tap; 101].join(", "), "add_mana = \"G\"")),
        card("Wood", "Land", "0", "[[card.ability]]\ncost = [{ tap = true }]\n"),
        card("Zap", "Instant", "R", ""),
        card("Zap", "Instant", "R", "effect = []\n"),
        card("Zap", "Instant", "R", "effect = 1\n"),
        instant("Zap", "R", "add_mana = \"R\""),
        card("Zap", "Instant", "R", "supertypes = [\"Legendary\"]\neffect = [{ damage = 1, target = \"any\" }]\n"),
        instant("Zap", "R", "damage = 0, target = \"any\""),
        instant("Zap", "R", "damage = 1, target = \"creature\""),
        instant("Zap", "R", "damage = 1"),
        instant("Zap", "R", "pump = [1], target = \"creature\""),
        instant("Zap", "R", "pump = 1, target = \"creature\""),
        instant("Zap", "R", "pump = [1, 21], target = \"creature\""),
        instant("Zap", "R", "destroy = true, target = \"any\""),
        instant("Zap", "R", "destroy = false, target = \"creature\""),
        instant("Zap", "R", "destroy = true, target = \"creature\", nonblack = 1"),
        instant("Zap", "R", "destroy = true, target = \"creature\", damage = 1"),
        instant("Zap", "R", "target = \"creature\""),
        instant("Zap", "R", "destroy = true, nonblack = true"),
        instant("Zap", "R", "destroy = true, target = \"creature\", flying = true"),
        instant("Zap", "R", "destroy = 1, target = \"creature\""),
        "[[card]]\nname = \"Cub\"\ntype = 1\nmana_cost = \"1\"\n".to_string(),
        card("Wood", "Land", "0", &ability("1", "add_mana = \"G\"")),
        card("Wood", "Land", "0", &ability(tap, "add_mana = 1")),
        card(
            "Wood",
            "Land",
            "0",
            "[[card.ability]]\neffect = [{ add_mana = \"G\" }]\n",
        ),
        card("Cub", "Creature", "1G", &format!("{stats}ability = [{{ foo = 1 }}]\n")),
        card(
            "Wood",
            "Land",
            "0",
            &ability(tap, "damage = 0, target = \"any\""),
        ),
        "[[card]]\nname = 1\ntype = \"Land\"\nmana_cost = \"0\"\n".to_string(),
        "[[card]]\nname = \"Wood\"\ntype = \"Land\"\n".to_string(),
    ];
    let texts = bad_cards.into_iter().chain([
        "not TOML".to_string(),
        "card = 1\n".to_string(),
        "card = [1]\n".to_string(),
        "deck = 1\n".to_string(),
        format!("{cub}{cub}"),
    ]);
    for (number, text) in texts.enumerate() {
        let file = written_file(&format!("bad-{number}.toml"), &text);
        refused(&play(&file, "Cub=1", "Cub=1", "0", "1"));
    }
    let empty = written_file("empty.toml", "");
    refused(&play(&empty, "Cub=1", "Cub=1", "0", "1"));
}

/// CARDS-2 and CARDS-3: neither the order of the cards nor that of the colour
/// letters changes a game.
#[test]
fn the_order_of_cards_and_letters_changes_nothing() {
    let text = std::fs::read_to_string(card_file()).unwrap();
    let mut cards: Vec<&str> = text.split("[[card]]\n").skip(1).collect();
    cards.reverse();
    let text = format!("[[card]]\n{}", cards.join("\n[[card]]\n"))
        .replace("\"2RG\"", "\"2GR\"");
    let shuffled = written_file("reordered.toml", &text);
    for line in vectors("play.txt") {
        let [deck_a, deck_b, seed, games, _] = &line[..] else {
            panic!("malformed vector {line:?}");
        };
        let (seed, games) = (seed.parse().unwrap(), games.parse().unwrap());
        assert_eq!(
            winners(&shuffled, deck_a, deck_b, seed, games),
            winners(&card_file(), deck_a, deck_b, seed, games)
        );
    }
}

/// Every colour, costs of several colours, lands that make two or none, every
/// effect, and abilities of creatures and lands. There is no vector for these,
/// so only what every file must give is checked.
#[test]
fn every_kind_of_card_can_be_played() {
    let pinger = creature("Pinger", "R", 1, 2)
        + &ability("{ tap = true }", "damage = 1, target = \"any\"");
    let bomb = creature("Bomb", "1R", 2, 1)
        + &ability(
            "{ sacrifice = true }, { mana = \"1\" }",
            "damage = 2, target = \"any\"",
        );
    let mystic = creature("Mystic", "G", 1, 1) + &ability("{ tap = true }", "add_mana = \"G\"");
    let spire = land("Spire", &["R"])
        + &ability(
            "{ mana = \"2\" }, { tap = true }",
            "damage = 1, target = \"any\"",
        );
    let cards = [
        creature("Cub", "1U", 2, 2),
        creature("Cubs", "1U", 2, 2),
        creature("Shade", "2B", 3, 2),
        creature("Pair", "UB", 2, 1),
        creature("Elder", "3UUB", 6, 6),
        creature("Guard", "1W", 0, 4),
        creature("Wyrm", "WUBRG", 9, 9),
        pinger,
        bomb,
        mystic,
        spire,
        land("Island", &["U"]),
        land("Swamp", &["B"]),
        land("Delta", &["U", "B"]),
        land("Plains", &["W"]),
        land("Mountain", &["R"]),
        land("Forest", &["G"]),
        land("Twin", &["GG"]),
        land("Waste", &[]),
        instant("Bolt", "R", "damage = 3, target = \"any\""),
        instant("Growth", "G", "pump = [3, 3], target = \"creature\""),
        instant("Terror", "1B", "destroy = true, target = \"creature\", nonblack = true"),
        instant("Murder", "1BB", "destroy = true, target = \"creature\""),
        // Abilities that differ only in what they do, so that they are put in order.
        creature("Adept", "G", 1, 1)
            + &ability("{ tap = true }", "pump = [1, 1], target = \"creature\"")
            + &ability("{ tap = true }", "pump = [2, 0], target = \"creature\"")
            + &ability("{ tap = true }", "destroy = true, target = \"creature\"")
            + &ability(
                "{ tap = true }",
                "destroy = true, target = \"creature\", nonblack = false",
            )
            + &ability(
                "{ tap = true }",
                "destroy = true, target = \"creature\", nonblack = true",
            ),
        // A cost that taps twice cannot be paid.
        creature("Sleeper", "R", 1, 1)
            + &ability(
                "{ tap = true }, { tap = true }",
                "damage = 1, target = \"any\"",
            ),
        // A cost beyond every land.
        creature("Colossus", "10000", 20, 20)
            + &ability(
                "{ mana = \"10000\" }, { mana = \"10000\" }, { tap = true }",
                "damage = 1, target = \"any\"",
            ),
        card(
            "Painted",
            "Creature",
            "1",
            "power = 1\ntoughness = 1\ncolors = \"B\"\n",
        ),
    ];
    let file = written_file("kinds.toml", &cards.concat());
    let mut reversed = cards.clone();
    reversed.reverse();
    let other_order = written_file("kinds-reversed.toml", &reversed.concat());
    let decks = [
        "Cub=4,Cubs=4,Shade=4,Pair=4,Terror=4,Murder=4,Island=8,Swamp=8,Delta=6,Waste=2",
        "Elder=4,Guard=6,Wyrm=2,Cub=4,Murder=2,Island=8,Swamp=6,Plains=6,Twin=4",
        "Pinger=6,Bomb=6,Bolt=8,Spire=6,Mountain=14",
        "Mystic=8,Growth=8,Bomb=6,Forest=8,Mountain=6,Twin=4",
        "Shade=8,Bolt=6,Terror=6,Swamp=10,Mountain=10",
        "Adept=8,Sleeper=6,Colossus=4,Painted=6,Forest=8,Mountain=8",
    ];
    for deck_a in decks {
        for deck_b in decks {
            let first = winners(&file, deck_a, deck_b, 9, 40);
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
        .filter_map(|line| line.strip_prefix("name = "))
        .map(|name| name.trim_matches('"').to_string())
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
