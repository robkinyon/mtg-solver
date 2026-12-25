use std::process::{Command, Output};

#[allow(dead_code)]
#[path = "../src/card_catalog.rs"]
mod card_catalog;

#[test]
fn parallel_map_preserves_exact_transitions() {
    use dafny_generated::{
        CardCatalog, Combinatorics, GoldfishGame, Mana, ParallelMap,
        TurnEngine::{self, GameState, PlayPhase},
    };
    use dafny_runtime::{DafnyInt, Sequence};
    use std::sync::Arc;
    let cards = CardCatalog::_default::BuildCatalog(&card_catalog::load_definitions(None).unwrap());
    let counts = |values: [usize; 8]| {
        let mut values: Vec<_> = values.into_iter().map(DafnyInt::from).collect();
        values.resize(cards.cardinality_usize(), DafnyInt::from(0_usize));
        Sequence::from_array_owned(values)
    };
    let remaining = counts([2, 1, 1, 0, 2, 1, 1, 1]);
    let hand = counts([1, 1, 0, 1, 2, 1, 1, 1]);
    let permanents = counts([2, 0, 0, 0, 1, 0, 0, 0]);
    let rules = Arc::new(GoldfishGame::Rules::Rules {
        cards,
        strategy: TurnEngine::_default::DefaultStrategy(),
        lookahead: DafnyInt::from(2_usize),
        lastTurn: DafnyInt::from(20_usize),
        deck: Sequence::from_array_owned(Vec::new()),
        factorials: Combinatorics::_default::Factorials(&DafnyInt::from(9_usize)),
    });
    let inputs = Sequence::from_array_owned(
        [20_usize, 9, 0, 4]
            .into_iter()
            .map(|life| {
                Arc::new(GoldfishGame::State::State {
                    game: Arc::new(GameState::GameState {
                        hand: hand.clone(),
                        permanents: permanents.clone(),
                        mana: Mana::_default::EmptyMana(),
                        life: DafnyInt::from(life),
                        turn: DafnyInt::from(1_usize),
                        landPlaysThisTurn: DafnyInt::from(0_usize),
                        phase: Arc::new(PlayPhase::SpellPhase {}),
                        sources: Sequence::from_array_owned(Vec::new()),
                        budget: DafnyInt::from(0_usize),
                        owed: DafnyInt::from(0_usize),
                        milling: DafnyInt::from(0_usize),
                        seen: Sequence::from_array_owned(Vec::new()),
                        regrowths: DafnyInt::from(0_usize),
                    }),
                    remaining: remaining.clone(),
                })
            })
            .collect(),
    );
    let expand: Arc<dyn Fn(&Arc<GoldfishGame::State>) -> _ + Send + Sync> =
        Arc::new(move |state| GoldfishGame::_default::Expand(&rules, state));
    let expected =
        Sequence::from_array_owned(inputs.to_array().iter().map(|s| expand(s)).collect());
    assert_eq!(ParallelMap::_default::Map(&expand, &inputs), expected);
}

fn cli(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dafny-cli"))
        .args(arguments)
        .output()
        .expect("run dafny-cli")
}

// The options naming each deck file for the command in `arguments`.
fn named_decks(arguments: &[&str], files: &[std::path::PathBuf]) -> Vec<std::ffi::OsString> {
    let flags: &[&str] = match arguments.first() {
        Some(&"match") => &["--deck-a", "--deck-b"],
        Some(&"montecarlo") if files.len() > 1 => &["--deck-a", "--deck-b", "--compare-deck"],
        _ => &["--deck"],
    };
    flags
        .iter()
        .zip(files)
        .flat_map(|(flag, file)| [flag.into(), file.into()])
        .collect()
}

// Use real decklists for the CLI integration tests and remove them after each invocation.
fn cli_decks(arguments: &[&str], decks: &[&str]) -> Output {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let path = std::env::temp_dir().join(format!(
        "mtg-decks-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir(&path).unwrap();
    let files: Vec<_> = decks
        .iter()
        .enumerate()
        .map(|(index, deck)| {
            let file = path.join(format!("deck-{index}.txt"));
            std::fs::write(&file, deck).unwrap();
            file
        })
        .collect();
    let output = Command::new(env!("CARGO_BIN_EXE_dafny-cli"))
        .args(arguments)
        .args(named_decks(arguments, &files))
        .output()
        .unwrap();
    std::fs::remove_dir_all(path).unwrap();
    output
}

#[test]
fn accepts_both_help_flags() {
    for flag in ["--help", "-h"] {
        let output = cli(&[flag]);
        assert!(output.status.success());
        assert!(output.stdout.is_empty());
        let help = String::from_utf8(output.stderr).unwrap();
        for option in ["--deck FILE", "--lookahead", "--progress"] {
            assert!(help.contains(option), "missing {option} in {help}");
        }
    }
}

#[test]
fn match_reports_both_seatings_and_average() {
    // A card listed with no copies stays out of the game.
    let output = cli_decks(&["match"], &["8 Mountain\n0 Forest\n", "8 Mountain\n"]);
    assert!(output.status.success());
    assert!(output.stderr.is_empty());
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        concat!(
            "Complete deal pairs per seating: 64\n",
            "A on the play: A 100.00%, B 0.00%\n",
            "B on the play: A 0.00%, B 100.00%\n",
            "Average: A 50.00%, B 50.00%\n",
        ),
    );
}

#[test]
fn match_progress_goes_to_stderr() {
    let output = cli_decks(&["match", "--progress"], &["8 Mountain\n", "8 Mountain\n"]);
    assert!(output.status.success());
    let progress = String::from_utf8(output.stderr).unwrap();
    assert!(progress.contains("A on the play, turn 1, 0/1 states"));
    assert!(progress.contains("ETA unknown"));
    assert!(progress.contains("1/1 states, 100.00% of weighted deals"));
    assert!(progress.contains("ETA ~0s"));
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report.contains("Average: A 50.00%, B 50.00%"));
    assert!(!report.contains("ETA"));
}

#[test]
fn goldfish_progress_goes_to_stderr() {
    let output = cli_decks(&["--progress"], &["8 Mountain\n"]);
    assert!(output.status.success());
    let progress = String::from_utf8(output.stderr).unwrap();
    assert!(progress.contains("Goldfish progress: turn 1, 0/1 states"));
    assert!(progress.contains("ETA unknown"));
    assert!(progress.contains("1/1 states, 100.00% of weighted deals"));
    assert!(progress.contains("ETA ~0s"));
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report.contains("Exhausted: 100.00%"));
    assert!(!report.contains("ETA"));
}

#[test]
fn rejects_invalid_arguments_and_overflow() {
    let cases: &[(&[&str], &str)] = &[
        (&["--deck", "deck.txt", "--mountain", "1"], "Unknown option"),
        (&["match", "deck.txt"], "use --deck-a and --deck-b."),
        (&["match", "--deck-a", "deck.txt"], "--deck-b is required."),
        (&[], "--deck is required."),
        (
            &["--progress", "--progress"],
            "was specified more than once",
        ),
        (&["--unknown"], "Unknown option '--unknown'."),
        (&["--lookahead"], "requires a count"),
        (&["--lookahead", "-1"], "must be a non-negative integer"),
    ];
    let maximum = format!("{} Mountain\n1 Mox Ruby\n", usize::MAX);
    let output = cli_decks(&[], &[&maximum]);
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("The deck size is too large."));
    for (arguments, diagnostic) in cases {
        let output = cli(arguments);
        assert_eq!(output.status.code(), Some(2), "{arguments:?}");
        assert!(output.stdout.is_empty());
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(error.contains(diagnostic), "{arguments:?}: {error}");
    }
}

#[test]
fn reports_wins_and_omitted_card_counts() {
    let output = cli_decks(&[], &["3 Black Lotus\n7 Lightning Bolt\n"]);
    assert!(output.status.success());
    assert!(output.stderr.is_empty());
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(!report.contains("Mountain:"));
    assert!(!report.contains("Mox Ruby:"));
    assert!(report.contains("Complete deals processed: 7.20e+2"));
    let turns: Vec<_> = report
        .lines()
        .filter(|line| line.starts_with("Turn "))
        .collect();
    assert_eq!(turns, ["Turn 4: 100.00%"]);
    assert!(report.lines().any(|line| line == "Exhausted: 0.00%"));
}

#[test]
fn reports_exhaustion_for_the_empty_deck() {
    let output = cli_decks(&[], &[""]);
    assert!(output.status.success());
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report
        .lines()
        .any(|line| line == "Complete deals processed: 1.00e+0"));
    assert!(report.lines().any(|line| line == "Exhausted: 100.00%"));
    assert!(!report.lines().any(|line| line.starts_with("Turn ")));
}

#[test]
fn lookahead_finds_turn_three_creature_kills() {
    for (lookahead, expected) in [
        ("0", None),
        ("1", Some("Turn 3: 58.33%")),
        ("2", Some("Turn 3: 58.33%")),
    ] {
        let output = cli_decks(
            &["--lookahead", lookahead],
            &["2 Black Lotus\n7 Jackal Pup\n"],
        );
        assert!(output.status.success());
        assert!(output.stderr.is_empty());
        let report = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            report.lines().find(|line| line.starts_with("Turn 3:")),
            expected
        );
    }
}

/// Run a command that must succeed quietly and return its report.
fn report(arguments: &[&str], decks: &[&str]) -> String {
    let output = cli_decks(arguments, decks);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "{arguments:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn subcommands_explain_their_usage() {
    for (arguments, usage) in [
        (["match", "--help"], "--deck-a FILE --deck-b FILE"),
        (["match", "-h"], "--deck-a FILE --deck-b FILE"),
        (
            ["montecarlo", "--help"],
            "--errorbar POINTS --confidence PERCENT",
        ),
        (["montecarlo", "-h"], "Usage: dafny-cli montecarlo"),
        (
            ["decklist", "--help"],
            "Usage: dafny-cli decklist --deck FILE",
        ),
        (["decklist", "-h"], "Usage: dafny-cli decklist --deck FILE"),
    ] {
        let output = cli(&arguments);
        assert!(output.status.success() && output.stdout.is_empty());
        assert!(String::from_utf8_lossy(&output.stderr).contains(usage));
    }
}

#[test]
fn decklist_normalizes_names_and_merges_counts() {
    let normalized = report(
        &["decklist"],
        &["\u{feff}Deck\n\n2  jackal   PUP (TMP) 183\n1 Mountain\n0 Forest\n3 Mountain\nSideboard\n15 Mountain\n"],
    );
    let mut lines: Vec<_> = normalized.lines().collect();
    lines.sort_unstable();
    assert_eq!(lines, ["2 Jackal Pup", "4 Mountain"]);
}

#[test]
fn exact_counts_agree_with_the_reference_solvers() {
    let pups = "4 Mountain\n4 Jackal Pup\n";
    let goldfish = report(&["--json", "--check-reference"], &[pups]);
    assert_eq!(goldfish, report(&["--json"], &[pups]));
    // deals, then one count per turn, then exhaustion.
    let counts: Vec<u64> = goldfish
        .split('"')
        .filter_map(|field| field.parse().ok())
        .collect();
    assert_eq!(counts[0], counts[1..].iter().sum::<u64>(), "{goldfish}");

    let options = ["match", "--lookahead", "0", "--check-reference"];
    let json = report(&[&options[..], &["--json"]].concat(), &[pups, pups]);
    // deals per seating, then each seating's wins for A and B.
    let counts: Vec<u64> = json
        .split('"')
        .filter_map(|field| field.parse().ok())
        .collect();
    assert_eq!(counts.len(), 5, "{json}");
    assert_eq!(counts[1] + counts[2], counts[0]);
    assert_eq!(counts[3] + counts[4], counts[0]);
    assert!(report(&options, &[pups, pups])
        .starts_with(&format!("Complete deal pairs per seating: {}\n", counts[0])));
    let strategy = concat!(env!("CARGO_MANIFEST_DIR"), "/../strategies/aggro.toml");
    assert_eq!(
        report(&["--strategy", strategy], &[pups]),
        report(&[], &[pups])
    );
}

// Run a small deck, or a match between two, with enough distinct states to
// exceed a tiny budget and few enough to check against the reference.
fn budgeted(match_mode: bool, options: &[&str], environment: &str) -> Output {
    let decks = std::env::temp_dir().join(format!(
        "mtg-budget-{}-{match_mode}-{environment}-{}.txt",
        std::process::id(),
        options.join("_")
    ));
    let cards = if match_mode {
        "5 Mountain\n4 Jackal Pup\n"
    } else {
        "4 Mountain\n3 Jackal Pup\n3 Mogg Fanatic\n"
    };
    std::fs::write(&decks, cards).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_dafny-cli"));
    if match_mode {
        command.arg("match");
    }
    command.args(["--lookahead", "0"]).args(options);
    if match_mode {
        command
            .arg("--deck-a")
            .arg(&decks)
            .arg("--deck-b")
            .arg(&decks);
    } else {
        command.arg("--deck").arg(&decks);
    }
    let output = command.env("MTG_MAX_STATES", environment).output().unwrap();
    std::fs::remove_file(decks).unwrap();
    output
}

fn stdout(output: Output) -> String {
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn budgeted_reports_are_ranges_around_the_reference() {
    for (match_mode, budget, parts) in [
        (false, "2", ["Turn 4: ", "Exhausted: ", "Unknown: "]),
        (
            true,
            "4",
            ["A on the play: A ", "Average: A ", ", unknown "],
        ),
    ] {
        let text = stdout(budgeted(
            match_mode,
            &["--max-states", budget, "--check-reference"],
            "",
        ));
        let header = format!("State budget: {budget} per layer");
        for part in parts.iter().chain(&[header.as_str(), " to "]) {
            assert!(text.contains(part), "missing {part} in {text}");
        }
        let json = stdout(budgeted(
            match_mode,
            &["--max-states", budget, "--json"],
            "",
        ));
        assert!(json.contains("\"unknown\":"), "{json}");
        assert_eq!(stdout(budgeted(match_mode, &[], budget)), text);
        // The option overrides the environment, and zero means unlimited.
        let exact = stdout(budgeted(
            match_mode,
            &["--max-states", "0", "--json", "--check-reference"],
            budget,
        ));
        assert!(!exact.contains("unknown"), "{exact}");
        let report = stdout(budgeted(match_mode, &["--check-reference"], ""));
        assert!(!report.contains("budget"), "{report}");
    }
}

#[test]
fn usage_names_the_budget_option() {
    for match_mode in [false, true] {
        let output = budgeted(match_mode, &["--help"], "");
        let usage = String::from_utf8(output.stderr).unwrap();
        assert!(usage.contains("--max-states"), "{usage}");
    }
}

#[test]
fn rejects_invalid_budgets() {
    for (options, environment, message) in [
        (&["--max-states", "many"][..], "", "--max-states"),
        (
            &["--max-states", "1", "--max-states", "2"][..],
            "",
            "more than once",
        ),
        (&["--max-states", ""][..], "", "requires a count"),
        (&[][..], "-1", "MTG_MAX_STATES"),
    ] {
        let output = budgeted(false, options, environment);
        assert_eq!(output.status.code(), Some(2));
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(error.contains(message), "{error}");
    }
}

// A seed reproduces the report whatever the CPU count and catalog row order, and
// the intervals hold the exact rates.
#[test]
fn sampled_report_depends_only_on_the_seed() {
    let decks = [
        "3 Black Lotus\n9 Jackal Pup\n",
        "3 Black Lotus\n9 Lightning Bolt\n",
    ];
    let sampled = [
        "montecarlo",
        "--errorbar",
        "10",
        "--confidence",
        "95",
        "--seed",
        "4",
        "--progress",
        "--lookahead",
        "0",
    ];
    let first = cli_decks(&sampled, &decks);
    assert!(first.status.success());
    let log = String::from_utf8(first.stderr).unwrap();
    assert!(log.contains("Estimated time: ") && log.contains("games, 0s left\n"));
    let report = String::from_utf8(first.stdout).unwrap();
    assert!(
        report.starts_with("Sampled games per seating: "),
        "{report}"
    );

    let path = std::env::temp_dir().join(format!("mtg-catalog-{}.tsv", std::process::id()));
    let catalog =
        std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../cards.tsv")).unwrap();
    let mut rows: Vec<_> = catalog.trim_end().lines().collect();
    rows[1..].reverse();
    std::fs::write(&path, rows.join("\n") + "\n").unwrap();
    let files: Vec<_> = decks
        .iter()
        .enumerate()
        .map(|(index, deck)| {
            let file = path.with_extension(format!("{index}.txt"));
            std::fs::write(&file, deck).unwrap();
            file
        })
        .collect();
    let reordered = Command::new("taskset")
        .args(["--cpu-list", &first_cpu(), env!("CARGO_BIN_EXE_dafny-cli")])
        .args(sampled)
        .args(named_decks(&sampled, &files))
        .env("MTG_CARD_CATALOG", &path)
        .output()
        .unwrap();
    assert_eq!(String::from_utf8(reordered.stdout).unwrap(), report);
    files
        .into_iter()
        .chain([path])
        .for_each(|file| std::fs::remove_file(file).unwrap());

    let json = |arguments: &[&str]| {
        let output = cli_decks(arguments, &decks);
        assert!(output.status.success());
        String::from_utf8(output.stdout).unwrap()
    };
    let exact = json(&["match", "--json", "--lookahead", "0"]);
    let estimate = json(&[&sampled[..], &["--json"]].concat());
    // The first number after each label, in either report.
    let numbers = |text: &str, label: &str, count: usize| -> Vec<f64> {
        text.split(label)
            .nth(1)
            .unwrap()
            .split(|c: char| !c.is_ascii_digit() && c != '.')
            .filter(|part| !part.is_empty() && *part != ".")
            .take(count)
            .map(|part| part.parse().unwrap())
            .collect()
    };
    let total = numbers(&exact, "\"deals_per_seating\"", 1)[0];
    for seating in ["\"a_on_play\"", "\"b_on_play\""] {
        let start = estimate.split(seating).nth(1).unwrap();
        let limits = numbers(start, "\"a_interval\"", 2);
        let part = exact.split(seating).nth(1).unwrap();
        let rate = 100.0 * numbers(part, "\"a_wins\"", 1)[0] / total;
        assert!((limits[0]..=limits[1]).contains(&rate), "{rate} {limits:?}");
    }
}

// The lowest CPU this process may use.
fn first_cpu() -> String {
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let list = status.split("Cpus_allowed_list:").nth(1).unwrap().trim();
    list.split(|c: char| !c.is_ascii_digit())
        .next()
        .unwrap()
        .to_owned()
}

#[test]
fn rejects_sampling_where_it_does_not_apply() {
    for (arguments, diagnostic) in [
        (
            &["--errorbar", "1", "--deck", "Cargo.toml"][..],
            "Unknown option '--errorbar'",
        ),
        (
            &["match", "--monte-carlo", "1"],
            "Unknown option '--monte-carlo'",
        ),
        (
            &["match", "--confidence", "9"],
            "Unknown option '--confidence'",
        ),
        (
            &["montecarlo", "--seed", "1", "--seed", "2"],
            "--seed requires one value",
        ),
        (
            &["montecarlo", "--errorbar"],
            "--errorbar requires one value",
        ),
        (
            &["montecarlo", "a", "b"],
            "Unexpected argument 'a'. Name deck and strategy files with options",
        ),
    ] {
        let output = cli(arguments);
        assert_eq!(output.status.code(), Some(2), "{arguments:?}");
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(error.contains(diagnostic), "{arguments:?}: {error}");
    }
}

// In a mirror match, moving one player's strategy to the other seat swaps the results.
#[test]
fn each_seat_takes_its_own_strategy() {
    let passive = std::env::temp_dir().join(format!("mtg-passive-{}.toml", std::process::id()));
    std::fs::write(&passive, "block = \"never\"").unwrap();
    let deck = "4 Mountain\n12 Jackal Pup\n";
    let average = |option| {
        let options = [
            "match",
            "--lookahead",
            "0",
            option,
            passive.to_str().unwrap(),
        ];
        let output = cli_decks(&options, &[deck, deck]);
        assert!(output.status.success());
        let report = String::from_utf8(output.stdout).unwrap();
        let last = report.lines().last().unwrap().replace(',', "");
        let fields: Vec<_> = last.split(' ').map(str::to_owned).collect();
        (fields[2].clone(), fields[4].clone())
    };
    let (a, b) = (average("--strategy-a"), average("--strategy-b"));
    assert_eq!(a, (b.1.clone(), b.0.clone()));
    assert_ne!(a.0, a.1);
    std::fs::remove_file(passive).unwrap();
}

#[test]
fn mill_cannot_mix_with_graveyard_returns() {
    let path = std::env::temp_dir().join(format!("mtg-mill-{}.txt", std::process::id()));
    std::fs::write(&path, "1 Test Grinder\n1 Test Revenant\n").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_dafny-cli"))
        .args(["--deck", path.to_str().unwrap()])
        .env(
            "MTG_CARD_CATALOG",
            concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../tests/fixtures/catalogs/abilities.tsv"
            ),
        )
        .output()
        .unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("cannot mix milling"));
}

// A sampled run logs its plan, so only its success is required.
fn estimate(arguments: &[&str], decks: &[&str]) -> String {
    let output = cli_decks(arguments, decks);
    assert!(output.status.success(), "{arguments:?}");
    String::from_utf8(output.stdout).unwrap()
}

// Sampled reports are deterministic for a seed, and catalog row order is covered
// by the Go tests and the end-to-end fixtures.
#[test]
fn samples_one_deck() {
    let pups = "4 Mountain\n8 Jackal Pup\n";
    let goldfish = [
        "montecarlo",
        "--errorbar",
        "3",
        "--confidence",
        "99",
        "--seed",
        "5",
        "--lookahead",
        "0",
    ];
    let text = estimate(&goldfish, &[pups]);
    assert!(text.starts_with("Sampled games: "), "{text}");
    assert!(
        text.contains("\nExhausted: ") && text.contains("\nTurns not listed: "),
        "{text}"
    );
    let json = estimate(&[&goldfish[..], &["--json"]].concat(), &[pups]);
    assert!(json.contains("\"turn_intervals\":[[0,0],"), "{json}");
}

#[test]
fn compares_two_arrangements() {
    let decks = [
        "3 Black Lotus\n9 Jackal Pup\n",
        "3 Black Lotus\n9 Lightning Bolt\n",
        "3 Black Lotus\n8 Jackal Pup\n1 Lightning Bolt\n",
    ];
    let compared = [
        "montecarlo",
        "--errorbar",
        "15",
        "--confidence",
        "99",
        "--seed",
        "6",
        "--lookahead",
        "0",
    ];
    let text = estimate(&compared, &decks);
    assert!(text.contains("\nAverage: original "), "{text}");
    assert!(text.ends_with(" times as many.\n"), "{text}");
    let json = estimate(&[&compared[..], &["--json"]].concat(), &decks);
    assert!(json.contains("\"only_variant_wins\":"), "{json}");

    // Only the strategy changes, and only to what it already was.
    let strategy = concat!(env!("CARGO_MANIFEST_DIR"), "/../strategies/aggro.toml");
    let same = estimate(
        &[&compared[..], &["--json", "--compare-strategy", strategy]].concat(),
        &decks[..2],
    );
    assert!(
        same.contains("\"only_variant_wins\":\"0\",\"only_original_wins\":\"0\""),
        "{same}"
    );
}

// Splitting every stage of a run into ranges, merged in any order, reports
// exactly what one run does.
#[test]
fn merged_shards_report_what_one_run_does() {
    let lotus_pups = "3 Black Lotus\n9 Jackal Pup\n";
    let lotus_bolts = "3 Black Lotus\n9 Lightning Bolt\n";
    let other = "3 Black Lotus\n5 Jackal Pup\n4 Mogg Flunkies\n";
    let settings = [
        "montecarlo",
        "--errorbar",
        "20",
        "--confidence",
        "95",
        "--seed",
        "11",
        "--lookahead",
        "0",
    ];
    let directory = std::env::temp_dir().join(format!("mtg-shards-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    for decks in [
        &[lotus_pups][..],
        &[lotus_pups, lotus_bolts],
        &[lotus_pups, lotus_bolts, other],
    ] {
        let run = |extra: &[&str]| estimate(&[&settings[..], extra].concat(), decks);
        let want = run(&[]);
        let mut files: Vec<String> = Vec::new();
        loop {
            let merged: Vec<&str> = files
                .iter()
                .flat_map(|file| ["--merge", file.as_str()])
                .collect();
            let plan = run(&[&merged[..], &["--plan"]].concat());
            let Some(line) = plan.lines().next() else {
                assert_eq!(run(&merged), want);
                break;
            };
            let numbers: Vec<usize> = line
                .split(' ')
                .filter_map(|word| word.parse().ok())
                .collect();
            let (from, games) = (numbers[0], numbers[1]);
            // The later part first.
            for (from, games) in [(from + games / 3, games - games / 3), (from, games / 3)] {
                let text = run(&[
                    "--from-game",
                    &from.to_string(),
                    "--games",
                    &games.to_string(),
                ]);
                let file = directory.join(format!("{}-{from}", decks.len()));
                std::fs::write(&file, text).unwrap();
                files.push(file.to_str().unwrap().to_owned());
            }
        }
    }
    for (extra, diagnostic) in [
        (&["--games", "1"][..], "go together"),
        (
            &["--from-game", "0", "--games", "1", "--plan"],
            "neither --plan nor --merge",
        ),
        (&["--from-game", "0", "--games", "0"], "must give games"),
        (&["--from-game", "0", "--games", "4000000"], "cross the end"),
        (&["--merge", "absent.shard"], "absent.shard"),
    ] {
        let output = cli_decks(&[&settings[..], extra].concat(), &[lotus_pups]);
        let error = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(error.contains(diagnostic), "{extra:?}: {error}");
    }
    let part = estimate(
        &[&settings[..], &["--from-game", "0", "--games", "1"]].concat(),
        &[lotus_pups],
    );
    let file = directory.join("part");
    std::fs::write(&file, part).unwrap();
    let merge = ["--merge", file.to_str().unwrap()];
    for (extra, diagnostic) in [
        (&merge[..], "are missing from the merged files"),
        (&[merge, merge].concat()[..], "overlaps"),
    ] {
        let output = cli_decks(&[&settings[..], extra].concat(), &[lotus_pups]);
        let error = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(error.contains(diagnostic), "{extra:?}: {error}");
    }
    let unseeded = cli_decks(&[&settings[..5], &["--plan"]].concat(), &[lotus_pups]);
    assert!(String::from_utf8_lossy(&unseeded.stderr).contains("require --seed"));
    std::fs::remove_dir_all(directory).unwrap();
}

// A best of three reports all four seatings and the match, and refuses a
// sideboarded deck that its deck and sideboard cannot make.
#[test]
fn samples_a_sideboarded_match() {
    let decks = [
        "3 Black Lotus\n9 Jackal Pup\nSideboard\n1 Lightning Bolt\n14 Mountain\n",
        "3 Black Lotus\n9 Lightning Bolt\n",
    ];
    let file = |name: &str, contents: &str| {
        let path = std::env::temp_dir().join(format!("mtg-boarded-{}-{name}", std::process::id()));
        std::fs::write(&path, contents).unwrap();
        path.to_str().unwrap().to_owned()
    };
    let boarded = file("boarded", "3 Black Lotus\n8 Jackal Pup\n1 Lightning Bolt\n");
    let passive = file("passive", "block = \"never\"");
    let settings = [
        "montecarlo",
        "--best-of",
        "3",
        "--errorbar",
        "20",
        "--confidence",
        "95",
        "--seed",
        "2",
        "--lookahead",
        "0",
    ];
    let sideboarded = [
        &settings[..],
        &[
            "--sideboarded-deck-a",
            &boarded,
            "--sideboarded-strategy-b",
            &passive,
        ],
    ]
    .concat();
    let text = estimate(&sideboarded, &decks);
    assert!(text.contains("\nSideboarded, B on the play: A "), "{text}");
    assert!(text.contains("\nBest of 3: A "), "{text}");
    let json = estimate(&[&sideboarded[..], &["--json"]].concat(), &decks);
    assert!(json.contains("\"match\":{\"a_interval\":["), "{json}");
    for games in ["5", "7", "9"] {
        let mut longer = settings;
        longer[2] = games;
        let text = estimate(&longer, &decks);
        assert!(text.contains(&format!("\nBest of {games}: A ")), "{text}");
    }
    let extra = file("extra", "3 Black Lotus\n9 Lightning Bolt\n");
    let larger = file("larger", "3 Black Lotus\n9 Jackal Pup\n1 Lightning Bolt\n");
    let short = file("short", "12 Mountain\nSideboard\n14 Mountain\n");
    for (arguments, diagnostic) in [
        (
            [&settings[..], &["--sideboarded-deck-a", &larger]].concat(),
            "one for one",
        ),
        (
            [&settings[..], &["--sideboarded-deck-a", &short]].concat(),
            "a sideboard of 14 cards",
        ),
        (
            [&settings[..], &["--sideboarded-deck-a", &extra]].concat(),
            "copies of \"Lightning Bolt\"",
        ),
        (
            [&settings[..], &["--compare-strategy", passive.as_str()]].concat(),
            "does not combine",
        ),
        (
            [
                &["montecarlo"][..],
                &settings[3..],
                &["--sideboarded-deck-b", &extra],
            ]
            .concat(),
            "requires --best-of",
        ),
        (
            [&["montecarlo", "--best-of", "2"][..], &settings[3..]].concat(),
            "must be 3, 5, 7 or 9",
        ),
    ] {
        let output = cli_decks(&arguments, &decks);
        let error = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(error.contains(diagnostic), "{arguments:?}: {error}");
    }
    [boarded, passive, extra, larger, short]
        .into_iter()
        .for_each(|path| std::fs::remove_file(path).unwrap());
}

// MTG_MAX_RAM is what resource_limits.py sets for --max-ram.
fn limited(limit: &str, arguments: &[&str]) -> Output {
    let deck = std::env::temp_dir().join(format!("mtg-limit-{}-{limit}.txt", std::process::id()));
    std::fs::write(&deck, "20 Mountain\n40 Lightning Bolt\n").unwrap();
    let flags: &[&str] = if arguments.contains(&"--deck") {
        &[]
    } else {
        &["--deck"]
    };
    let mut command = Command::new(env!("CARGO_BIN_EXE_dafny-cli"));
    command
        .args(arguments)
        .args(flags)
        .args([&deck])
        .env("MTG_MAX_RAM", limit)
        .env_remove("MTG_MAX_STATES");
    let output = command.output().unwrap();
    std::fs::remove_file(deck).unwrap();
    output
}

#[test]
fn memory_limits_end_in_a_report_or_a_message() {
    // Too little to start.
    let output = limited("1048576", &[]);
    assert_eq!(output.status.code(), Some(3));
    assert!(output.stdout.is_empty());
    let message = String::from_utf8(output.stderr).unwrap();
    assert!(
        message.contains("Raise --max-ram to about 64 MiB"),
        "{message}"
    );

    // Enough to finish, with or without a state budget of the caller's own.
    let plenty = stdout(limited("0", &[]));
    assert_eq!(stdout(limited("67108864", &[])), plenty);
    assert_eq!(stdout(limited("67108864", &["--max-states", "0"])), plenty);

    let output = limited("lots", &[]);
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8(output.stderr)
        .unwrap()
        .contains("MTG_MAX_RAM"));
}
