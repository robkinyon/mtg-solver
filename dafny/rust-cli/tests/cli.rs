use std::process::{Command, Output};

fn cli(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dafny-cli"))
        .args(arguments)
        .output()
        .expect("run dafny-cli")
}

#[test]
fn accepts_both_help_flags() {
    for flag in ["--help", "-h"] {
        let output = cli(&[flag]);
        assert!(output.status.success());
        assert!(output.stdout.is_empty());
        let help = String::from_utf8(output.stderr).unwrap();
        for option in [
            "--mountain",
            "--lightning-bolt",
            "--mox-ruby",
            "--black-lotus",
            "--jackal-pup",
            "--lookahead",
        ] {
            assert!(help.contains(option), "missing {option} in {help}");
        }
        assert!(help.contains("Omitted card counts default to 0."));
    }
}

#[test]
fn rejects_invalid_arguments_and_overflow() {
    let maximum = usize::MAX.to_string();
    let cases: &[(&[&str], &str)] = &[
        (&["--unknown"], "Unknown option '--unknown'."),
        (
            &["--mountain", "1", "--mountain", "2"],
            "was specified more than once",
        ),
        (&["--mountain"], "requires a count"),
        (&["--mountain", "-1"], "must be a non-negative integer"),
        (
            &["--mountain", &maximum, "--mox-ruby", "1"],
            "The deck size is too large.",
        ),
    ];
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
    let output = cli(&["--black-lotus", "3", "--lightning-bolt", "7"]);
    assert!(output.status.success());
    assert!(output.stderr.is_empty());
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report.contains("--mountain: 0"));
    assert!(report.contains("--mox-ruby: 0"));
    assert!(report.contains("Complete deals processed: 720"));
    let turns: Vec<_> = report.lines().filter(|line| line.starts_with("Turn ")).collect();
    assert_eq!(turns, ["Turn 4: 100.00%"]);
    assert!(report.lines().any(|line| line == "Exhausted: 0.00%"));
}

#[test]
fn reports_exhaustion_for_the_empty_deck() {
    let output = cli(&[]);
    assert!(output.status.success());
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report
        .lines()
        .any(|line| line == "Complete deals processed: 1"));
    assert!(report.lines().any(|line| line == "Exhausted: 100.00%"));
    assert!(!report.lines().any(|line| line.starts_with("Turn ")));
}

#[test]
fn lookahead_finds_turn_three_creature_kills() {
    for (lookahead, expected) in [("0", None), ("1", None), ("2", Some("Turn 3: 58.33%"))] {
        let output = cli(&[
            "--black-lotus",
            "2",
            "--lookahead",
            lookahead,
            "--jackal-pup",
            "7",
        ]);
        assert!(output.status.success());
        assert!(output.stderr.is_empty());
        let report = String::from_utf8(output.stdout).unwrap();
        assert_eq!(report.lines().find(|line| line.starts_with("Turn 3:")), expected);
    }
}
