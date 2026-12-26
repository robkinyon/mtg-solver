//! Tests that run the built program.

use assert_cmd::Command;
use proptest::prelude::*;

fn mtg(args: &[&str]) -> assert_cmd::assert::Assert {
    Command::new(env!("CARGO_BIN_EXE_mtg")).args(args).assert()
}

/// A command line is refused: status 2, the problem and the usage on standard
/// error, nothing on standard output.
fn refused(args: &[&str]) {
    let output = mtg(args).code(2).get_output().clone();
    assert!(output.stdout.is_empty(), "{args:?}");
    let message = String::from_utf8(output.stderr).unwrap();
    assert!(message.starts_with("error: "), "{args:?}: {message}");
    assert!(message.contains("Usage: mtg"), "{args:?}: {message}");
}

#[test]
fn version() {
    mtg(&["--version"]).success().stdout("mtg 0.1.0\n");
}

#[test]
fn help() {
    let output = mtg(&["--help"]).success().get_output().stdout.clone();
    assert!(String::from_utf8(output).unwrap().contains("Usage: mtg"));
}

#[test]
fn bad_command_lines() {
    for args in [
        &[][..],
        &["--bogus"],
        &["positional"],
        &["--help", "--bogus"],
        &["--version", "positional"],
        &["--help=1"],
    ] {
        refused(args);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn unknown_arguments_are_refused(word in "(--)?[a-z]{1,8}") {
        prop_assume!(word != "--help" && word != "--version");
        refused(&[&word]);
    }
}
