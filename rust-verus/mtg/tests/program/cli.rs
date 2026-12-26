//! The options every command line has.

use crate::{mtg, refused};
use proptest::prelude::*;

#[test]
fn version() {
    mtg(&["--version"]).success().stdout("mtg 0.1.0\n");
}

#[test]
fn help() {
    for (args, usage) in [
        (&["--help"][..], "Usage: mtg"),
        (&["shuffle", "--help"], "Usage: mtg shuffle"),
        (&["play", "--help"], "Usage: mtg play"),
    ] {
        let output = mtg(args).success().get_output().stdout.clone();
        assert!(String::from_utf8(output).unwrap().contains(usage));
    }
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
        &["help"],
    ] {
        refused(args);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn unknown_arguments_are_refused(word in "(--)?[a-z]{1,8}") {
        prop_assume!(!["--help", "--version", "shuffle", "play"].contains(&word.as_str()));
        refused(&[&word]);
    }
}
