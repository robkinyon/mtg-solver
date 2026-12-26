//! Tests that run the built program.

mod cli;
mod play;
mod shuffle;

use assert_cmd::Command;
use std::path::PathBuf;

pub fn mtg(args: &[&str]) -> assert_cmd::assert::Assert {
    Command::new(env!("CARGO_BIN_EXE_mtg")).args(args).assert()
}

/// A command line is refused: status 2, the problem and the usage on standard
/// error, nothing on standard output.
pub fn refused(args: &[&str]) {
    let output = mtg(args).code(2).get_output().clone();
    assert!(output.stdout.is_empty(), "{args:?}");
    let message = String::from_utf8(output.stderr).unwrap();
    assert!(message.starts_with("error: "), "{args:?}: {message}");
    assert!(message.contains("Usage: mtg"), "{args:?}: {message}");
}

/// A file of test vectors. `spec/` is beside the project or inside it.
pub fn vector_file(name: &str) -> PathBuf {
    let project = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    ["spec", "../spec"]
        .iter()
        .map(|directory| project.join(directory))
        .find(|directory| directory.is_dir())
        .expect("spec/ not found")
        .join("vectors")
        .join(name)
}

/// The lines of a file of test vectors, split at `|`, comments left out.
pub fn vectors(name: &str) -> Vec<Vec<String>> {
    let text = std::fs::read_to_string(vector_file(name)).unwrap();
    text.lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| line.split('|').map(str::to_string).collect())
        .collect()
}
