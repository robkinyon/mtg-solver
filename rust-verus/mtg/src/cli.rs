//! Reading the command line and printing. Verus does not check this module.

use clap::error::ErrorKind;
use clap::{ArgAction, CommandFactory, Parser};

/// Estimate Magic: The Gathering matchups by playing sampled games.
#[derive(Parser)]
#[command(name = "mtg", version, disable_help_flag = true, disable_version_flag = true)]
struct Cli {
    // Plain flags, not clap's own, so that a bad argument beside them still fails.
    /// Print help.
    #[arg(long, action = ArgAction::SetTrue)]
    help: bool,
    /// Print the version.
    #[arg(long, action = ArgAction::SetTrue)]
    version: bool,
}

pub fn main() {
    let cli = Cli::parse();
    let mut command = Cli::command();
    if cli.help {
        print!("{}", command.render_help());
    } else if cli.version {
        print!("{}", command.render_version());
    } else {
        command
            .error(ErrorKind::MissingRequiredArgument, "no arguments given")
            .exit();
    }
}
