//! Reading the command line and printing. Verus does not check this module.

use crate::deck;
use clap::error::ErrorKind;
use clap::{ArgAction, Args, CommandFactory, FromArgMatches, Parser, Subcommand};

/// The most cards a deck may hold.
const MOST_CARDS: u64 = 10_000;

/// Estimate Magic: The Gathering matchups by playing sampled games.
#[derive(Parser)]
#[command(name = "mtg", version, disable_help_flag = true, disable_version_flag = true)]
struct Cli {
    // Plain flags, not clap's own, so that a bad argument beside them still fails.
    /// Print help.
    #[arg(long, global = true, action = ArgAction::SetTrue)]
    help: bool,
    /// Print the version.
    #[arg(long, action = ArgAction::SetTrue)]
    version: bool,
    #[command(subcommand)]
    subcommand: Option<Command>,
}

#[derive(Subcommand)]
enum Command {
    /// Shuffle a deck and print its cards in order.
    Shuffle(Shuffle),
}

// Options are required unless help is asked for, so `run` may expect them. Their
// values are read by `run`, and a missing one is read as empty, since clap leaves
// the usage out of its own errors about values.
#[derive(Args)]
struct Shuffle {
    /// How many copies the deck holds of card 0, card 1 and so on.
    #[arg(long, value_name = "COUNTS", required_unless_present = "help")]
    #[arg(num_args = 0..=1, default_missing_value = "")]
    cards: Option<String>,
    #[arg(long, required_unless_present = "help")]
    #[arg(num_args = 0..=1, default_missing_value = "")]
    seed: Option<String>,
    #[arg(long, required_unless_present = "help")]
    #[arg(num_args = 0..=1, default_missing_value = "")]
    stream: Option<String>,
}

/// A decimal number: digits only.
fn number(text: &str) -> Result<u64, String> {
    Some(text)
        .filter(|text| text.bytes().all(|byte| byte.is_ascii_digit()))
        .and_then(|text| text.parse().ok())
        .ok_or_else(|| format!("'{text}' is not a decimal number under 2^64"))
}

/// Each card with its count, in card order.
fn counts(text: &str) -> Result<Vec<(usize, usize)>, String> {
    let mut total = 0;
    let mut counts = Vec::new();
    for (card, entry) in text.split(',').enumerate() {
        let count = number(entry)?;
        if count > MOST_CARDS - total {
            return Err(format!("more than {MOST_CARDS} cards"));
        }
        total += count;
        counts.push((card, count as usize));
    }
    Ok(counts)
}

/// What the command line asked for, or what is wrong with one of its values.
fn run(command: Command) -> Result<(), String> {
    match command {
        Command::Shuffle(options) => {
            let mut cards = deck::list(&counts(&options.cards.expect("required"))?);
            let seed = number(&options.seed.expect("required"))?;
            let stream = number(&options.stream.expect("required"))?;
            seeded_shuffle::shuffle(&mut cards, seed, stream);
            let cards: Vec<String> = cards.iter().map(usize::to_string).collect();
            println!("{}", cards.join(" "));
        }
    }
    Ok(())
}

pub fn main() {
    let mut command = Cli::command();
    let matches = command.get_matches_mut();
    let cli = Cli::from_arg_matches(&matches).expect("clap matched it");
    if cli.help {
        let named = matches
            .subcommand_name()
            .and_then(|name| command.find_subcommand_mut(name));
        match named {
            Some(subcommand) => print!("{}", subcommand.render_help()),
            None => print!("{}", command.render_help()),
        }
    } else if cli.version {
        print!("{}", command.render_version());
    } else if let Some(subcommand) = cli.subcommand {
        if let Err(problem) = run(subcommand) {
            let name = matches.subcommand_name().expect("a subcommand ran");
            command
                .find_subcommand_mut(name)
                .expect("clap matched it")
                .error(ErrorKind::ValueValidation, problem)
                .exit();
        }
    } else {
        command
            .error(ErrorKind::MissingSubcommand, "no subcommand given")
            .exit();
    }
}
