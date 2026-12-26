//! Reading the command line and printing. Verus does not check this module.

use crate::deck::{self, MOST_CARDS};
use crate::game::{self, Deck};
use crate::rules::Side;
use clap::error::ErrorKind;
use clap::{ArgAction, Args, CommandFactory, FromArgMatches, Parser, Subcommand};

/// The most games a run may play.
const MOST_GAMES: u64 = 100_000;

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
    /// Play games between two decks and print each winner.
    Play(Play),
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

#[derive(Args)]
struct Play {
    /// Deck A, as power=count entries. Power 0 is a blank card.
    #[arg(long, value_name = "DECK", required_unless_present = "help")]
    #[arg(num_args = 0..=1, default_missing_value = "")]
    deck_a: Option<String>,
    /// Deck B, written like deck A.
    #[arg(long, value_name = "DECK", required_unless_present = "help")]
    #[arg(num_args = 0..=1, default_missing_value = "")]
    deck_b: Option<String>,
    #[arg(long, required_unless_present = "help")]
    #[arg(num_args = 0..=1, default_missing_value = "")]
    seed: Option<String>,
    /// How many games, 1 to 100000.
    #[arg(long, required_unless_present = "help")]
    #[arg(num_args = 0..=1, default_missing_value = "")]
    games: Option<String>,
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
        if count > MOST_CARDS as u64 - total {
            return Err(format!("more than {MOST_CARDS} cards"));
        }
        total += count;
        counts.push((card, count as usize));
    }
    Ok(counts)
}

fn deck(text: &str) -> Result<Deck, String> {
    let mut entries = Vec::new();
    for entry in text.split(',') {
        let (power, count) = entry
            .split_once('=')
            .ok_or_else(|| format!("'{entry}' is not power=count"))?;
        // What does not fit these types is as far out of range as what does.
        let power = u8::try_from(number(power)?).unwrap_or(u8::MAX);
        let count = usize::try_from(number(count)?).unwrap_or(usize::MAX);
        entries.push((power, count));
    }
    Deck::new(&entries).ok_or_else(|| {
        format!("'{text}': powers are 0 to 20, each once, with at most {MOST_CARDS} cards")
    })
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
        Command::Play(options) => {
            let a = deck(&options.deck_a.expect("required"))?;
            let b = deck(&options.deck_b.expect("required"))?;
            let seed = number(&options.seed.expect("required"))?;
            let games = number(&options.games.expect("required"))?;
            if !(1..=MOST_GAMES).contains(&games) {
                return Err(format!("--games is from 1 to {MOST_GAMES}"));
            }
            let winners: String = game::play(&a, &b, seed, games as u32)
                .iter()
                .map(|winner| match winner {
                    Side::A => 'A',
                    Side::B => 'B',
                })
                .collect();
            println!("{winners}");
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
