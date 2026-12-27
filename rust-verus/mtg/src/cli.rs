//! Reading the command line and printing. Verus does not check this module.

use crate::cards::MOST_CARDS;
use crate::deck_list;
use crate::game::{self, Refusal};
use crate::parse;
use clap::{ArgAction, Args, CommandFactory, FromArgMatches, Parser, Subcommand};
use std::path::{Path, PathBuf};
use turn_game::Side;

/// The most games a run may play.
const MOST_GAMES: u64 = 100_000;

/// Estimate Magic: The Gathering matchups by playing sampled games.
#[derive(Parser)]
#[command(name = "mtg", version, disable_help_flag = true, disable_version_flag = true)]
#[command(disable_help_subcommand = true)]
struct Cli {
    // Plain flags, not clap's own, so that a bad argument beside them still fails.
    /// Print help.
    #[arg(long, global = true, action = ArgAction::SetTrue)]
    help: bool,
    /// Print the version.
    #[arg(long, conflicts_with = "help", action = ArgAction::SetTrue)]
    version: bool,
    #[command(subcommand)]
    subcommand: Option<Command>,
}

// Options are required unless help is asked for, so `run` may expect them.
#[derive(Subcommand)]
enum Command {
    /// Shuffle a deck and print its cards in order.
    #[command(override_usage = "mtg shuffle --cards <COUNTS> --seed <SEED> --stream <STREAM>")]
    Shuffle(Shuffle),
    /// Play games between two decks and print each winner.
    #[command(override_usage = "mtg play --cards <FILE> --deck-a <DECK> --deck-b <DECK> \
                          --seed <SEED> --games <GAMES>")]
    Play(Box<Play>),
}

#[derive(Args)]
struct Shuffle {
    /// How many copies the deck holds of card 0, card 1 and so on.
    #[arg(long, value_name = "COUNTS", value_parser = counts, required_unless_present = "help")]
    cards: Option<Counts>,
    #[arg(long, value_parser = number, required_unless_present = "help")]
    seed: Option<u64>,
    #[arg(long, value_parser = number, required_unless_present = "help")]
    stream: Option<u64>,
}

#[derive(Args)]
struct Play {
    /// The card file.
    #[arg(long, value_name = "FILE", required_unless_present = "help")]
    cards: Option<PathBuf>,
    /// Deck A, as name=count entries.
    #[arg(long, value_name = "DECK", value_parser = deck, required_unless_present = "help")]
    deck_a: Option<Entries>,
    /// Deck B, written like deck A.
    #[arg(long, value_name = "DECK", value_parser = deck, required_unless_present = "help")]
    deck_b: Option<Entries>,
    #[arg(long, value_parser = number, required_unless_present = "help")]
    seed: Option<u64>,
    /// How many games, 1 to 100000.
    #[arg(long, value_parser = games, required_unless_present = "help")]
    games: Option<u32>,
}

/// A decimal number: digits only.
fn number(text: &str) -> Result<u64, String> {
    Some(text)
        .filter(|text| text.bytes().all(|byte| byte.is_ascii_digit()))
        .and_then(|text| text.parse().ok())
        .ok_or_else(|| format!("'{text}' is not a decimal number under 2^64"))
}

fn games(text: &str) -> Result<u32, String> {
    let games = number(text)?;
    if !(1..=MOST_GAMES).contains(&games) {
        return Err(format!("games are from 1 to {MOST_GAMES}"));
    }
    Ok(games as u32)
}

/// Each card with its count, in card order.
#[derive(Clone)]
struct Counts(Vec<(usize, usize)>);

fn counts(text: &str) -> Result<Counts, String> {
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
    Ok(Counts(counts))
}

/// Each entry's name and count.
#[derive(Clone)]
struct Entries(Vec<(Vec<char>, usize)>);

fn deck(text: &str) -> Result<Entries, String> {
    let mut entries = Vec::new();
    for entry in text.split(',') {
        let (name, count) = entry
            .split_once('=')
            .ok_or_else(|| format!("'{entry}' is not name=count"))?;
        // What does not fit this type is as far out of range as what does.
        let count = usize::try_from(number(count)?).unwrap_or(usize::MAX);
        entries.push((name.chars().collect(), count));
    }
    Ok(Entries(entries))
}

fn not_cards(path: &Path) -> ! {
    refuse(&format!("error: {} is not a card file\n", path.display()))
}

/// The winners, one letter a game.
fn play(options: Play) -> String {
    let path = options.cards.expect("required");
    let text = std::fs::read(&path)
        .unwrap_or_else(|error| refuse(&format!("error: {}: {error}\n", path.display())));
    let a = options.deck_a.expect("required").0;
    let b = options.deck_b.expect("required").0;
    let seed = options.seed.expect("required");
    let bad_deck = |which: &str| {
        format!(
            "error: deck {which} names cards of the file, each once, \
             with at most {MOST_CARDS} cards\n"
        )
    };
    let document = parse::parse(&text).unwrap_or_else(|| not_cards(&path));
    let winners = game::play_files(&document, &a, &b, seed, options.games.expect("required"))
        .unwrap_or_else(|refusal| match refusal {
            Refusal::Cards => not_cards(&path),
            Refusal::DeckA => refuse(&bad_deck("A")),
            Refusal::DeckB => refuse(&bad_deck("B")),
        });
    winners
        .iter()
        .map(|winner| match winner {
            Side::A => 'A',
            Side::B => 'B',
        })
        .collect()
}

fn run(command: Command) {
    match command {
        Command::Shuffle(options) => {
            let mut cards = deck_list::list(&options.cards.expect("required").0);
            let seed = options.seed.expect("required");
            seeded_shuffle::shuffle(&mut cards, seed, options.stream.expect("required"));
            let cards: Vec<String> = cards.iter().map(usize::to_string).collect();
            println!("{}", cards.join(" "));
        }
        Command::Play(options) => println!("{}", play(*options)),
    }
}

/// Status 2, with the problem and the usage on standard error.
fn refuse(problem: &str) -> ! {
    eprint!("{problem}");
    // clap leaves the usage out of some of its errors.
    if !problem.contains("Usage:") {
        eprintln!("\n{}", Cli::command().render_usage());
    }
    std::process::exit(2)
}

pub fn main() {
    let mut command = Cli::command();
    let matches = command
        .try_get_matches_from_mut(std::env::args_os())
        .unwrap_or_else(|error| refuse(&error.render().to_string()));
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
        run(subcommand);
    } else {
        refuse("error: no subcommand given\n");
    }
}
