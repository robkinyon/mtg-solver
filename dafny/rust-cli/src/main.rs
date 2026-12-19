mod match_progress;

use dafny_generated::{DealAnalysis, CardCatalog, Decks, Lookahead, MatchAnalysis};
use dafny_runtime::{DafnyInt, Object, Sequence};
use std::io::{self, IsTerminal};
use std::process::ExitCode;
use std::rc::Rc;

/// Read process arguments and convert CLI errors to diagnostics and a nonzero exit status.
fn main() -> ExitCode {
    match run(std::env::args().skip(1).collect()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::from(2)
        }
    }
}

/// Resolve flags against the Dafny card catalog, analyze the weighted deals, and present per-turn
/// and exhaustion results.
fn run(arguments: Vec<String>) -> Result<(), String> {
    let cards = CardCatalog::_default::BuiltInCardCatalog();
    let card_count = cards.cardinality_usize();
    let match_mode = arguments.first().is_some_and(|argument| argument == "match");
    let arguments = if match_mode { &arguments[1..] } else { &arguments[..] };
    let card_options = (0..card_count)
        .map(|index| {
            let card = cards.get_usize(index);
            card.as_ref()
                .cliOption()
                .iter()
                .map(|character| character.0)
                .collect::<String>()
        })
        .collect::<Vec<_>>();
    let prefixes: &[&str] = if match_mode { &["--a-", "--b-"] } else { &["--"] };
    let card_options = prefixes
        .iter()
        .flat_map(|prefix| card_options.iter().map(move |name| format!("{prefix}{name}")))
        .collect::<Vec<_>>();
    if arguments.len() == 1 && (arguments[0] == "--help" || arguments[0] == "-h") {
        print_usage(&card_options, match_mode);
        return Ok(());
    }

    let mut counts = vec![0_usize; card_options.len()];
    let mut specified = vec![false; card_options.len()];
    let mut lookahead = None;
    let mut progress_requested = false;
    let mut check_reference = false;
    let mut index = 0;
    while index < arguments.len() {
        let option = &arguments[index];
        if match_mode && (option == "--progress" || option == "--check-reference") {
            if (option == "--progress" && progress_requested) || (option == "--check-reference" && check_reference) {
                return Err(format!("Option '{option}' was specified more than once."));
            }
            if option == "--progress" {
                progress_requested = true;
            } else {
                check_reference = true;
            }
            index += 1;
            continue;
        }
        let card_index = card_options.iter().position(|candidate| candidate == option);
        let already_specified = match card_index {
            Some(card_index) => specified[card_index],
            None if option == "--lookahead" => lookahead.is_some(),
            None => {
                print_usage(&card_options, match_mode);
                return Err(format!("Unknown option '{option}'."));
            }
        };
        if already_specified {
            return Err(format!("Option '{option}' was specified more than once."));
        }
        let value = arguments
            .get(index + 1)
            .ok_or_else(|| format!("Option '{option}' requires a count."))?;
        let count = parse_count(value, option)?;
        if let Some(card_index) = card_index {
            counts[card_index] = count;
            specified[card_index] = true;
        } else {
            lookahead = Some(count);
        }
        index += 2;
    }

    let mut deck_size = 0_usize;
    for count in &counts {
        deck_size = deck_size
            .checked_add(*count)
            .ok_or_else(|| "The deck size is too large.".to_owned())?;
    }

    let life = DafnyInt::from(20_usize);
    let lookahead = lookahead
        .map(DafnyInt::from)
        .unwrap_or_else(Lookahead::_default::DefaultHorizon);
    if match_mode {
        let (reporter, worker) = if progress_requested || io::stderr().is_terminal() {
            let (reporter, worker) = match_progress::start();
            (reporter, Some(worker))
        } else {
            (Object::null(), None)
        };
        let a = deck_counts(&counts[..card_count]);
        let b = deck_counts(&counts[card_count..]);
        let result = MatchAnalysis::_default::AnalyzeDeckMatchWithProgress(
            &a,
            &b,
            &DafnyInt::from(7_usize),
            &life,
            &cards,
            &lookahead,
            &reporter,
        );
        drop(reporter);
        if let Some(worker) = worker {
            let _ = worker.join();
        }
        if check_reference {
            let reference = MatchAnalysis::_default::AnalyzeDeckMatchReference(
                &a, &b, &DafnyInt::from(7_usize), &life, &cards, &lookahead,
            );
            if result != reference {
                return Err("Exact match counts differ between forward and reference solvers.".to_owned());
            }
        }
        print_match(&result);
        return Ok(());
    }

    let deck = deck_counts(&counts);
    let opening_draw_count = 7.min(deck_size);
    let opening_draw = DafnyInt::from(opening_draw_count);
    let distribution = DealAnalysis::_default::AnalyzeAllPossibleDeals(
        &deck,
        &opening_draw,
        &life,
        &cards,
        &lookahead,
    );
    let probabilities = DealAnalysis::_default::NormalizeOutcomeCounts(&distribution);

    println!(
        "Deck: {deck_size} cards across {card_count} registered card types ({})",
        card_options
            .iter()
            .zip(counts.iter())
            .map(|(option, count)| format!("{option}: {count}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    println!("Opening draw: {:?}; opponent life: 20", opening_draw);
    println!("Complete deals processed: {:?}", distribution.processed());
    let final_turn = deck_size - opening_draw_count + 1;
    for turn in 1..=final_turn {
        print_bucket(&probabilities, turn, &format!("Turn {turn}"), false);
    }
    print_bucket(
        &probabilities,
        probabilities.turnNumerators().cardinality_usize(),
        "Exhausted",
        true,
    );
    Ok(())
}

/// Convert CLI card counts to the shared Dafny deck format.
fn deck_counts(counts: &[usize]) -> Rc<Decks::Deck> {
    Rc::new(Decks::Deck::Deck {
        counts: Sequence::from_array_owned(counts.iter().copied().map(DafnyInt::from).collect()),
    })
}

/// Report each seating and the equally weighted average using exact win counts.
fn print_match(result: &MatchAnalysis::Matchup) {
    let a_starts = result.aStarts();
    let b_starts = result.bStarts();
    let total = a_starts.a().clone() + a_starts.b().clone();
    println!("Complete deal pairs per seating: {total:?}");
    println!(
        "A on the play: A {}, B {}",
        format_percentage(a_starts.a(), &total),
        format_percentage(a_starts.b(), &total),
    );
    println!(
        "B on the play: A {}, B {}",
        format_percentage(b_starts.a(), &total),
        format_percentage(b_starts.b(), &total),
    );
    let both = total.clone() + total;
    println!(
        "Average: A {}, B {}",
        format_percentage(&(a_starts.a().clone() + b_starts.a().clone()), &both),
        format_percentage(&(a_starts.b().clone() + b_starts.b().clone()), &both),
    );
}

/// Print an exact bucket as a percentage, rounding to hundredths with integer arithmetic.
fn print_bucket(
    probabilities: &Rc<DealAnalysis::OutcomeProbabilities>,
    bucket: usize,
    label: &str,
    show_zero: bool,
) {
    let bucket_index = DafnyInt::from(bucket);
    let probability =
        DealAnalysis::_default::ProbabilityForBucket(probabilities, &bucket_index);
    let numerator = probability.numerator();
    let is_zero = numerator == &DafnyInt::from(0_usize);
    if !show_zero && is_zero {
        return;
    }
    println!("{label}: {}", format_percentage(numerator, probability.denominator()));
}

/// Round using exact integers and add precision for a nonzero ratio that displays as zero.
fn format_percentage(numerator: &DafnyInt, denominator: &DafnyInt) -> String {
    let one = DafnyInt::from(1_usize);
    let threshold = (denominator.clone() + one.clone()) / DafnyInt::from(2_usize);
    let mut base = 100_usize;
    let mut digits = 2;
    loop {
        let scaled = numerator.clone() * DafnyInt::from(100 * base);
        let quotient = scaled.clone() / denominator.clone();
        let remainder = scaled % denominator.clone();
        let rounded = if remainder >= threshold {
            quotient + one.clone()
        } else {
            quotient
        };
        let units: usize = rounded.into();
        if units > 0 || numerator == &DafnyInt::from(0_usize) || digits == 6 {
            return format!("{}.{:0width$}%", units / base, units % base, width = digits);
        }
        base *= 10;
        digits += 1;
    }
}

/// Parse a nonnegative card count that fits in the native size type.
fn parse_count(value: &str, name: &str) -> Result<usize, String> {
    value
        .parse::<usize>()
        .map_err(|_| format!("{name} must be a non-negative integer, got '{value}'."))
}

/// List available card flags from the catalog and explain the default counts.
fn print_usage(card_options: &[String], match_mode: bool) {
    let arguments = card_options
        .iter()
        .map(|option| format!("[{option} COUNT]"))
        .collect::<Vec<_>>()
        .join(" ");
    let command = if match_mode { "dafny-cli match [--progress] [--check-reference]" } else { "dafny-cli" };
    eprintln!("Usage: {command} [--lookahead TURNS] {arguments}");
    if !match_mode {
        eprintln!("Use dafny-cli match --help for two-deck options.");
    }
    eprintln!("Omitted card counts default to 0.");
    eprintln!(
        "Lookahead defaults to {:?} future turns. Use 0 for the default card policy without forecasts.",
        Lookahead::_default::DefaultHorizon()
    );
}

#[cfg(test)]
mod tests {
    use super::{format_percentage, parse_count, DafnyInt};

    #[test]
    fn parses_counts_at_native_boundaries() {
        assert_eq!(parse_count("0", "--mountain"), Ok(0));
        assert_eq!(
            parse_count(&usize::MAX.to_string(), "--mountain"),
            Ok(usize::MAX)
        );
        assert!(parse_count(&format!("{}0", usize::MAX), "--mountain").is_err());
    }

    #[test]
    fn formats_percentages_at_and_around_ties() {
        for (numerator, denominator, expected) in [
            (0_usize, 1_usize, "0.00%"),
            (1, 1, "100.00%"),
            (1, 3, "33.33%"),
            (2, 3, "66.67%"),
            (1, 32, "3.13%"),
            (1, 20_001, "0.005%"),
            (1, 200_000_000, "0.000001%"),
            (1, 200_000_001, "0.000000%"),
        ] {
            assert_eq!(
                format_percentage(&DafnyInt::from(numerator), &DafnyInt::from(denominator)),
                expected
            );
        }
    }

    #[test]
    fn rounds_counts_larger_than_native_integers() {
        let factor = DafnyInt::from(usize::MAX) * DafnyInt::from(usize::MAX);
        let denominator = factor.clone() * DafnyInt::from(3_usize);
        assert_eq!(format_percentage(&factor, &denominator), "33.33%");
    }
}
