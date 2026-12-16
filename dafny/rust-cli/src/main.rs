use dafny_generated::{DealAnalysis, CardCatalog, Decks, Lookahead};
use dafny_runtime::{DafnyInt, Sequence};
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
    let card_options = (0..card_count)
        .map(|index| {
            let card = cards.get_usize(index);
            let option_name = card
                .as_ref()
                .cliOption()
                .iter()
                .map(|character| character.0)
                .collect::<String>();
            format!("--{option_name}")
        })
        .collect::<Vec<_>>();
    if arguments.len() == 1 && (arguments[0] == "--help" || arguments[0] == "-h") {
        print_usage(&card_options);
        return Ok(());
    }

    let mut counts = vec![0_usize; card_count];
    let mut specified = vec![false; card_count];
    let mut lookahead = None;
    let mut index = 0;
    while index < arguments.len() {
        let option = &arguments[index];
        let card_index = card_options.iter().position(|candidate| candidate == option);
        let already_specified = match card_index {
            Some(card_index) => specified[card_index],
            None if option == "--lookahead" => lookahead.is_some(),
            None => {
                print_usage(&card_options);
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

    let deck = Rc::new(Decks::Deck::Deck {
        counts: Sequence::from_array_owned(
            counts.iter().copied().map(DafnyInt::from).collect(),
        ),
    });
    let opening_draw_count = 7.min(deck_size);
    let opening_draw = DafnyInt::from(opening_draw_count);
    let life = DafnyInt::from(20_usize);
    let lookahead = lookahead
        .map(DafnyInt::from)
        .unwrap_or_else(Lookahead::_default::DefaultHorizon);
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
    let hundredths = percentage_hundredths(numerator, probability.denominator());
    if hundredths == 0 && !is_zero {
        println!("{label}: 0.00% ({numerator:?})");
    } else {
        println!("{label}: {}.{:02}%", hundredths / 100, hundredths % 100);
    }
}

/// Round an exact probability to hundredths of a percent, with ties rounding up.
fn percentage_hundredths(numerator: &DafnyInt, denominator: &DafnyInt) -> usize {
    let scale = DafnyInt::from(10_000_usize);
    let one = DafnyInt::from(1_usize);
    let two = DafnyInt::from(2_usize);
    let scaled_numerator = numerator.clone() * scale;
    let quotient = scaled_numerator.clone() / denominator.clone();
    let remainder = scaled_numerator % denominator.clone();
    let rounding_threshold = (denominator.clone() + one.clone()) / two;
    let rounded_hundredths = if remainder >= rounding_threshold {
        quotient + one
    } else {
        quotient
    };
    rounded_hundredths.into()
}

/// Parse a nonnegative card count that fits in the native size type.
fn parse_count(value: &str, name: &str) -> Result<usize, String> {
    value
        .parse::<usize>()
        .map_err(|_| format!("{name} must be a non-negative integer, got '{value}'."))
}

/// List available card flags from the catalog and explain the default counts.
fn print_usage(card_options: &[String]) {
    let arguments = card_options
        .iter()
        .map(|option| format!("[{option} COUNT]"))
        .collect::<Vec<_>>()
        .join(" ");
    eprintln!("Usage: dafny-cli [--lookahead TURNS] {arguments}");
    eprintln!("Omitted card counts default to 0.");
    eprintln!(
        "Lookahead defaults to {:?} future turns. Use 0 for the default card policy without forecasts.",
        Lookahead::_default::DefaultHorizon()
    );
}

#[cfg(test)]
mod tests {
    use super::{parse_count, percentage_hundredths, DafnyInt};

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
    fn rounds_exact_percentages_at_and_around_ties() {
        for (numerator, denominator, expected) in [
            (0_usize, 1_usize, 0),
            (1, 1, 10_000),
            (1, 3, 3_333),
            (2, 3, 6_667),
            (1, 32, 313),
        ] {
            assert_eq!(
                percentage_hundredths(&DafnyInt::from(numerator), &DafnyInt::from(denominator)),
                expected
            );
        }
    }

    #[test]
    fn rounds_counts_larger_than_native_integers() {
        let factor = DafnyInt::from(usize::MAX) * DafnyInt::from(usize::MAX);
        let denominator = factor.clone() * DafnyInt::from(3_usize);
        assert_eq!(percentage_hundredths(&factor, &denominator), 3_333);
    }
}
