use dafny_generated::{AggregationKernel, CardCatalog, DeckKernel};
use dafny_runtime::{DafnyInt, Sequence};
use std::process::ExitCode;
use std::rc::Rc;

fn main() -> ExitCode {
    match run(std::env::args().skip(1).collect()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::from(2)
        }
    }
}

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
    let mut index = 0;
    while index < arguments.len() {
        let option = &arguments[index];
        let card_index = card_options
            .iter()
            .position(|candidate| candidate == option)
            .ok_or_else(|| {
                print_usage(&card_options);
                format!("Unknown option '{option}'.")
            })?;
        if specified[card_index] {
            return Err(format!("Option '{option}' was specified more than once."));
        }
        let value_index = index + 1;
        if value_index == arguments.len() {
            return Err(format!("Option '{option}' requires a count."));
        }
        let count = parse_count(&arguments[value_index], option)?;
        counts[card_index] = count;
        specified[card_index] = true;
        index += 2;
    }

    let mut deck_size = 0_usize;
    for count in &counts {
        deck_size = deck_size
            .checked_add(*count)
            .ok_or_else(|| "The deck size is too large.".to_owned())?;
    }

    let deck = Rc::new(DeckKernel::Deck::Deck {
        counts: Sequence::from_array_owned(
            counts.iter().copied().map(DafnyInt::from).collect(),
        ),
    });
    let opening_draw_count = 7.min(deck_size);
    let opening_draw = DafnyInt::from(opening_draw_count);
    let life = DafnyInt::from(20_usize);
    let distribution = AggregationKernel::_default::AnalyzeAllPossibleDeals(
        &deck,
        &opening_draw,
        &life,
        &cards,
    );
    let probabilities = AggregationKernel::_default::NormalizeAggregatedDistribution(&distribution);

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
        print_bucket(&probabilities, turn, &format!("Turn {turn}"));
    }
    print_bucket(
        &probabilities,
        probabilities.turnNumerators().cardinality_usize(),
        "Exhausted",
    );
    Ok(())
}

fn print_bucket(
    probabilities: &Rc<AggregationKernel::AggregatedProbabilities>,
    bucket: usize,
    label: &str,
) {
    let bucket_index = DafnyInt::from(bucket);
    let probability =
        AggregationKernel::_default::ProbabilityForBucket(probabilities, &bucket_index);
    let scale = DafnyInt::from(10_000_usize);
    let one = DafnyInt::from(1_usize);
    let two = DafnyInt::from(2_usize);
    let denominator = probability.denominator().clone();
    let scaled_numerator = probability.numerator().clone() * scale;
    let quotient = scaled_numerator.clone() / denominator.clone();
    let remainder = scaled_numerator % denominator.clone();
    let rounding_threshold = (denominator.clone() + one.clone()) / two;
    let rounded_hundredths = if remainder >= rounding_threshold {
        quotient + one
    } else {
        quotient
    };
    let hundredths: usize = rounded_hundredths.into();
    println!("{label}: {}.{:02}%", hundredths / 100, hundredths % 100);
}

fn parse_count(value: &str, name: &str) -> Result<usize, String> {
    value
        .parse::<usize>()
        .map_err(|_| format!("{name} must be a non-negative integer, got '{value}'."))
}

fn print_usage(card_options: &[String]) {
    let arguments = card_options
        .iter()
        .map(|option| format!("[{option} COUNT]"))
        .collect::<Vec<_>>()
        .join(" ");
    eprintln!("Usage: dafny-cli {arguments}");
    eprintln!("Omitted card counts default to 0.");
}
