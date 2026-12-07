use dafny_generated::{AggregationKernel, DeckKernel};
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
    if arguments.len() == 1 && (arguments[0] == "--help" || arguments[0] == "-h") {
        print_usage();
        return Ok(());
    }
    if arguments.len() != 2 {
        print_usage();
        return Err("Expected exactly two card counts.".to_owned());
    }

    let mountains = parse_count(&arguments[0], "num_mountains")?;
    let bolts = parse_count(&arguments[1], "num_bolts")?;
    let deck_size = mountains
        .checked_add(bolts)
        .ok_or_else(|| "The deck size is too large.".to_owned())?;

    let deck = Rc::new(DeckKernel::Deck::Deck {
        counts: Sequence::from_array_owned(vec![DafnyInt::from(mountains), DafnyInt::from(bolts)]),
    });
    let opening_draw_count = 7.min(deck_size);
    let opening_draw = DafnyInt::from(opening_draw_count);
    let life = DafnyInt::from(20_usize);
    let distribution =
        AggregationKernel::_default::AnalyzeAllPossibleDeals(&deck, &opening_draw, &life);
    let probabilities = AggregationKernel::_default::NormalizeAggregatedDistribution(&distribution);

    println!("Deck: {mountains} Mountains, {bolts} Bolts ({deck_size} cards)");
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
    println!(
        "{label}: {:?}/{:?}",
        probability.numerator(),
        probability.denominator()
    );
}

fn parse_count(value: &str, name: &str) -> Result<usize, String> {
    value
        .parse::<usize>()
        .map_err(|_| format!("{name} must be a non-negative integer, got '{value}'."))
}

fn print_usage() {
    eprintln!("Usage: dafny-cli <num_mountains> <num_bolts>");
}
