mod bounds;
mod card_catalog;
mod deck_file;
mod monte_carlo;
mod progress;

use dafny_generated::{CardCatalog, DealAnalysis, Decks, Lookahead, MatchAnalysis, MatchPlay};
use dafny_runtime::Rc;
use dafny_runtime::{DafnyInt, Object, Sequence};
use std::io::{self, IsTerminal};
use std::process::ExitCode;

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

/// Read decklists using the Dafny card catalog, analyze the weighted deals, and present per-turn
/// and exhaustion results.
fn run(arguments: Vec<String>) -> Result<(), String> {
    if arguments
        .first()
        .is_some_and(|argument| argument == "strategy")
    {
        return show_strategy(&arguments[1..]);
    }
    let definitions = card_catalog::load_definitions()?;
    let card_count = definitions.cardinality_usize();
    let card_names = definitions
        .iter()
        .map(|card| card_catalog::text(card.name()))
        .collect::<Vec<_>>();
    if arguments
        .first()
        .is_some_and(|argument| argument == "decklist")
    {
        if arguments.len() != 2 {
            return Err("Usage: dafny-cli decklist DECK.txt".to_owned());
        }
        if arguments[1] == "--help" || arguments[1] == "-h" {
            eprintln!("Usage: dafny-cli decklist DECK.txt");
            return Ok(());
        }
        let counts = deck_file::read_deck_file(&arguments[1], &card_names)?;
        for (name, count) in card_names.iter().zip(counts) {
            if count > 0 {
                println!("{count} {name}");
            }
        }
        return Ok(());
    }
    let match_mode = arguments
        .first()
        .is_some_and(|argument| argument == "match");
    let arguments = if match_mode {
        &arguments[1..]
    } else {
        &arguments[..]
    };
    let seats = if match_mode { 2 } else { 1 };
    if arguments.len() == 1 && (arguments[0] == "--help" || arguments[0] == "-h") {
        print_usage(match_mode);
        return Ok(());
    }

    let mut counts = vec![0_usize; seats * card_count];
    let mut lookahead = None;
    let mut strategy_paths = std::collections::HashMap::new();
    let mut max_states = None;
    let [mut half_width, mut confidence, mut seed] = [None; 3];
    let mut progress_requested = false;
    let mut check_reference = false;
    let mut json_output = false;
    let mut deck_files = Vec::new();
    let mut index = 0;
    while index < arguments.len() {
        let option = &arguments[index];
        if !option.starts_with('-') {
            deck_files.push(option.as_str());
            index += 1;
            continue;
        }
        if option == "--progress" || option == "--check-reference" || option == "--json" {
            if (option == "--progress" && progress_requested)
                || (option == "--check-reference" && check_reference)
                || (option == "--json" && json_output)
            {
                return Err(format!("Option '{option}' was specified more than once."));
            }
            match option.as_str() {
                "--progress" => progress_requested = true,
                "--check-reference" => check_reference = true,
                _ => json_output = true,
            }
            index += 1;
            continue;
        }
        if option == "--strategy"
            || match_mode && (option == "--strategy-a" || option == "--strategy-b")
        {
            let path = arguments
                .get(index + 1)
                .filter(|path| !path.is_empty())
                .ok_or_else(|| format!("{option} requires a file"))?;
            if strategy_paths
                .insert(option.as_str(), path.as_str())
                .is_some()
            {
                return Err(format!("{option} was specified more than once"));
            }
            index += 2;
            continue;
        }
        if option == "--max-states" {
            if max_states.is_some() {
                return Err("--max-states was specified more than once".to_owned());
            }
            max_states = Some(
                arguments
                    .get(index + 1)
                    .filter(|count| !count.is_empty())
                    .ok_or("--max-states requires a count")?
                    .as_str(),
            );
            index += 2;
            continue;
        }
        if let Some(target) = match option.as_str() {
            "--monte-carlo" => Some(&mut half_width),
            "--confidence" => Some(&mut confidence),
            "--seed" => Some(&mut seed),
            _ => None,
        } {
            let value = arguments
                .get(index + 1)
                .filter(|value| !value.is_empty() && target.is_none())
                .ok_or_else(|| format!("{option} requires one value"))?;
            *target = Some(value.as_str());
            index += 2;
            continue;
        }
        if option != "--lookahead" {
            print_usage(match_mode);
            return Err(format!("Unknown option '{option}'."));
        }
        if lookahead.is_some() {
            return Err(format!("Option '{option}' was specified more than once."));
        }
        let value = arguments
            .get(index + 1)
            .ok_or_else(|| format!("Option '{option}' requires a count."))?;
        lookahead = Some(parse_count(value, option)?);
        index += 2;
    }

    if deck_files.len() != seats {
        return Err(format!(
            "Expected {seats} deck file(s), got {}.",
            deck_files.len()
        ));
    }
    let sample = match half_width {
        Some(half_width) => {
            if !match_mode || check_reference || max_states.is_some() {
                return Err(
                    "--monte-carlo requires match, without --check-reference or --max-states."
                        .to_owned(),
                );
            }
            Some(monte_carlo::Sampling::parse(half_width, confidence, seed)?)
        }
        None if confidence.is_some() || seed.is_some() => {
            return Err("--confidence and --seed require --monte-carlo.".to_owned());
        }
        None => None,
    };
    for (seat, path) in deck_files.into_iter().enumerate() {
        let loaded = deck_file::read_deck_file(path, &card_names)?;
        let start = seat * card_count;
        counts[start..start + card_count].copy_from_slice(&loaded);
    }

    let mut deck_size = 0_usize;
    for count in &counts {
        deck_size = deck_size
            .checked_add(*count)
            .ok_or_else(|| "The deck size is too large.".to_owned())?;
    }

    // Only the cards present in at least one deck need coordinates in the game state.
    let mut active_definitions = Vec::new();
    let mut active_counts = vec![Vec::new(); seats];
    for i in 0..card_count {
        if counts[i] == 0 && (!match_mode || counts[card_count + i] == 0) {
            continue;
        }
        active_definitions.push(definitions.get_usize(i));
        for (seat, active) in active_counts.iter_mut().enumerate() {
            active.push(counts[seat * card_count + i]);
        }
    }
    let budget = bounds::state_budget(max_states)?;
    let policy = card_catalog::load_strategy(strategy_paths.get("--strategy").copied())?;
    // A seat's own file replaces the shared one for that player.
    let seat_policy = |option| match strategy_paths.get(option) {
        Some(path) => card_catalog::load_strategy(Some(path)),
        None => Ok(policy.clone()),
    };
    let mut players = Rc::new(MatchPlay::Seats::Seats {
        a: seat_policy("--strategy-a")?,
        b: seat_policy("--strategy-b")?,
    });
    let cards =
        CardCatalog::_default::BuildCatalog(&Sequence::from_array_owned(active_definitions));
    let life = DafnyInt::from(20_usize);
    let lookahead = lookahead.map(DafnyInt::from);
    if let Some(lookahead) = &lookahead {
        players = MatchPlay::_default::WithLookahead(&players, lookahead);
    }
    let lookahead = lookahead.unwrap_or_else(|| policy.lookahead().clone());
    if let Some(sample) = sample {
        monte_carlo::run_sample(
            &sample,
            progress_requested || io::stderr().is_terminal(),
            json_output,
            &deck_counts(&active_counts[0]),
            &deck_counts(&active_counts[1]),
            &cards,
            &players,
        );
        return Ok(());
    }
    let (reporter, worker) = if progress_requested || io::stderr().is_terminal() {
        let (reporter, worker) = progress::start(match_mode);
        (reporter, Some(worker))
    } else {
        (Object::null(), None)
    };
    if match_mode {
        let a = deck_counts(&active_counts[0]);
        let b = deck_counts(&active_counts[1]);
        let (result, a_unknown, b_unknown) = MatchAnalysis::_default::AnalyzeDeckMatchWithProgress(
            &a,
            &b,
            &DafnyInt::from(7_usize),
            &life,
            &cards,
            &players,
            &budget,
            &reporter,
        );
        drop(reporter);
        if let Some(worker) = worker {
            let _ = worker.join();
        }
        let verified = if check_reference {
            let reference = MatchAnalysis::_default::AnalyzeDeckMatchReference(
                &a,
                &b,
                &DafnyInt::from(7_usize),
                &life,
                &cards,
                &players,
            );
            bounds::check_match(&result, &a_unknown, &b_unknown, &reference)
        } else {
            Ok(())
        };
        return bounds::report_match(
            verified,
            &result,
            &a_unknown,
            &b_unknown,
            &budget,
            json_output,
        );
    }

    let deck = deck_counts(&active_counts[0]);
    let opening_draw_count = 7.min(deck_size);
    let opening_draw = DafnyInt::from(opening_draw_count);
    let (distribution, unknown) = DealAnalysis::_default::AnalyzeAllPossibleDealsWithProgress(
        &deck,
        &opening_draw,
        &life,
        &cards,
        &policy,
        &lookahead,
        &budget,
        &reporter,
    );
    drop(reporter);
    if let Some(worker) = worker {
        let _ = worker.join();
    }
    let verified = if check_reference {
        let reference = DealAnalysis::_default::AnalyzeAllPossibleDealsReference(
            &deck,
            &opening_draw,
            &life,
            &cards,
            &policy,
            &lookahead,
        );
        bounds::check_goldfish(&distribution, &unknown, &reference)
    } else {
        Ok(())
    };
    let header = format!(
        "Deck: {deck_size} cards across {} card types ({})\nOpening draw: {:?}; opponent life: 20\n",
        cards.cardinality_usize(),
        card_names
            .iter()
            .zip(counts.iter())
            .filter(|(_, count)| **count > 0)
            .map(|(option, count)| format!("{option}: {count}"))
            .collect::<Vec<_>>()
            .join(", "),
        opening_draw
    );
    bounds::report_goldfish(
        verified,
        &header,
        &distribution,
        &unknown,
        &budget,
        json_output,
        deck_size - opening_draw_count + 1,
    )
}

/// Print what the strategy in a file, or the default one, tells a player to do.
fn show_strategy(arguments: &[String]) -> Result<(), String> {
    const USAGE: &str = "Usage: dafny-cli strategy [FILE]";
    let path = match arguments {
        [] => None,
        [help] if help == "--help" || help == "-h" => {
            eprintln!("{USAGE}");
            return Ok(());
        }
        [path] => Some(path.as_str()),
        _ => return Err(USAGE.to_owned()),
    };
    let policy = card_catalog::load_strategy(path)?;
    print!("{}", card_catalog::describe_strategy(&policy));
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
    let probability = DealAnalysis::_default::ProbabilityForBucket(probabilities, &bucket_index);
    let numerator = probability.numerator();
    let is_zero = numerator == &DafnyInt::from(0_usize);
    if !show_zero && is_zero {
        return;
    }
    println!(
        "{label}: {}",
        format_percentage(numerator, probability.denominator())
    );
}

/// Display the first three significant decimal digits without a floating-point conversion.
fn format_deal_count(count: &DafnyInt) -> String {
    let mut digits = format!("{count:?}");
    let exponent = digits.len() - 1;
    digits.push_str("00");
    format!("{}.{}e+{exponent}", &digits[..1], &digits[1..3])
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

/// Describe the required decklists and analysis options.
fn print_usage(match_mode: bool) {
    if match_mode {
        eprintln!("Usage: dafny-cli match [--progress] [--check-reference] [--json] [--strategy FILE] [--strategy-a FILE] [--strategy-b FILE] [--lookahead TURNS] [--max-states COUNT] DECK_A.txt DECK_B.txt");
        eprintln!("To estimate by sampling instead: dafny-cli match --monte-carlo HALF_WIDTH_POINTS [--confidence PERCENT] [--seed N] DECK_A.txt DECK_B.txt");
    } else {
        eprintln!("Usage: dafny-cli [--progress] [--check-reference] [--json] [--strategy FILE] [--lookahead TURNS] [--max-states COUNT] DECK.txt");
        eprintln!("Use dafny-cli match --help for two-deck options.");
        eprintln!("Use dafny-cli decklist DECK.txt to validate and normalize a decklist.");
        eprintln!("Use dafny-cli strategy [FILE] to read a strategy in plain language.");
    }
    eprintln!(
        "Lookahead defaults to {:?} future turns. Use 0 for the default card policy without forecasts.",
        Lookahead::_default::DefaultHorizon()
    );
}

#[cfg(test)]
mod tests {
    use super::{format_percentage, parse_count, run, DafnyInt};

    #[test]
    fn rejects_bad_options_before_analyzing() {
        for (arguments, diagnostic) in [
            (&["decklist"][..], "Usage: dafny-cli decklist"),
            (&["decklist", "a.txt", "b.txt"], "Usage: dafny-cli decklist"),
            (&["decklist", "absent.txt"], "absent.txt"),
            (&["absent.txt"], "absent.txt"),
            (&["--strategy-a", "a"], "Unknown option '--strategy-a'"),
            (&["match", "--strategy-b"], "--strategy-b requires a file"),
            (
                &["match", "--strategy-a", "a", "--strategy-a", "b"],
                "--strategy-a was specified more than once",
            ),
            (&["strategy", "a", "b"], "Usage: dafny-cli strategy"),
            (&["strategy", "absent.toml"], "absent.toml"),
            (
                &["--json", "--json"],
                "'--json' was specified more than once",
            ),
            (
                &["--check-reference", "--check-reference"],
                "'--check-reference' was specified more than once",
            ),
            (&["--strategy"], "--strategy requires a file"),
            (&["--strategy", ""], "--strategy requires a file"),
            (
                &["--strategy", "a", "--strategy", "b"],
                "--strategy was specified more than once",
            ),
            (
                &["--lookahead", "0", "--lookahead", "1"],
                "'--lookahead' was specified more than once",
            ),
        ] {
            let error = run(arguments.iter().map(|&a| a.to_owned()).collect()).unwrap_err();
            assert!(error.contains(diagnostic), "{arguments:?}: {error}");
        }
    }

    #[test]
    fn reads_back_a_strategy() {
        for arguments in [&["strategy"][..], &["strategy", "--help"]] {
            assert_eq!(
                run(arguments.iter().map(|&a| a.to_owned()).collect()),
                Ok(())
            );
        }
    }

    #[test]
    fn parses_counts_at_native_boundaries() {
        assert_eq!(parse_count("0", "--lookahead"), Ok(0));
        assert_eq!(
            parse_count(&usize::MAX.to_string(), "--lookahead"),
            Ok(usize::MAX)
        );
        assert!(parse_count(&format!("{}0", usize::MAX), "--lookahead").is_err());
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
