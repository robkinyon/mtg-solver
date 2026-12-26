mod best_of;
mod bounds;
mod card_catalog;
mod comparison;
mod deck_file;
mod goldfish_sample;
mod monte_carlo;
mod progress;
mod shard;

use dafny_generated::NativeMap::memory;
use dafny_generated::{CardCatalog, DealAnalysis, Decks, Lookahead, MatchAnalysis, Mana, MatchPlay};
use dafny_runtime::Rc;
use dafny_runtime::{DafnyInt, Object, Sequence};
use deck_file::DeckList;
use std::collections::HashSet;
use std::io::{self, IsTerminal};
use std::process::ExitCode;

// The solver's states are many small allocations made across threads, where
// jemalloc is faster than the system allocator.
#[global_allocator]
static ALLOCATOR: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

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

/// MTG_MAX_RAM, set by resource_limits.py, limits resident memory in bytes. Zero,
/// or no value, leaves it unlimited. A run that cannot meet the limit stops with
/// a status of its own.
fn guard_memory() -> Result<usize, String> {
    let limit = match std::env::var("MTG_MAX_RAM") {
        Ok(value) if !value.is_empty() => parse_count(&value, "MTG_MAX_RAM")?,
        _ => 0,
    };
    if limit > 0 {
        memory::guard(limit as u64, |message| {
            eprintln!("{message}");
            std::process::exit(3);
        });
    }
    Ok(limit)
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
    if arguments
        .first()
        .is_some_and(|argument| argument == "decklist")
    {
        const USAGE: &str = "Usage: dafny-cli decklist --deck FILE";
        if arguments.len() == 2 && (arguments[1] == "--help" || arguments[1] == "-h") {
            eprintln!("{USAGE}");
            return Ok(());
        }
        let path = file_argument(&arguments[1..], "--deck", USAGE)?.ok_or(USAGE)?;
        let deck = DeckList::read(path);
        let (_, card_names) = load_cards(std::slice::from_ref(&deck))?;
        let counts = deck.counts(&card_names)?;
        for (name, count) in card_names.iter().zip(counts) {
            if count > 0 {
                println!("{count} {name}");
            }
        }
        return Ok(());
    }
    let command = match arguments.first().map(String::as_str) {
        Some("match") => "match",
        Some("montecarlo") => "montecarlo",
        _ => "",
    };
    let sampled = command == "montecarlo";
    let arguments = &arguments[usize::from(!command.is_empty())..];
    // Sampling takes one deck or two, as its deck options say.
    let match_mode = command == "match" || sampled && !arguments.iter().any(|a| a == "--deck");
    let deck_options: &[&str] = if match_mode {
        &["--deck-a", "--deck-b"]
    } else {
        &["--deck"]
    };
    if arguments.len() == 1 && (arguments[0] == "--help" || arguments[0] == "-h") {
        print_usage(command);
        return Ok(());
    }

    let memory = guard_memory()?;
    let mut lookahead = None;
    let mut paths = std::collections::HashMap::new();
    let mut max_states = None;
    let [mut error_bar, mut confidence, mut seed] = [None; 3];
    let mut shards = shard::Options::default();
    let mut best_of = None;
    let mut progress_requested = false;
    let mut check_reference = false;
    let mut json_output = false;
    let mut index = 0;
    while index < arguments.len() {
        let option = &arguments[index];
        if !option.starts_with('-') {
            return Err(unexpected_argument(option, &deck_options.join(" and ")));
        }
        if option == "--progress" || option == "--check-reference" && !sampled || option == "--json"
        {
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
            || deck_options.contains(&option.as_str())
            || match_mode && (option == "--strategy-a" || option == "--strategy-b")
            || sampled
                && match_mode
                && (option == "--compare-deck"
                    || option == "--compare-strategy"
                    || best_of::OPTIONS.contains(&option.as_str()))
        {
            let path = arguments
                .get(index + 1)
                .filter(|path| !path.is_empty())
                .ok_or_else(|| format!("{option} requires a file"))?;
            if paths.insert(option.as_str(), path.as_str()).is_some() {
                return Err(format!("{option} was specified more than once"));
            }
            index += 2;
            continue;
        }
        if option == "--max-states" && !sampled {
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
        if option == "--plan" && sampled {
            shards.plan = true;
            index += 1;
            continue;
        }
        if option == "--merge" && sampled {
            let path = arguments
                .get(index + 1)
                .filter(|path| !path.is_empty())
                .ok_or("--merge requires one file")?;
            shards.merge.push(path.as_str());
            index += 2;
            continue;
        }
        if let Some(target) = match option.as_str() {
            "--errorbar" if sampled => Some(&mut error_bar),
            "--confidence" if sampled => Some(&mut confidence),
            "--seed" if sampled => Some(&mut seed),
            "--from-game" if sampled => Some(&mut shards.from),
            "--games" if sampled => Some(&mut shards.games),
            "--best-of" if sampled && match_mode => Some(&mut best_of),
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
            print_usage(command);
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

    let mut deck_files = deck_options
        .iter()
        .map(|option| {
            paths
                .get(option)
                .ok_or_else(|| format!("{option} is required."))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let sample = if sampled {
        let (Some(error_bar), Some(confidence)) = (error_bar, confidence) else {
            return Err("montecarlo requires --errorbar and --confidence.".to_owned());
        };
        shards.check(seed)?;
        Some(monte_carlo::Sampling::parse(error_bar, confidence, seed)?)
    } else {
        None
    };
    // A comparison's variant of deck A takes a third seat of counts.
    let compared = ["--compare-deck", "--compare-strategy"]
        .iter()
        .any(|option| paths.contains_key(option));
    if compared {
        let path = paths.get("--compare-deck").or(paths.get("--deck-a"));
        deck_files.push(path.ok_or("--deck-a is required.")?);
    }
    // A match of several games samples the sideboarded pairing in two more seats.
    let games = best_of::match_length(best_of, &paths)?;
    if games > 0 {
        for (option, own) in [
            ("--sideboarded-deck-a", "--deck-a"),
            ("--sideboarded-deck-b", "--deck-b"),
        ] {
            let path = paths.get(option).or(paths.get(own));
            deck_files.push(path.ok_or_else(|| format!("{own} is required."))?);
        }
    }
    let seats = deck_files.len();
    let decks: Vec<_> = deck_files
        .into_iter()
        .map(|path| DeckList::read(path))
        .collect();
    let (definitions, card_names) = load_cards(&decks)?;
    let card_count = card_names.len();
    let mut counts = vec![0_usize; seats * card_count];
    for (seat, deck) in decks.iter().enumerate() {
        let loaded = deck.counts(&card_names)?;
        let start = seat * card_count;
        counts[start..start + card_count].copy_from_slice(&loaded);
    }
    if games > 0 {
        for (seat, option) in ["--sideboarded-deck-a", "--sideboarded-deck-b"]
            .into_iter()
            .enumerate()
        {
            if paths.contains_key(option) {
                decks[seat].check_sideboarded(&decks[seat + 2])?;
            }
        }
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
        if (0..seats).all(|seat| counts[seat * card_count + i] == 0) {
            continue;
        }
        active_definitions.push(definitions.get_usize(i));
        for (seat, active) in active_counts.iter_mut().enumerate() {
            active.push(counts[seat * card_count + i]);
        }
    }
    // A mill is dealt after the turn it happens in, so nothing may read the graveyard before then.
    for seat in 0..seats {
        let named = (0..card_count).filter(|i| counts[seat * card_count + i] > 0);
        let traits: Vec<_> = named
            .map(|i| definitions.get_usize(i).traits().clone())
            .collect();
        let zero = DafnyInt::from(0);
        let returns = traits.iter().any(|traits| {
            *traits.returnCreature() > zero
                || *traits.returnPermanent() > zero
                || *traits.returnInstant() > zero
                || *traits.returnAny() > zero
                || *traits.recur().generic() > zero
                || *traits.recur().colored() != Mana::_default::EmptyMana()
                || *traits.reanimate().generic() > zero
                || *traits.reanimate().colored() != Mana::_default::EmptyMana()
        });
        if returns && traits.iter().any(|traits| *traits.mill() > zero) {
            return Err("A deck cannot mix milling with returning cards from the graveyard.".into());
        }
    }
    let budget = bounds::state_budget(max_states, memory)?;
    let policy = card_catalog::load_strategy(paths.get("--strategy").copied())?;
    // A seat's own file replaces the shared one for that player.
    let seat_policy = |option| match paths.get(option) {
        Some(path) => card_catalog::load_strategy(Some(path)),
        None => Ok(policy.clone()),
    };
    let seat_a = seat_policy("--strategy-a")?;
    let seat_b = seat_policy("--strategy-b")?;
    let mut variant = Rc::new(MatchPlay::Seats::Seats {
        a: match paths.get("--compare-strategy") {
            Some(path) => card_catalog::load_strategy(Some(path))?,
            None => seat_a.clone(),
        },
        b: seat_b.clone(),
        aList: Sequence::from_array_owned(Vec::new()),
        bList: Sequence::from_array_owned(Vec::new()),
        aOwn: Sequence::from_array_owned(Vec::new()),
        bOwn: Sequence::from_array_owned(Vec::new()),
    });
    let later_policy = |option, own| -> Result<Rc<dafny_generated::TurnEngine::Strategy>, String> {
        match paths.get(option) {
            Some(path) => card_catalog::load_strategy(Some(path)),
            None => Ok(Rc::clone(own)),
        }
    };
    let mut sideboarded = Rc::new(MatchPlay::Seats::Seats {
        a: later_policy("--sideboarded-strategy-a", &seat_a)?,
        b: later_policy("--sideboarded-strategy-b", &seat_b)?,
        aList: Sequence::from_array_owned(Vec::new()),
        bList: Sequence::from_array_owned(Vec::new()),
        aOwn: Sequence::from_array_owned(Vec::new()),
        bOwn: Sequence::from_array_owned(Vec::new()),
    });
    let mut players = Rc::new(MatchPlay::Seats::Seats {
        a: seat_a,
        b: seat_b,
        aList: Sequence::from_array_owned(Vec::new()),
        bList: Sequence::from_array_owned(Vec::new()),
        aOwn: Sequence::from_array_owned(Vec::new()),
        bOwn: Sequence::from_array_owned(Vec::new()),
    });
    let cards =
        CardCatalog::_default::BuildCatalog(&Sequence::from_array_owned(active_definitions));
    let life = DafnyInt::from(20_usize);
    let lookahead = lookahead.map(DafnyInt::from);
    if let Some(lookahead) = &lookahead {
        players = MatchPlay::_default::WithLookahead(&players, lookahead);
        variant = MatchPlay::_default::WithLookahead(&variant, lookahead);
        sideboarded = MatchPlay::_default::WithLookahead(&sideboarded, lookahead);
    }
    let lookahead = lookahead.unwrap_or_else(|| policy.lookahead().clone());
    if let Some(sample) = sample {
        let show = progress_requested || io::stderr().is_terminal();
        let decks: Vec<_> = active_counts.iter().map(|c| deck_counts(c)).collect();
        let job = if games > 0 {
            let pairing = |at: usize, seats| best_of::Pairing {
                a: &decks[at],
                b: &decks[at + 1],
                seats,
            };
            let (first, later) = (pairing(0, &players), pairing(2, &sideboarded));
            best_of::best_of_job(&sample, games, first, later, &cards)
        } else if compared {
            let comparison = comparison::Comparison {
                a: &decks[0],
                other: &decks[2],
                b: &decks[1],
                cards: &cards,
                seats: &players,
                variant: &variant,
            };
            comparison::comparison_job(&sample, comparison)
        } else if match_mode {
            monte_carlo::match_job(&sample, &decks[0], &decks[1], &cards, &players)
        } else {
            goldfish_sample::goldfish_job(
                &sample,
                &decks[0],
                &cards,
                &policy,
                &lookahead,
                deck_size - 7.min(deck_size) + 1,
                deck_size + 2,
            )
        };
        return monte_carlo::with_runner(show, |runner| {
            if !shards.requested() {
                print!("{}", job.run(runner, json_output));
                return Ok(());
            }
            let identity = shard::identity(&job, &sample, &card_names, &counts)?;
            print!("{}", shards.run(job, &identity, runner, json_output)?);
            Ok(())
        });
    }
    let hands: Vec<&[usize]> = active_counts.iter().map(Vec::as_slice).collect();
    memory::expect(7, &hands);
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
    const USAGE: &str = "Usage: dafny-cli strategy [--strategy FILE]";
    if matches!(arguments, [help] if help == "--help" || help == "-h") {
        eprintln!("{USAGE}");
        return Ok(());
    }
    let path = file_argument(arguments, "--strategy", USAGE)?;
    let policy = card_catalog::load_strategy(path)?;
    print!("{}", card_catalog::describe_strategy(&policy));
    Ok(())
}

/// Read a subcommand's only argument, a named file, which may be absent.
fn file_argument<'a>(
    arguments: &'a [String],
    option: &str,
    usage: &str,
) -> Result<Option<&'a str>, String> {
    let (path, rest) = match arguments {
        [name, path, rest @ ..] if name == option && !path.is_empty() => {
            (Some(path.as_str()), rest)
        }
        _ => (None, arguments),
    };
    match rest.first() {
        None => Ok(path),
        Some(argument) if !argument.starts_with('-') => Err(unexpected_argument(argument, option)),
        Some(_) => Err(usage.to_owned()),
    }
}

/// Files are always named, so a bare argument is a mistake.
fn unexpected_argument(argument: &str, options: &str) -> String {
    format!("Unexpected argument '{argument}'. Name deck and strategy files with options: use {options}.")
}

/// The catalog definitions the decks name, in canonical order, with their printed names.
fn load_cards(
    decks: &[DeckList],
) -> Result<(Sequence<Rc<CardCatalog::CardDefinition>>, Vec<String>), String> {
    let mut wanted = HashSet::new();
    for deck in decks {
        deck.add_names(&mut wanted);
    }
    let definitions = card_catalog::load_definitions(Some(&wanted))?;
    let names = definitions
        .iter()
        .map(|card| card_catalog::text(card.name()))
        .collect();
    Ok((definitions, names))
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
fn print_usage(command: &str) {
    match command {
        "match" => {
            eprintln!("Usage: dafny-cli match [--progress] [--check-reference] [--json] [--strategy FILE] [--strategy-a FILE] [--strategy-b FILE] [--lookahead TURNS] [--max-states COUNT] --deck-a FILE --deck-b FILE");
            eprintln!("Use dafny-cli montecarlo --help to estimate by sampling instead.");
        }
        "montecarlo" => {
            eprintln!("Usage: dafny-cli montecarlo [--progress] [--json] [--seed N] [--strategy FILE] [--lookahead TURNS] --errorbar POINTS --confidence PERCENT --deck FILE");
            eprintln!("       dafny-cli montecarlo [--progress] [--json] [--seed N] [--strategy FILE] [--strategy-a FILE] [--strategy-b FILE] [--compare-deck FILE] [--compare-strategy FILE] [--lookahead TURNS] --errorbar POINTS --confidence PERCENT --deck-a FILE --deck-b FILE");
            eprintln!("       dafny-cli montecarlo --best-of GAMES [--sideboarded-deck-a FILE] [--sideboarded-deck-b FILE] [--sideboarded-strategy-a FILE] [--sideboarded-strategy-b FILE] [OPTIONS] --errorbar POINTS --confidence PERCENT --deck-a FILE --deck-b FILE");
            eprintln!("--compare-deck or --compare-strategy changes deck A, and reports the difference in its win rate.");
            eprintln!("--best-of 3, 5, 7 or 9 also reports the chance of winning a match. Games after the first use --sideboarded-deck-a, --sideboarded-deck-b, --sideboarded-strategy-a and --sideboarded-strategy-b, where given.");
            eprintln!("To split a run across machines, with --seed N: --plan lists the games still to play, --from-game N --games COUNT plays some and prints their counts, and --merge FILE (repeated) combines them.");
        }
        _ => {
            eprintln!("Usage: dafny-cli [--progress] [--check-reference] [--json] [--strategy FILE] [--lookahead TURNS] [--max-states COUNT] --deck FILE");
            eprintln!("Use dafny-cli match --help for two-deck options.");
            eprintln!("Use dafny-cli montecarlo --help to estimate by sampling.");
            eprintln!("Use dafny-cli decklist --deck FILE to validate and normalize a decklist.");
            eprintln!(
                "Use dafny-cli strategy [--strategy FILE] to read a strategy in plain language."
            );
        }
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
            (&["decklist", "--deck"], "Usage: dafny-cli decklist"),
            (&["decklist", "--deck", ""], "Usage: dafny-cli decklist"),
            (&["decklist", "a.txt"], "use --deck."),
            (&["decklist", "--deck", "a.txt", "b.txt"], "use --deck."),
            (&["decklist", "--deck", "absent.txt"], "absent.txt"),
            (&["--deck", "absent.txt"], "absent.txt"),
            (&["absent.txt"], "use --deck."),
            (&[], "--deck is required."),
            (&["match", "a", "b"], "use --deck-a and --deck-b."),
            (&["match", "--deck-a", "a"], "--deck-b is required."),
            (&["match", "--errorbar", "1"], "Unknown option '--errorbar'"),
            (
                &["montecarlo", "--max-states", "5"],
                "Unknown option '--max-states'",
            ),
            (
                &["montecarlo", "--check-reference"],
                "Unknown option '--check-reference'",
            ),
            (
                &["montecarlo", "--deck-a", "a", "--deck-b", "b"],
                "requires --errorbar and --confidence",
            ),
            (&["montecarlo", "--merge"], "--merge requires one file"),
            (&["--strategy-a", "a"], "Unknown option '--strategy-a'"),
            (&["match", "--strategy-b"], "--strategy-b requires a file"),
            (
                &["match", "--strategy-a", "a", "--strategy-a", "b"],
                "--strategy-a was specified more than once",
            ),
            (&["strategy", "a", "b"], "use --strategy."),
            (&["strategy", "--other"], "Usage: dafny-cli strategy"),
            (&["strategy", "--strategy", "absent.toml"], "absent.toml"),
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
