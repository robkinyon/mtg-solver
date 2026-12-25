//! A state budget can leave deals unresolved. Each count is then a proven lower
//! bound, and adding the unresolved deals gives the upper bound.

use dafny_generated::{DealAnalysis, MatchAnalysis};
use dafny_runtime::{DafnyInt, Rc};

/// Read the budget from --max-states, else MTG_MAX_STATES. Zero means unlimited,
/// which a memory limit, if not zero, caps at more states than could fit.
pub fn state_budget(option: Option<&str>, memory: usize) -> Result<DafnyInt, String> {
    let (name, value) = match option {
        Some(value) => ("--max-states", Some(value.to_owned())),
        None => ("MTG_MAX_STATES", std::env::var("MTG_MAX_STATES").ok()),
    };
    let count = value
        .filter(|value| !value.is_empty())
        .map_or(Ok(0), |value| crate::parse_count(&value, name))?;
    Ok(DafnyInt::from(if count == 0 && memory > 0 {
        (memory / 1024).max(1)
    } else {
        count
    }))
}

fn zero(value: &DafnyInt) -> bool {
    *value == DafnyInt::from(0_usize)
}

/// Round a percentage down or up to hundredths, so that a printed range stays proven.
fn format_bound(numerator: &DafnyInt, denominator: &DafnyInt, up: bool) -> String {
    let mut scaled = numerator.clone() * DafnyInt::from(10_000_usize);
    if up {
        scaled = scaled + denominator.clone() - DafnyInt::from(1_usize);
    }
    let units: usize = (scaled / denominator.clone()).into();
    format!("{}.{:02}%", units / 100, units % 100)
}

fn format_range(count: &DafnyInt, unknown: &DafnyInt, total: &DafnyInt) -> String {
    format!(
        "{} to {}",
        format_bound(count, total, false),
        format_bound(&(count.clone() + unknown.clone()), total, true)
    )
}

fn sum(first: &DafnyInt, second: &DafnyInt) -> DafnyInt {
    first.clone() + second.clone()
}

fn match_total(wins: &MatchAnalysis::MatchWins, unknown: &DafnyInt) -> DafnyInt {
    wins.a().clone() + wins.b().clone() + unknown.clone()
}

/// Print the match report, unless its comparison with the reference failed.
pub fn report_match(
    verified: Result<(), String>,
    result: &MatchAnalysis::Matchup,
    a_unknown: &DafnyInt,
    b_unknown: &DafnyInt,
    budget: &DafnyInt,
    json_output: bool,
) -> Result<(), String> {
    verified?;
    if json_output {
        print_match_json(result, a_unknown, b_unknown);
    } else if !zero(a_unknown) || !zero(b_unknown) {
        print_match_bounds(result, a_unknown, b_unknown, budget);
    } else {
        crate::print_match(result);
    }
    Ok(())
}

/// Report each seating and their average as ranges.
fn print_match_bounds(
    result: &MatchAnalysis::Matchup,
    a_unknown: &DafnyInt,
    b_unknown: &DafnyInt,
    budget: &DafnyInt,
) {
    let (a_starts, b_starts) = (result.aStarts(), result.bStarts());
    let total = match_total(a_starts, a_unknown);
    println!("Complete deal pairs per seating: {total:?}");
    println!("State budget: {budget:?} per layer");
    let line = |label: &str, a: &DafnyInt, b: &DafnyInt, unknown: &DafnyInt, total: &DafnyInt| {
        println!(
            "{label}: A {}, B {}, unknown {}",
            format_range(a, unknown, total),
            format_range(b, unknown, total),
            format_bound(unknown, total, true)
        );
    };
    line(
        "A on the play",
        a_starts.a(),
        a_starts.b(),
        a_unknown,
        &total,
    );
    line(
        "B on the play",
        b_starts.a(),
        b_starts.b(),
        b_unknown,
        &total,
    );
    line(
        "Average",
        &sum(a_starts.a(), b_starts.a()),
        &sum(a_starts.b(), b_starts.b()),
        &sum(a_unknown, b_unknown),
        &sum(&total, &total),
    );
}

/// Export exact counts, adding the unresolved deals of any seating that has them.
fn print_match_json(result: &MatchAnalysis::Matchup, a_unknown: &DafnyInt, b_unknown: &DafnyInt) {
    let seating = |wins: &MatchAnalysis::MatchWins, unknown: &DafnyInt| {
        let rest = if zero(unknown) {
            String::new()
        } else {
            format!(",\"unknown\":\"{unknown:?}\"")
        };
        format!(
            "{{\"a_wins\":\"{:?}\",\"b_wins\":\"{:?}\"{rest}}}",
            wins.a(),
            wins.b()
        )
    };
    println!(
        "{{\"deals_per_seating\":\"{:?}\",\"a_on_play\":{},\"b_on_play\":{}}}",
        match_total(result.aStarts(), a_unknown),
        seating(result.aStarts(), a_unknown),
        seating(result.bStarts(), b_unknown)
    );
}

/// The reference counts are exact, so each must fall within the solver's range.
/// With nothing unknown, that means equality.
fn within(count: &DafnyInt, unknown: &DafnyInt, exact: &DafnyInt) -> bool {
    count <= exact && *exact <= sum(count, unknown)
}

pub fn check_match(
    result: &MatchAnalysis::Matchup,
    a_unknown: &DafnyInt,
    b_unknown: &DafnyInt,
    reference: &MatchAnalysis::Matchup,
) -> Result<(), String> {
    let seating =
        |wins: &MatchAnalysis::MatchWins, unknown: &DafnyInt, exact: &MatchAnalysis::MatchWins| {
            within(wins.a(), unknown, exact.a()) && within(wins.b(), unknown, exact.b())
        };
    let agrees = seating(result.aStarts(), a_unknown, reference.aStarts())
        && seating(result.bStarts(), b_unknown, reference.bStarts());
    agrees.then_some(()).ok_or_else(|| {
        "Exact match counts differ between forward and reference solvers.".to_owned()
    })
}

/// Print the goldfish report, unless its comparison with the reference failed.
#[allow(clippy::too_many_arguments)]
pub fn report_goldfish(
    verified: Result<(), String>,
    header: &str,
    distribution: &Rc<DealAnalysis::OutcomeCounts>,
    unknown: &DafnyInt,
    budget: &DafnyInt,
    json_output: bool,
    final_turn: usize,
) -> Result<(), String> {
    verified?;
    let total = sum(distribution.processed(), unknown);
    if json_output {
        let turns = distribution
            .turnCounts()
            .iter()
            .map(|value| format!("\"{value:?}\""))
            .collect::<Vec<_>>()
            .join(",");
        let rest = if zero(unknown) {
            String::new()
        } else {
            format!(",\"unknown\":\"{unknown:?}\"")
        };
        println!(
            "{{\"deals\":\"{total:?}\",\"turns\":[{turns}],\"exhausted\":\"{:?}\"{rest}}}",
            distribution.exhausted()
        );
        return Ok(());
    }
    print!("{header}");
    println!(
        "Complete deals processed: {}",
        crate::format_deal_count(&total)
    );
    if !zero(unknown) {
        print_goldfish_bounds(distribution, unknown, budget, final_turn);
        return Ok(());
    }
    let probabilities = DealAnalysis::_default::NormalizeOutcomeCounts(distribution);
    for turn in 1..=final_turn {
        crate::print_bucket(&probabilities, turn, &format!("Turn {turn}"), false);
    }
    crate::print_bucket(
        &probabilities,
        probabilities.turnNumerators().cardinality_usize(),
        "Exhausted",
        true,
    );
    Ok(())
}

/// Report winning turns as ranges. An unresolved deal may belong to any turn or
/// to exhaustion, including a turn with no deal counted yet.
fn print_goldfish_bounds(
    distribution: &DealAnalysis::OutcomeCounts,
    unknown: &DafnyInt,
    budget: &DafnyInt,
    final_turn: usize,
) {
    let total = sum(distribution.processed(), unknown);
    println!("State budget: {budget:?} per layer");
    for (turn, count) in distribution
        .turnCounts()
        .iter()
        .enumerate()
        .take(final_turn + 1)
    {
        if !zero(&count) {
            println!("Turn {turn}: {}", format_range(&count, unknown, &total));
        }
    }
    println!(
        "Exhausted: {}",
        format_range(distribution.exhausted(), unknown, &total)
    );
    println!("Unknown: {}", format_bound(unknown, &total, true));
}

pub fn check_goldfish(
    distribution: &DealAnalysis::OutcomeCounts,
    unknown: &DafnyInt,
    reference: &DealAnalysis::OutcomeCounts,
) -> Result<(), String> {
    let agrees = distribution
        .turnCounts()
        .iter()
        .zip(reference.turnCounts().iter())
        .all(|(count, exact)| within(&count, unknown, &exact))
        && within(distribution.exhausted(), unknown, reference.exhausted());
    agrees.then_some(()).ok_or_else(|| {
        "Exact goldfish counts differ between forward and reference solvers.".to_owned()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dafny_runtime::Sequence;
    use MatchAnalysis::{MatchWins, Matchup};

    fn number(value: usize) -> DafnyInt {
        DafnyInt::from(value)
    }

    fn matchup(a: usize) -> Matchup {
        let wins = |a: usize| {
            Rc::new(MatchWins::MatchWins {
                a: number(a),
                b: number(1),
            })
        };
        Matchup::Matchup {
            aStarts: wins(a),
            bStarts: wins(1),
        }
    }

    fn counts(exhausted: usize) -> Rc<DealAnalysis::OutcomeCounts> {
        Rc::new(DealAnalysis::OutcomeCounts::OutcomeCounts {
            turnCounts: Sequence::from_array_owned(vec![number(1)]),
            exhausted: number(exhausted),
            processed: number(exhausted + 1),
        })
    }

    #[test]
    fn bounds_round_outward() {
        assert_eq!(format_bound(&number(1), &number(3), false), "33.33%");
        assert_eq!(format_bound(&number(1), &number(3), true), "33.34%");
    }

    #[test]
    fn a_reference_outside_the_range_fails_and_suppresses_the_report() {
        let (none, one) = (number(0), number(1));
        assert!(check_match(&matchup(1), &one, &none, &matchup(2)).is_ok());
        assert!(check_match(&matchup(1), &one, &none, &matchup(3)).is_err());
        assert!(check_goldfish(&counts(2), &none, &counts(2)).is_ok());
        assert!(check_goldfish(&counts(2), &none, &counts(1)).is_err());
        let failed = || Err("disagreement".to_owned());
        assert_eq!(
            report_match(failed(), &matchup(1), &none, &none, &none, false),
            failed()
        );
        assert_eq!(
            report_goldfish(failed(), "", &counts(1), &none, &none, false, 1),
            failed()
        );
    }
}
