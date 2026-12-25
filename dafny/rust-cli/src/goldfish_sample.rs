//! Sampled estimates for one deck alone: the chance of winning on each turn.

use crate::monte_carlo::{
    clopper_pearson, estimate, games_needed, percent, with_runner, Interval, Runner, Sampling,
};
use dafny_generated::{Decks, MatchSample, TurnEngine};
use dafny_runtime::{DafnyInt, Rc, Sequence};

/// Fix the number of games, play them, and count each outcome up to `exhausted`.
/// Turns go up to `final_turn`.
fn sample_goldfish(
    runner: &mut Runner,
    sampling: &Sampling,
    final_turn: usize,
    exhausted: usize,
    mut play: impl FnMut(usize, usize, &mut [usize]),
) -> (usize, f64, Vec<usize>) {
    // Every turn and exhaustion has an interval with two sides.
    let tail = sampling.tail(2 * (final_turn + 1));
    let games = games_needed(sampling.half_width, tail, 1.0);
    runner.say(format_args!(
        "Monte Carlo: {games} games, for intervals within ±{} points at {}% joint confidence. Seed {}.",
        sampling.half_width, sampling.confidence, sampling.seed
    ));
    let mut counts = vec![0; exhausted + 1];
    runner.play_all(0, games, |from, to| play(from, to, &mut counts));
    (games, tail, counts)
}

fn goldfish_report(
    sampling: &Sampling,
    (games, tail, counts): &(usize, f64, Vec<usize>),
    final_turn: usize,
    json_output: bool,
) -> String {
    let (games, exhausted) = (*games, counts[counts.len() - 1]);
    let limits = |count| clopper_pearson(count, games, *tail);
    let turns = &counts[..=final_turn];
    if json_output {
        let wins: Vec<_> = turns.iter().map(|count| format!("\"{count}\"")).collect();
        // Turn 0 cannot win, so it has no uncertainty.
        let intervals: Vec<_> = std::iter::once(percent(Interval {
            low: 0.0,
            high: 0.0,
        }))
        .chain(turns[1..].iter().map(|&count| percent(limits(count))))
        .collect();
        return format!(
            "{{\"games\":\"{games}\",\"seed\":\"{}\",\"confidence\":{},\"half_width\":{},\"turns\":[{}],\"turn_intervals\":[{}],\"exhausted\":\"{exhausted}\",\"exhausted_interval\":{}}}\n",
            sampling.seed,
            sampling.confidence,
            sampling.half_width,
            wins.join(","),
            intervals.join(","),
            percent(limits(exhausted))
        );
    }
    let mut report = format!("Sampled games: {games}; seed {}\n", sampling.seed);
    for (turn, &count) in turns.iter().enumerate().skip(1) {
        if count > 0 {
            report += &format!("Turn {turn}: {}\n", estimate(count, games, limits(count)));
        }
    }
    report += &format!(
        "Exhausted: {}\n",
        estimate(exhausted, games, limits(exhausted))
    );
    if turns[1..].contains(&0) {
        report += &format!(
            "Turns not listed: at most {:.2}% each\n",
            limits(0).outward(1e4).high / 100.0
        );
    }
    report
        + &format!(
            "With at least {}% confidence, every interval holds its true value.\n",
            sampling.confidence
        )
}

/// Estimate one deck's winning turns and report them.
#[allow(clippy::too_many_arguments)]
pub fn run_goldfish(
    sampling: &Sampling,
    show: bool,
    json_output: bool,
    deck: &Rc<Decks::Deck>,
    cards: &Sequence<Rc<TurnEngine::EngineCard>>,
    policy: &Rc<TurnEngine::Strategy>,
    lookahead: &DafnyInt,
    final_turn: usize,
    exhausted: usize,
) {
    let result = with_runner(show, |runner| {
        sample_goldfish(
            runner,
            sampling,
            final_turn,
            exhausted,
            |from, to, counts| {
                let outcomes = MatchSample::_default::PlayGoldfish(
                    deck,
                    &DafnyInt::from(7_usize),
                    &DafnyInt::from(20_usize),
                    cards,
                    policy,
                    lookahead,
                    &DafnyInt::from(sampling.seed as usize),
                    &DafnyInt::from(from),
                    &DafnyInt::from(to - from),
                );
                for outcome in outcomes.iter() {
                    counts[usize::from(outcome)] += 1;
                }
            },
        )
    });
    print!(
        "{}",
        goldfish_report(sampling, &result, final_turn, json_output)
    );
}
