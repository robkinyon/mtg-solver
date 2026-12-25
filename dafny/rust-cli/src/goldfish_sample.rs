//! Sampled estimates for one deck alone: the chance of winning on each turn.

use crate::monte_carlo::{
    clopper_pearson, estimate, games_needed, percent, Interval, Job, Sampling,
};
use dafny_generated::{Decks, MatchSample, TurnEngine};
use dafny_runtime::{DafnyInt, Rc, Sequence};

fn goldfish_report(
    sampling: &Sampling,
    (games, tail, counts): (usize, f64, &[usize]),
    final_turn: usize,
    json_output: bool,
) -> String {
    let exhausted = counts[counts.len() - 1];
    let limits = |count| clopper_pearson(count, games, tail);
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

/// Estimate the share of each winning turn up to `final_turn` and of
/// exhaustion, whose outcome is `exhausted`.
#[allow(clippy::too_many_arguments)]
pub fn goldfish_job<'a>(
    sampling: &'a Sampling,
    deck: &'a Rc<Decks::Deck>,
    cards: &'a Sequence<Rc<TurnEngine::EngineCard>>,
    policy: &'a Rc<TurnEngine::Strategy>,
    lookahead: &'a DafnyInt,
    final_turn: usize,
    exhausted: usize,
) -> Job<'a> {
    // Every turn and exhaustion has an interval with two sides.
    let tail = sampling.tail(2 * (final_turn + 1));
    let games = games_needed(sampling.half_width, tail, 1.0);
    Job {
        mode: "goldfish",
        strategies: format!("{policy:?} {lookahead:?}"),
        width: exhausted + 1,
        stages: 1,
        stage: Box::new(move |_| {
            (0, games, format!(
                "Monte Carlo: {games} games, for intervals within ±{} points at {}% joint confidence. Seed {}.\n",
                sampling.half_width, sampling.confidence, sampling.seed
            ))
        }),
        play: Box::new(move |from, to, counts| {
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
        }),
        report: Box::new(move |done, json_output| {
            goldfish_report(sampling, (games, tail, &done[0]), final_turn, json_output)
        }),
    }
}
