//! Paired comparison: an original and a variant of deck A (other cards or another
//! strategy) play the same opponent on the same shuffles. A pair counts only when
//! one of the two wins it, so the rarer that is, the fewer pairs are needed.
//!
//! For each seating the chance that only the variant wins and the chance that
//! only the original wins get exact binomial intervals, and their difference is
//! the difference of the win rates. A pilot of separate games chooses the number
//! of pairs, which affects how narrow the intervals are but not their validity.

use crate::monte_carlo::{clopper_pearson, games_needed, upper_limit, Interval, Job, Sampling};
use dafny_generated::{Decks, MatchPlay, MatchSample, TurnEngine};
use dafny_runtime::{DafnyInt, Rc, Sequence};

/// Each seating's tally is four counts, followed by the games actually played.
const SEATING_COUNTS: usize = 4;
const PLAYED: usize = 2 * SEATING_COUNTS;

/// What one seating's pairs showed.
#[derive(Clone, Copy, Default)]
struct Tally {
    original_wins: usize,
    variant_wins: usize,
    gained: usize,
    lost: usize,
}

impl Tally {
    /// Read a seating's tally from the counts.
    fn of(counts: &[usize], seating: usize) -> Tally {
        let c = &counts[seating * SEATING_COUNTS..];
        Tally {
            original_wins: c[0],
            variant_wins: c[1],
            gained: c[2],
            lost: c[3],
        }
    }

    fn plus(self, other: Tally) -> Tally {
        Tally {
            original_wins: self.original_wins + other.original_wins,
            variant_wins: self.variant_wins + other.variant_wins,
            gained: self.gained + other.gained,
            lost: self.lost + other.lost,
        }
    }

    /// The difference's interval: the gained share less the lost share.
    fn difference(self, pairs: usize, tail: f64) -> Interval {
        let gained = clopper_pearson(self.gained, pairs, tail);
        let lost = clopper_pearson(self.lost, pairs, tail);
        Interval {
            low: gained.low - lost.high,
            high: gained.high - lost.low,
        }
    }
}

/// The two arrangements of one comparison.
pub struct Comparison<'a> {
    pub a: &'a Rc<Decks::Deck>,
    pub other: &'a Rc<Decks::Deck>,
    pub b: &'a Rc<Decks::Deck>,
    pub cards: &'a Sequence<Rc<TurnEngine::EngineCard>>,
    pub seats: &'a Rc<MatchPlay::Seats>,
    pub variant: &'a Rc<MatchPlay::Seats>,
}

impl Comparison<'_> {
    /// Play pairs, adding to the counts. A pair's seating is its number's parity.
    fn play(&self, seed: u64, from: usize, to: usize, counts: &mut [usize]) {
        let games = MatchSample::_default::PlayPairedGames(
            self.a,
            self.other,
            self.b,
            &DafnyInt::from(7_usize),
            &DafnyInt::from(20_usize),
            self.cards,
            self.seats,
            self.variant,
            &DafnyInt::from(seed as usize),
            &DafnyInt::from(from),
            &DafnyInt::from(to - from),
        );
        let zero = DafnyInt::from(0_usize);
        for (number, game) in (from..to).zip(games.iter()) {
            counts[PLAYED] += 1 + usize::from(*game.replayed());
            let (original, variant) = (game.original() == &zero, game.variant() == &zero);
            let seating = &mut counts[number % 2 * SEATING_COUNTS..];
            seating[0] += usize::from(original);
            seating[1] += usize::from(variant);
            seating[2] += usize::from(variant && !original);
            seating[3] += usize::from(original && !variant);
        }
    }
}

struct Outcome {
    pilot: usize,
    pairs: usize,
    played: usize,
    independent: usize,
    seatings: [Tally; 2],
}

/// The share of a failed pilot bound. It only risks wider intervals than asked.
const PILOT_TAIL: f64 = 0.005;

/// A pilot fixes the number of pairs, and then they are played.
pub fn comparison_job<'a>(sampling: &'a Sampling, comparison: Comparison<'a>) -> Job<'a> {
    // Eight interval sides: two seatings, two counts, two limits.
    let tail = sampling.tail(8);
    // Each of two separate estimates would need half the half-width. That many
    // pairs also suffice whatever the games turn out to be.
    let each = games_needed(sampling.half_width / 2.0, tail, 1.0);
    let pilot = each.min(100.max(each / 20));
    let pairs_after = move |counts: &[usize]| {
        let share = (0..2)
            .map(|seating| Tally::of(counts, seating))
            .map(|seen| upper_limit(seen.gained + seen.lost, pilot, PILOT_TAIL))
            .fold(0.0, f64::max);
        games_needed(sampling.half_width / 2.0, tail, share)
    };
    Job {
        mode: "paired",
        strategies: format!("{:?} {:?}", comparison.seats, comparison.variant),
        width: PLAYED + 1,
        stages: 2,
        stage: Box::new(move |done| {
            match done.first() {
            None => (0, 2 * pilot, format!(
                "Paired comparison for differences within ±{} points at {}% joint confidence. Seed {}.\nPilot: {pilot} pairs per seating.\n",
                sampling.half_width, sampling.confidence, sampling.seed
            )),
            Some(counts) => {
                let pairs = pairs_after(counts);
                (2 * pilot, 2 * pairs, format!(
                    "Monte Carlo: {pairs} pairs per seating, {} in total.\n",
                    2 * pairs
                ))
            }
        }
        }),
        play: Box::new(move |from, to, counts| comparison.play(sampling.seed, from, to, counts)),
        report: Box::new(move |done, json_output| {
            let outcome = Outcome {
                pilot,
                pairs: pairs_after(&done[0]),
                played: done[0][PLAYED] + done[1][PLAYED],
                independent: 4 * each,
                seatings: [Tally::of(&done[1], 0), Tally::of(&done[1], 1)],
            };
            comparison_report(sampling, &outcome, json_output)
        }),
    }
}

/// A difference in percentage points, rounded outward, without a negative zero.
fn points(limits: Interval) -> (f64, f64) {
    let rounded = limits.outward(1e4);
    (rounded.low / 100.0 + 0.0, rounded.high / 100.0 + 0.0)
}

fn comparison_report(sampling: &Sampling, result: &Outcome, json_output: bool) -> String {
    let (pairs, tail) = (result.pairs, sampling.tail(8));
    let [first_counts, second_counts] = result.seatings;
    let first = first_counts.difference(pairs, tail);
    let second = second_counts.difference(pairs, tail);
    // The mean of the limits holds whenever both seatings' intervals do.
    let average = Interval {
        low: (first.low + second.low) / 2.0,
        high: (first.high + second.high) / 2.0,
    };
    let rows = [
        ("a_on_play", "A on the play", first_counts, pairs, first),
        ("b_on_play", "B on the play", second_counts, pairs, second),
        (
            "average",
            "Average",
            first_counts.plus(second_counts),
            2 * pairs,
            average,
        ),
    ];
    if json_output {
        let seatings = rows.map(|(key, _, counts, _, limits)| {
            let (low, high) = points(limits);
            format!(
                "\"{key}\":{{\"original_wins\":\"{}\",\"variant_wins\":\"{}\",\"only_variant_wins\":\"{}\",\"only_original_wins\":\"{}\",\"difference_interval\":[{low},{high}]}}",
                counts.original_wins, counts.variant_wins, counts.gained, counts.lost
            )
        });
        return format!(
            "{{\"pilot_pairs_per_seating\":\"{}\",\"pairs_per_seating\":\"{pairs}\",\"seed\":\"{}\",\"confidence\":{},\"half_width\":{},\"games_played\":\"{}\",\"independent_games\":\"{}\",{}}}\n",
            result.pilot,
            sampling.seed,
            sampling.confidence,
            sampling.half_width,
            result.played,
            result.independent,
            seatings.join(",")
        );
    }
    let mut report = format!(
        "Sampled pairs per seating: {pairs}, after {} pilot pairs; seed {}\n",
        result.pilot, sampling.seed
    );
    let mut wider = false;
    for (_, label, counts, total, limits) in rows {
        let rate =
            |wins: usize| crate::format_percentage(&DafnyInt::from(wins), &DafnyInt::from(total));
        let (low, high) = points(limits);
        wider |= (limits.high - limits.low) / 2.0 > sampling.half_width / 100.0;
        report += &format!(
            "{label}: original {}, variant {}, difference {:+.2} points [{low:+.2}, {high:+.2}]; only the variant won {}, only the original {}\n",
            rate(counts.original_wins),
            rate(counts.variant_wins),
            100.0 * (counts.variant_wins as f64 - counts.original_wins as f64) / total as f64,
            counts.gained,
            counts.lost
        );
    }
    report += &format!(
        "With at least {}% confidence, every interval holds the true difference, variant less original.\n",
        sampling.confidence
    );
    if wider {
        report += &format!(
            "The pilot underestimated how often the two differ: an interval is wider than ±{} points.\n",
            sampling.half_width
        );
    }
    report
        + &format!(
            "Games played: {}. Separate estimates with the same guarantee: {}, {:.1} times as many.\n",
            result.played,
            result.independent,
            result.independent as f64 / result.played as f64
        )
}

#[cfg(test)]
mod tests {
    use super::*;

    // A pilot that saw too few differences leaves a wide interval, and says so.
    #[test]
    fn wide_intervals_are_reported() {
        let differing = Tally {
            original_wins: 50,
            variant_wins: 50,
            gained: 40,
            lost: 40,
        };
        let result = Outcome {
            pilot: 100,
            pairs: 100,
            played: 300,
            independent: 1200,
            seatings: [differing, Tally::default()],
        };
        let sampling = Sampling::parse("1", "95", Some("1")).unwrap();
        let report = comparison_report(&sampling, &result, false);
        for line in [
            "an interval is wider than ±1 points.",
            "Games played: 300. ",
            " 4.0 times as many.",
        ] {
            assert!(report.contains(line), "missing {line:?} in {report}");
        }
    }
}
