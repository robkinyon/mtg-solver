//! Monte Carlo estimates of match win rates, over games sampled by the verified
//! MatchSample module. The number of games is fixed before any is played.

use dafny_generated::{Decks, MatchSample, TurnEngine};
use dafny_runtime::{DafnyInt, Rc, Sequence};
use std::io::Write;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[derive(Debug)]
pub struct Sampling {
    half_width: f64, // percentage points
    confidence: f64, // percent
    seed: u64,
}

fn parse_within(option: &str, text: &str, low: f64, high: f64) -> Result<f64, String> {
    text.parse::<f64>()
        .ok()
        // NaN is in no range.
        .filter(|value| (low..=high).contains(value))
        .ok_or_else(|| format!("{option} must be a number from {low} to {high}, got '{text}'."))
}

impl Sampling {
    /// Read the three sampling options' text. An absent option takes the default.
    pub fn parse(
        half_width: &str,
        confidence: Option<&str>,
        seed: Option<&str>,
    ) -> Result<Self, String> {
        Ok(Sampling {
            // The limits keep the number of games within the solver's 2^32.
            half_width: parse_within("--monte-carlo", half_width, 0.01, 50.0)?,
            confidence: confidence.map_or(Ok(95.0), |text| {
                parse_within("--confidence", text, 50.0, 99.9999)
            })?,
            seed: match seed {
                Some(text) => text.parse().map_err(|_| {
                    format!("--seed must be an integer from 0 to 2^64-1, got '{text}'.")
                })?,
                None => SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map_or(0, |elapsed| elapsed.as_nanos() as u64),
            },
        })
    }

    /// The chance each side of one seating's interval may miss. Two seatings with
    /// two sides each share the total, so all intervals hold together. The small
    /// reduction covers floating-point error in the binomial sums.
    fn tail(&self) -> f64 {
        (1.0 - self.confidence / 100.0) / 4.0 * (1.0 - 1e-4)
    }
}

fn log_factorial(n: usize) -> f64 {
    if n < 16 {
        return (2..=n).map(|i| (i as f64).ln()).sum();
    }
    // Stirling's series, accurate to better than 1e-11 from here on.
    let x = n as f64;
    (x + 0.5) * x.ln() - x + 0.5 * (2.0 * std::f64::consts::PI).ln() + 1.0 / (12.0 * x)
        - 1.0 / (360.0 * x * x * x)
        + 1.0 / (1260.0 * x * x * x * x * x)
}

/// P(X <= k) for X binomial(n, p), where k < n and k/n <= p <= 1. The terms
/// shrink downward from k, so the sum stops once they no longer matter.
fn binomial_at_most(k: usize, n: usize, p: f64) -> f64 {
    if p >= 1.0 {
        return 0.0;
    }
    let mut term = (log_factorial(n) - log_factorial(k) - log_factorial(n - k)
        + k as f64 * p.ln()
        + (n - k) as f64 * (-p).ln_1p())
    .exp();
    let mut sum = term;
    let mut i = k;
    while i > 0 && term > sum * 1e-17 {
        term *= i as f64 / (n - i + 1) as f64 * (1.0 - p) / p;
        sum += term;
        i -= 1;
    }
    sum
}

/// The Clopper-Pearson upper limit for k successes in n trials.
fn upper_limit(k: usize, n: usize, tail: f64) -> f64 {
    if k == n {
        return 1.0;
    }
    let (mut low, mut high) = (k as f64 / n as f64, 1.0);
    for _ in 0..50 {
        let middle = (low + high) / 2.0;
        if binomial_at_most(k, n, middle) > tail {
            low = middle;
        } else {
            high = middle;
        }
    }
    high
}

#[derive(Clone, Copy)]
struct Interval {
    low: f64,
    high: f64,
}

impl Interval {
    fn complement(self) -> Interval {
        Interval {
            low: 1.0 - self.high,
            high: 1.0 - self.low,
        }
    }

    /// Round a fraction outward to a whole number of the given units.
    fn outward(self, units: f64) -> Interval {
        Interval {
            low: (self.low * units).floor(),
            high: (self.high * units).ceil(),
        }
    }
}

/// The exact binomial (Clopper-Pearson) interval. The lower limit mirrors the
/// upper limit of the failures.
fn clopper_pearson(k: usize, n: usize, tail: f64) -> Interval {
    Interval {
        low: 1.0 - upper_limit(n - k, n, tail),
        high: upper_limit(k, n, tail),
    }
}

/// The fewest games, up to the parity of the middle count, whose widest
/// interval, at half successes, has at most the wanted half-width.
fn games_needed(half_width: f64, tail: f64) -> usize {
    let wide = |n: usize| {
        let limits = clopper_pearson(n / 2, n, tail);
        (limits.high - limits.low) / 2.0 > half_width / 100.0
    };
    let (mut low, mut high) = (0, 1);
    while wide(high) {
        (low, high) = (high, 2 * high);
    }
    while low + 1 < high {
        let middle = low + (high - low) / 2;
        if wide(middle) {
            low = middle;
        } else {
            high = middle;
        }
    }
    high
}

fn format_duration(seconds: f64) -> String {
    let whole = seconds.ceil() as u64;
    match whole {
        0..60 => format!("{whole}s"),
        60..3600 => format!("{}m{:02}s", whole / 60, whole % 60),
        _ => format!("{}h{:02}m", whole / 3600, whole / 60 % 60),
    }
}

/// Fix the number of games, say how long they will take, and play them all.
/// `play` plays games `from` up to `to`, adding A's wins to its seating: even
/// games have A on the play.
fn sample_match(
    log: &mut impl Write,
    sampling: &Sampling,
    show: bool,
    workers: usize,
    mut clock: impl FnMut() -> Instant,
    mut play: impl FnMut(usize, usize, &mut [usize; 2]),
) -> (usize, [usize; 2]) {
    let games = games_needed(sampling.half_width, sampling.tail());
    let total = 2 * games;
    let mut wins = [0; 2];
    let _ = writeln!(
        log,
        "Monte Carlo: {games} games per seating, {total} in total, for intervals within ±{} points at {}% joint confidence. Seed {}.",
        sampling.half_width, sampling.confidence, sampling.seed
    );
    // A first batch, large enough to occupy every worker, times the rest.
    let first = total.min(32.max(8 * workers));
    let start = clock();
    play(0, first, &mut wins);
    let _ = writeln!(
        log,
        "Estimated time: {}",
        format_duration((clock() - start).as_secs_f64() * total as f64 / first as f64)
    );
    let (mut done, mut reported) = (first, start);
    loop {
        let now = clock();
        let rate = done as f64 / (now - start).as_secs_f64().max(1e-6);
        if show && (done == total || now - reported >= Duration::from_secs(5)) {
            let left = format_duration((total - done) as f64 / rate);
            let _ = writeln!(log, "Sampling progress: {done}/{total} games, {left} left");
            reported = now;
        }
        if done == total {
            return (games, wins);
        }
        // About two seconds of games, within bounds on the memory a batch holds.
        let batch = (total - done).min(first.max((2.0 * rate).min(16384.0) as usize));
        play(done, done + batch, &mut wins);
        done += batch;
    }
}

/// Report each seating and their average: the observed rates and their intervals.
/// The average's limits are the means of the seatings' limits, so it holds
/// whenever they do.
fn sample_report(sampling: &Sampling, games: usize, wins: [usize; 2], json_output: bool) -> String {
    let first = clopper_pearson(wins[0], games, sampling.tail());
    let second = clopper_pearson(wins[1], games, sampling.tail());
    let average = Interval {
        low: (first.low + second.low) / 2.0,
        high: (first.high + second.high) / 2.0,
    };
    let results = [
        ("a_on_play", "A on the play", wins[0], games, first),
        ("b_on_play", "B on the play", wins[1], games, second),
        ("average", "Average", wins[0] + wins[1], 2 * games, average),
    ];
    if json_output {
        let percent = |limits: Interval| {
            let rounded = limits.outward(1e6);
            format!("[{},{}]", rounded.low / 1e4, rounded.high / 1e4)
        };
        let seatings = results.map(|(key, _, a_wins, total, limits)| {
            format!(
                "\"{key}\":{{\"a_wins\":\"{a_wins}\",\"b_wins\":\"{}\",\"a_interval\":{},\"b_interval\":{}}}",
                total - a_wins,
                percent(limits),
                percent(limits.complement())
            )
        });
        return format!(
            "{{\"games_per_seating\":\"{games}\",\"seed\":\"{}\",\"confidence\":{},\"half_width\":{},{}}}\n",
            sampling.seed,
            sampling.confidence,
            sampling.half_width,
            seatings.join(",")
        );
    }
    let text = |count: usize, total: usize, limits: Interval| {
        let rounded = limits.outward(1e4);
        let (low, high) = (rounded.low as usize, rounded.high as usize);
        format!(
            "{} [{}.{:02}%, {}.{:02}%]",
            crate::format_percentage(&DafnyInt::from(count), &DafnyInt::from(total)),
            low / 100,
            low % 100,
            high / 100,
            high % 100
        )
    };
    let mut report = format!(
        "Sampled games per seating: {games}; seed {}\n",
        sampling.seed
    );
    for (_, label, a_wins, total, limits) in results {
        report += &format!(
            "{label}: A {}, B {}\n",
            text(a_wins, total, limits),
            text(total - a_wins, total, limits.complement())
        );
    }
    report
        + &format!(
            "With at least {}% confidence, every interval holds its true value.\n",
            sampling.confidence
        )
}

/// Play sampled games with the generated solver on every available CPU.
fn match_player<'a>(
    a: &'a Rc<Decks::Deck>,
    b: &'a Rc<Decks::Deck>,
    cards: &'a Sequence<Rc<TurnEngine::EngineCard>>,
    strategy: &'a Rc<TurnEngine::Strategy>,
    lookahead: &'a DafnyInt,
    seed: u64,
) -> impl FnMut(usize, usize, &mut [usize; 2]) + 'a {
    move |from, to, wins| {
        let winners = MatchSample::_default::PlayGames(
            a,
            b,
            &DafnyInt::from(7_usize),
            &DafnyInt::from(20_usize),
            cards,
            strategy,
            lookahead,
            &DafnyInt::from(seed as usize),
            &DafnyInt::from(from),
            &DafnyInt::from(to - from),
        );
        for (game, winner) in (from..to).zip(winners.iter()) {
            if winner == DafnyInt::from(0_usize) {
                wins[game % 2] += 1;
            }
        }
    }
}

/// Estimate the match and report it.
#[allow(clippy::too_many_arguments)]
pub fn run_sample(
    sampling: &Sampling,
    show: bool,
    json_output: bool,
    a: &Rc<Decks::Deck>,
    b: &Rc<Decks::Deck>,
    cards: &Sequence<Rc<TurnEngine::EngineCard>>,
    strategy: &Rc<TurnEngine::Strategy>,
    lookahead: &DafnyInt,
) {
    let workers = std::thread::available_parallelism().map_or(1, |count| count.get());
    let (games, wins) = sample_match(
        &mut std::io::stderr(),
        sampling,
        show,
        workers,
        Instant::now,
        match_player(a, b, cards, strategy, lookahead, sampling.seed),
    );
    print!("{}", sample_report(sampling, games, wins, json_output));
}

#[cfg(test)]
mod tests {
    use super::*;

    // P(X <= k) by summing every term directly.
    fn direct_at_most(k: usize, n: usize, p: f64) -> f64 {
        let (mut sum, mut ways) = (0.0, 1.0);
        for i in 0..=k {
            sum += ways * p.powi(i as i32) * (1.0 - p).powi((n - i) as i32);
            ways *= (n - i) as f64 / (i + 1) as f64;
        }
        sum
    }

    #[test]
    fn binomial_sum_matches_direct_summation() {
        for n in [1, 7, 16, 60] {
            for k in 0..n {
                let low = k as f64 / n as f64;
                for p in [low + 0.001, (low + 1.0) / 2.0, 1.0] {
                    let (got, want) = (binomial_at_most(k, n, p), direct_at_most(k, n, p));
                    assert!(
                        (got - want).abs() <= 1e-10 * want,
                        "{k} {n} {p}: {got} {want}"
                    );
                }
            }
        }
    }

    #[test]
    fn clopper_pearson_known_values() {
        // With no successes the upper limit is 1 - tail^(1/n).
        let none = clopper_pearson(0, 10, 0.025);
        assert_eq!(none.low, 0.0);
        assert!((none.high - (1.0 - 0.025_f64.powf(0.1))).abs() < 1e-12);
        // The published 95% interval for 5 of 10.
        let half = clopper_pearson(5, 10, 0.025);
        assert!((half.low - 0.187086).abs() < 1e-6 && (half.high - 0.812914).abs() < 1e-6);
    }

    // The game count rests on the interval being widest at half successes, and
    // on its size being the first that is narrow enough.
    #[test]
    fn game_count_bounds_every_interval() {
        let width = |k, n, tail| {
            let limits = clopper_pearson(k, n, tail);
            limits.high - limits.low
        };
        for n in [1, 2, 9, 100, 1001] {
            assert!((0..=n).all(|k| width(k, n, 0.0125) <= width(n / 2, n, 0.0125) + 1e-12));
        }
        let tail = Sampling::parse("1", None, None).unwrap().tail();
        let n = games_needed(1.0, tail);
        assert!((11_000..13_000).contains(&n), "{n}");
        assert!(width(n / 2, n, tail) <= 0.02 && width((n - 1) / 2, n - 1, tail) > 0.02);
    }

    #[test]
    fn reads_sampling_options() {
        let parsed = Sampling::parse("0.5", Some("99"), Some("18446744073709551615")).unwrap();
        assert_eq!(
            (parsed.half_width, parsed.confidence, parsed.seed),
            (0.5, 99.0, u64::MAX)
        );
        assert_eq!(Sampling::parse("2", None, None).unwrap().confidence, 95.0);
        for (half_width, confidence, seed) in [
            ("0", None, None),
            ("51", None, None),
            ("NaN", None, None),
            ("x", None, None),
            ("1", Some("49"), None),
            ("1", Some("100"), None),
            ("1", None, Some("-1")),
        ] {
            assert!(Sampling::parse(half_width, confidence, seed).is_err());
        }
    }

    #[test]
    fn formats_durations() {
        for (seconds, want) in [
            (0.2, "1s"),
            (59.0, "59s"),
            (60.0, "1m00s"),
            (3599.0, "59m59s"),
            (3660.0, "1h01m"),
        ] {
            assert_eq!(format_duration(seconds), want);
        }
    }

    // The plan is printed before the games, and every game is played exactly
    // once whatever the speed makes of the batches.
    #[test]
    fn plays_every_game_once() {
        let sampling = Sampling::parse("3", None, Some("9")).unwrap();
        let start = Instant::now();
        let elapsed = std::cell::Cell::new(Duration::ZERO);
        let mut next = 0;
        let mut log = Vec::new();
        let (games, wins) = sample_match(
            &mut log,
            &sampling,
            true,
            2,
            || start + elapsed.get(),
            |from, to, wins| {
                assert_eq!(from, next);
                next = to;
                // A game takes a twentieth of a second.
                elapsed.set(elapsed.get() + Duration::from_millis(50) * (to - from) as u32);
                wins[0] += to - from;
            },
        );
        assert_eq!((next, wins), (2 * games, [2 * games, 0]));
        let log = String::from_utf8(log).unwrap();
        for line in [
            "Monte Carlo: 1426 games per seating, 2852 in total, for intervals within ±3 points at 95% joint confidence. Seed 9.\n",
            "Estimated time: 2m23s\n",
            "Sampling progress: 112/2852 games, 2m17s left\n",
            "Sampling progress: 2852/2852 games, 0s left\n",
        ] {
            assert!(log.contains(line), "missing {line:?} in {log}");
        }
    }
}
