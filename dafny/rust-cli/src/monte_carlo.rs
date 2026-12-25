//! Monte Carlo estimates of win rates, over games sampled by the verified
//! MatchSample module. The number of games behind an interval is fixed before
//! any of them is played.

use dafny_generated::{Decks, MatchPlay, MatchSample, TurnEngine};
use dafny_runtime::{DafnyInt, Rc, Sequence};
use std::io::Write;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[derive(Debug)]
pub struct Sampling {
    pub(crate) half_width: f64, // percentage points
    pub(crate) confidence: f64, // percent
    pub(crate) seed: u64,
}

fn parse_within(option: &str, text: &str, low: f64, high: f64) -> Result<f64, String> {
    text.parse::<f64>()
        .ok()
        // NaN is in no range.
        .filter(|value| (low..=high).contains(value))
        .ok_or_else(|| format!("{option} must be a number from {low} to {high}, got '{text}'."))
}

impl Sampling {
    /// Read the three sampling options' text. An absent seed takes the clock's.
    pub fn parse(half_width: &str, confidence: &str, seed: Option<&str>) -> Result<Self, String> {
        Ok(Sampling {
            // The limits keep the number of games within the solver's 2^32.
            half_width: parse_within("--errorbar", half_width, 0.01, 50.0)?,
            confidence: parse_within("--confidence", confidence, 50.0, 99.9999)?,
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

    /// The chance one side of one interval may miss, when `sides` of them share
    /// the total so that all hold together. The small reduction covers
    /// floating-point error in the binomial sums.
    pub(crate) fn tail(&self, sides: usize) -> f64 {
        (1.0 - self.confidence / 100.0) / sides as f64 * (1.0 - 1e-4)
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
pub(crate) fn upper_limit(k: usize, n: usize, tail: f64) -> f64 {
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
pub(crate) struct Interval {
    pub(crate) low: f64,
    pub(crate) high: f64,
}

impl Interval {
    pub(crate) fn complement(self) -> Interval {
        Interval {
            low: 1.0 - self.high,
            high: 1.0 - self.low,
        }
    }

    /// Round a fraction outward to a whole number of the given units.
    pub(crate) fn outward(self, units: f64) -> Interval {
        Interval {
            low: (self.low * units).floor(),
            high: (self.high * units).ceil(),
        }
    }
}

/// The exact binomial (Clopper-Pearson) interval. The lower limit mirrors the
/// upper limit of the failures.
pub(crate) fn clopper_pearson(k: usize, n: usize, tail: f64) -> Interval {
    Interval {
        low: 1.0 - upper_limit(n - k, n, tail),
        high: upper_limit(k, n, tail),
    }
}

/// The fewest games, up to the parity of the middle count, whose widest
/// interval has at most the wanted half-width. `share` bounds the fraction of
/// games that can count: the interval is widest at half of them, and never
/// wider than at half successes.
pub(crate) fn games_needed(half_width: f64, tail: f64, share: f64) -> usize {
    let wide = |n: usize| {
        let counted = (share * n as f64 / 2.0).ceil() as usize;
        let limits = clopper_pearson(counted.min(n / 2), n, tail);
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

/// How sampled games are run and reported while they run.
pub(crate) struct Runner<'a> {
    log: &'a mut dyn Write,
    show: bool,
    workers: usize,
    clock: &'a mut dyn FnMut() -> Instant,
}

/// Run `body` with a runner on this process's clock and every available CPU.
pub(crate) fn with_runner<T>(show: bool, body: impl FnOnce(&mut Runner) -> T) -> T {
    body(&mut Runner {
        log: &mut std::io::stderr(),
        show,
        workers: std::thread::available_parallelism().map_or(1, |count| count.get()),
        clock: &mut Instant::now,
    })
}

impl Runner<'_> {
    pub(crate) fn say(&mut self, line: std::fmt::Arguments) {
        let _ = writeln!(self.log, "{line}");
    }

    /// Write lines that already end with their newlines.
    pub(crate) fn log(&mut self, lines: &str) {
        let _ = write!(self.log, "{lines}");
    }

    /// Play games `from` to `from + total` in batches, saying how long they will take.
    pub(crate) fn play_all(
        &mut self,
        from: usize,
        total: usize,
        mut play: impl FnMut(usize, usize),
    ) {
        // A first batch, large enough to occupy every worker, times the rest.
        let first = total.min(32.max(8 * self.workers));
        let start = (self.clock)();
        play(from, from + first);
        let estimate = ((self.clock)() - start).as_secs_f64() * total as f64 / first as f64;
        self.say(format_args!(
            "Estimated time: {}",
            format_duration(estimate)
        ));
        let (mut done, mut reported) = (first, start);
        loop {
            let now = (self.clock)();
            let rate = done as f64 / (now - start).as_secs_f64().max(1e-6);
            if self.show && (done == total || now - reported >= Duration::from_secs(5)) {
                let left = format_duration((total - done) as f64 / rate);
                self.say(format_args!(
                    "Sampling progress: {done}/{total} games, {left} left"
                ));
                reported = now;
            }
            if done == total {
                return;
            }
            // About two seconds of games, within bounds on the memory a batch holds.
            let batch = (total - done).min(first.max((2.0 * rate).min(16384.0) as usize));
            play(from + done, from + done + batch);
            done += batch;
        }
    }
}

/// A sampled run: stages of games whose counts add up, so any split of a
/// stage's games into ranges gives the same report.
pub struct Job<'a> {
    pub(crate) mode: &'static str,
    pub(crate) strategies: String,
    pub(crate) width: usize,
    pub(crate) stages: usize,
    /// The games of the next stage, given the counts of those before it, and
    /// what to say about them.
    pub(crate) stage: Box<dyn Fn(&[Vec<usize>]) -> (usize, usize, String) + 'a>,
    pub(crate) play: Box<dyn FnMut(usize, usize, &mut [usize]) + 'a>,
    pub(crate) report: Box<dyn Fn(&[Vec<usize>], bool) -> String + 'a>,
}

impl Job<'_> {
    /// Play every stage here and return the report.
    pub(crate) fn run(mut self, runner: &mut Runner, json_output: bool) -> String {
        let mut done = Vec::new();
        while done.len() < self.stages {
            let (from, total, plan) = (self.stage)(&done);
            runner.log(&plan);
            let mut counts = vec![0; self.width];
            runner.play_all(from, total, |from, to| (self.play)(from, to, &mut counts));
            done.push(counts);
        }
        (self.report)(&done, json_output)
    }
}

/// The match between `a` and `b`, playing games `from` up to `to` with `play`,
/// which adds A's wins to its seating: even games have A on the play.
fn match_stages<'a>(
    sampling: &'a Sampling,
    strategies: String,
    play: impl FnMut(usize, usize, &mut [usize]) + 'a,
) -> Job<'a> {
    let games = games_needed(sampling.half_width, sampling.tail(4), 1.0);
    Job {
        mode: "match",
        strategies,
        width: 2,
        stages: 1,
        stage: Box::new(move |_| {
            (0, 2 * games, format!(
                "Monte Carlo: {games} games per seating, {} in total, for intervals within ±{} points at {}% joint confidence. Seed {}.\n",
                2 * games, sampling.half_width, sampling.confidence, sampling.seed
            ))
        }),
        play: Box::new(play),
        report: Box::new(move |done, json_output| {
            sample_report(sampling, games, [done[0][0], done[0][1]], json_output)
        }),
    }
}

/// An interval in percent, rounded outward, as a JSON array.
pub(crate) fn percent(limits: Interval) -> String {
    let rounded = limits.outward(1e6);
    format!("[{},{}]", rounded.low / 1e4, rounded.high / 1e4)
}

/// An observed rate with its interval.
pub(crate) fn estimate(count: usize, total: usize, limits: Interval) -> String {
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
}

/// One seating's counts and intervals, as a JSON member.
pub(crate) fn seating_report(key: &str, a_wins: usize, total: usize, limits: Interval) -> String {
    format!(
        "\"{key}\":{{\"a_wins\":\"{a_wins}\",\"b_wins\":\"{}\",\"a_interval\":{},\"b_interval\":{}}}",
        total - a_wins,
        percent(limits),
        percent(limits.complement())
    )
}

/// A seating's observed rates and intervals, on one line.
pub(crate) fn seating_line(label: &str, a_wins: usize, total: usize, limits: Interval) -> String {
    format!(
        "{label}: A {}, B {}\n",
        estimate(a_wins, total, limits),
        estimate(total - a_wins, total, limits.complement())
    )
}

/// Report each seating and their average: the observed rates and their intervals.
/// The average's limits are the means of the seatings' limits, so it holds
/// whenever they do.
fn sample_report(sampling: &Sampling, games: usize, wins: [usize; 2], json_output: bool) -> String {
    let first = clopper_pearson(wins[0], games, sampling.tail(4));
    let second = clopper_pearson(wins[1], games, sampling.tail(4));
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
        let seatings = results
            .map(|(key, _, a_wins, total, limits)| seating_report(key, a_wins, total, limits));
        return format!(
            "{{\"games_per_seating\":\"{games}\",\"seed\":\"{}\",\"confidence\":{},\"half_width\":{},{}}}\n",
            sampling.seed,
            sampling.confidence,
            sampling.half_width,
            seatings.join(",")
        );
    }
    let mut report = format!(
        "Sampled games per seating: {games}; seed {}\n",
        sampling.seed
    );
    for (_, label, a_wins, total, limits) in results {
        report += &seating_line(label, a_wins, total, limits);
    }
    report
        + &format!(
            "With at least {}% confidence, every interval holds its true value.\n",
            sampling.confidence
        )
}

/// Play a match's sampled games with the generated solver on every available
/// CPU, adding A's wins to its seating: even games have A on the play.
pub(crate) fn play_match<'a>(
    seed: u64,
    a: &'a Rc<Decks::Deck>,
    b: &'a Rc<Decks::Deck>,
    cards: &'a Sequence<Rc<TurnEngine::EngineCard>>,
    players: &'a Rc<MatchPlay::Seats>,
) -> impl FnMut(usize, usize, &mut [usize]) + 'a {
    move |from, to, wins| {
        let winners = MatchSample::_default::PlayGames(
            a,
            b,
            &DafnyInt::from(7_usize),
            &DafnyInt::from(20_usize),
            cards,
            players,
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

/// The match, played by the generated solver on every available CPU.
pub fn match_job<'a>(
    sampling: &'a Sampling,
    a: &'a Rc<Decks::Deck>,
    b: &'a Rc<Decks::Deck>,
    cards: &'a Sequence<Rc<TurnEngine::EngineCard>>,
    players: &'a Rc<MatchPlay::Seats>,
) -> Job<'a> {
    match_stages(
        sampling,
        format!("{players:?}"),
        play_match(sampling.seed, a, b, cards, players),
    )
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
        let tail = Sampling::parse("1", "95", None).unwrap().tail(4);
        let n = games_needed(1.0, tail, 1.0);
        assert!((11_000..13_000).contains(&n), "{n}");
        assert!(width(n / 2, n, tail) <= 0.02 && width((n - 1) / 2, n - 1, tail) > 0.02);
        // When at most a tenth of games can count, far fewer are needed.
        let fewer = games_needed(1.0, tail, 0.1);
        let counted = (0.1 * fewer as f64 / 2.0).ceil() as usize;
        assert!(5 * fewer < 2 * n && width(counted, fewer, tail) <= 0.02);
    }

    #[test]
    fn reads_sampling_options() {
        let parsed = Sampling::parse("0.5", "99", Some("18446744073709551615")).unwrap();
        assert_eq!(
            (parsed.half_width, parsed.confidence, parsed.seed),
            (0.5, 99.0, u64::MAX)
        );
        assert_eq!(Sampling::parse("2", "95", None).unwrap().confidence, 95.0);
        for (half_width, confidence, seed) in [
            ("0", "95", None),
            ("51", "95", None),
            ("NaN", "95", None),
            ("x", "95", None),
            ("1", "49", None),
            ("1", "100", None),
            ("1", "", None),
            ("1", "95", Some("-1")),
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
        let sampling = Sampling::parse("3", "95", Some("9")).unwrap();
        let start = Instant::now();
        let elapsed = std::cell::Cell::new(Duration::ZERO);
        let mut next = 0;
        let mut log = Vec::new();
        let mut clock = || start + elapsed.get();
        let mut runner = Runner {
            log: &mut log,
            show: true,
            workers: 2,
            clock: &mut clock,
        };
        let job = match_stages(&sampling, String::new(), |from, to, wins| {
            assert_eq!(from, next);
            next = to;
            // A game takes a twentieth of a second.
            elapsed.set(elapsed.get() + Duration::from_millis(50) * (to - from) as u32);
            for game in from..to {
                wins[game % 2] += 1;
            }
        });
        let report = job.run(&mut runner, false);
        assert_eq!(next, 2852);
        assert!(report.contains("A on the play: A 100.00%"), "{report}");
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
