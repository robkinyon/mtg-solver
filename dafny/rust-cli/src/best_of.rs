//! A match of several games: the first with the main decks and the rest with the
//! sideboarded ones, the loser of each game on the play in the next. Each
//! pairing's games are sampled on their own and the verified BestOf module turns
//! the odds of a game into the odds of the match. Those only rise with better
//! odds in any game, so the odds at the games' lower limits and at their upper
//! limits bound the match's.

use crate::monte_carlo::{
    clopper_pearson, games_needed, play_match, seating_line, seating_report, Interval, Job,
    Sampling,
};
use dafny_generated::{BestOf, Decks, MatchPlay, TurnEngine};
use dafny_runtime::{DafnyInt, Rc, Sequence};
use std::collections::HashMap;

/// Decks, and the strategies they are played with, sideboarded or not.
pub(crate) struct Pairing<'a> {
    pub(crate) a: &'a Rc<Decks::Deck>,
    pub(crate) b: &'a Rc<Decks::Deck>,
    pub(crate) seats: &'a Rc<MatchPlay::Seats>,
}

/// The options that only a match of several games takes.
pub(crate) const OPTIONS: [&str; 4] = [
    "--sideboarded-deck-a",
    "--sideboarded-deck-b",
    "--sideboarded-strategy-a",
    "--sideboarded-strategy-b",
];

/// The games --best-of asks for, or 0 when it was not given.
pub(crate) fn match_length(
    best_of: Option<&str>,
    paths: &HashMap<&str, &str>,
) -> Result<usize, String> {
    let Some(best_of) = best_of else {
        return match OPTIONS.iter().find(|option| paths.contains_key(*option)) {
            Some(option) => Err(format!("{option} requires --best-of.")),
            None => Ok(0),
        };
    };
    if paths.contains_key("--compare-deck") || paths.contains_key("--compare-strategy") {
        return Err("--best-of does not combine with --compare-deck or --compare-strategy.".into());
    }
    match best_of {
        "3" => Ok(3),
        "5" => Ok(5),
        "7" => Ok(7),
        "9" => Ok(9),
        _ => Err(format!("--best-of must be 3, 5, 7 or 9, got '{best_of}'.")),
    }
}

/// How fast the match's odds move with the games' odds, all of them even, which
/// is where the match's interval is widest: the games of a match, each times the
/// chance that its result decides it.
fn sensitivity(games: usize) -> f64 {
    let wins = games / 2;
    let ways: f64 = (1..=wins).map(|i| (wins + i) as f64 / i as f64).product();
    games as f64 * ways / 4_f64.powi(wins as i32)
}

/// Odds in units of a millionth, or of a sample: the first game's, and A's in a
/// later one on the play and on the draw.
struct Odds {
    opening: usize,
    play: usize,
    draw: usize,
}

/// The match's chance for A as a fraction of dafny integers.
fn match_odds(games: usize, odds: Odds, unit: usize) -> (DafnyInt, DafnyInt) {
    let d = DafnyInt::from(unit);
    let numerator = BestOf::_default::MatchOdds(
        &DafnyInt::from(games / 2 + 1),
        &DafnyInt::from(odds.opening),
        &DafnyInt::from(odds.play),
        &DafnyInt::from(odds.draw),
        &d,
    );
    (
        numerator,
        BestOf::_default::Power(&d, &DafnyInt::from(games)),
    )
}

/// A fraction in millionths, rounded down or up.
fn millionths(numerator: DafnyInt, denominator: DafnyInt, up: bool) -> usize {
    let mut scaled = numerator * DafnyInt::from(1_000_000_usize);
    if up {
        scaled = scaled + denominator.clone() - DafnyInt::from(1_usize);
    }
    (scaled / denominator).into()
}

/// Half millionths, so that the first game's two seatings average exactly.
const UNIT: usize = 2_000_000;

/// The limits, in millionths, of A's chance to win the match, from the limits of
/// the four seatings' games: the first game's two, then the later games' two.
fn match_limits(games: usize, seatings: &[Interval; 4]) -> (usize, usize) {
    let rounded = seatings.map(|limits| limits.outward(1e6));
    let at = |v: [f64; 4], up| {
        let v = v.map(|limit| limit as usize);
        let odds = Odds {
            opening: v[0] + v[1],
            play: 2 * v[2],
            draw: 2 * v[3],
        };
        let (numerator, denominator) = match_odds(games, odds, UNIT);
        millionths(numerator, denominator, up)
    };
    (
        at(rounded.map(|limits| limits.low), false),
        at(rounded.map(|limits| limits.high), true),
    )
}

pub(crate) fn best_of_job<'a>(
    sampling: &'a Sampling,
    games: usize,
    first: Pairing<'a>,
    later: Pairing<'a>,
    cards: &'a Sequence<Rc<TurnEngine::EngineCard>>,
) -> Job<'a> {
    // Each seating needs a share of the error bar, the less the longer the match.
    let each = games_needed(
        sampling.half_width / sensitivity(games),
        sampling.tail(8),
        1.0,
    );
    let strategies = format!("{:?}{:?}", first.seats, later.seats);
    let mut plays = [first, later]
        .map(|pairing| play_match(sampling.seed, pairing.a, pairing.b, cards, pairing.seats));
    Job {
        mode: match games {
            3 => "best-of-3",
            5 => "best-of-5",
            7 => "best-of-7",
            _ => "best-of-9",
        },
        strategies,
        width: 2,
        stages: 2,
        stage: Box::new(move |done| {
            let plan = if done.is_empty() {
                format!(
                    "Monte Carlo: {each} games per seating with the main decks and as many sideboarded, {} in total, for a best of {games} within ±{} points at {}% joint confidence. Seed {}.\n",
                    4 * each,
                    sampling.half_width,
                    sampling.confidence,
                    sampling.seed
                )
            } else {
                String::new()
            };
            (2 * each * done.len(), 2 * each, plan)
        }),
        // The later games have numbers of their own, so their shuffles are too.
        play: Box::new(move |from, to, wins| plays[from / (2 * each)](from, to, wins)),
        report: Box::new(move |done, json_output| {
            let wins = [done[0][0], done[0][1], done[1][0], done[1][1]];
            report(sampling, games, each, wins, json_output)
        }),
    }
}

fn report(
    sampling: &Sampling,
    games: usize,
    each: usize,
    wins: [usize; 4],
    json_output: bool,
) -> String {
    let seatings = wins.map(|count| clopper_pearson(count, each, sampling.tail(8)));
    let (low, high) = match_limits(games, &seatings);
    if json_output {
        let pair = |at: usize| {
            format!(
                "{{{},{}}}",
                seating_report("a_on_play", wins[at], each, seatings[at]),
                seating_report("b_on_play", wins[at + 1], each, seatings[at + 1])
            )
        };
        // A percentage rounded outward to a whole number of millionths.
        let percents =
            |low: usize, high: usize| format!("[{},{}]", low as f64 / 1e4, high as f64 / 1e4);
        return format!(
            "{{\"best_of\":{games},\"games_per_seating\":\"{each}\",\"seed\":\"{}\",\"confidence\":{},\"half_width\":{},\"game_one\":{},\"sideboarded\":{},\"match\":{{\"a_interval\":{},\"b_interval\":{}}}}}\n",
            sampling.seed,
            sampling.confidence,
            sampling.half_width,
            pair(0),
            pair(2),
            percents(low, high),
            percents(1_000_000 - high, 1_000_000 - low)
        );
    }
    let mut text = format!(
        "Sampled games per seating: {each}; seed {}\n",
        sampling.seed
    );
    for (i, label) in [
        "Game 1, A on the play",
        "Game 1, B on the play",
        "Sideboarded, A on the play",
        "Sideboarded, B on the play",
    ]
    .into_iter()
    .enumerate()
    {
        text += &seating_line(label, wins[i], each, seatings[i]);
    }
    let odds = Odds {
        opening: wins[0] + wins[1],
        play: 2 * wins[2],
        draw: 2 * wins[3],
    };
    let (numerator, denominator) = match_odds(games, odds, 2 * each);
    let line = |value: &DafnyInt, low: usize, high: usize| {
        // Two decimals of a percentage, still rounded outward.
        let (low, high) = (low / 100, high.div_ceil(100));
        format!(
            "{} [{}.{:02}%, {}.{:02}%]",
            crate::format_percentage(value, &denominator),
            low / 100,
            low % 100,
            high / 100,
            high % 100
        )
    };
    text += &format!(
        "Best of {games}: A {}, B {}\n",
        line(&numerator, low, high),
        line(
            &(denominator.clone() - numerator.clone()),
            1_000_000 - high,
            1_000_000 - low
        )
    );
    text += &format!(
        "With at least {}% confidence, every interval holds its true value.\nThe match takes the first game's starter by coin flip and puts each game's loser on the play in the next.\n",
        sampling.confidence
    );
    text
}
