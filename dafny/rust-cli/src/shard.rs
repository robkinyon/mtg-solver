//! Sampled runs split across processes. A game depends only on the seed and its
//! number, so counts from separate ranges of games add up to those of one run.

use crate::card_catalog;
use crate::monte_carlo::{Job, Runner, Sampling};
use std::collections::HashMap;

#[derive(Default)]
pub struct Options<'a> {
    pub from: Option<&'a str>,
    pub games: Option<&'a str>,
    pub plan: bool,
    pub merge: Vec<&'a str>,
}

/// What a shard must agree on with the run that merges it, in file order.
const IDENTITY: [(&str, &str); 8] = [
    ("program", "program version"),
    ("mode", "kind of run"),
    ("catalog", "card catalog"),
    ("decks", "decks"),
    ("strategies", "strategies or lookahead"),
    ("seed", "seed"),
    ("errorbar", "--errorbar"),
    ("confidence", "--confidence"),
];

/// FNV-1a, which tells inputs apart but is no defence against forgery.
fn digest(data: &[u8]) -> String {
    let hash = data.iter().fold(0xcbf2_9ce4_8422_2325_u64, |hash, &byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    });
    format!("{hash:016x}")
}

/// Digest lines in sorted order, so their order in a file does not matter.
fn digest_lines(mut lines: Vec<String>) -> String {
    lines.sort_unstable();
    digest(lines.join("\n").as_bytes())
}

fn read(path: impl AsRef<std::path::Path>) -> Result<Vec<u8>, String> {
    let path = path.as_ref();
    std::fs::read(path).map_err(|error| format!("read {path:?}: {error}"))
}

/// The values of `IDENTITY` for this run. `counts` holds each deck's count of
/// every card in `names`, one deck after another.
pub fn identity(
    job: &Job,
    sampling: &Sampling,
    names: &[String],
    counts: &[usize],
) -> Result<Vec<String>, String> {
    let program = read(std::env::current_exe().map_err(|error| error.to_string())?)?;
    let catalog = read(card_catalog::catalog_path()?)?;
    let cards = counts
        .iter()
        .enumerate()
        .filter(|(_, &count)| count > 0)
        .map(|(i, count)| format!("{}\t{}\t{count}", i / names.len(), names[i % names.len()]))
        .collect();
    let rows = String::from_utf8_lossy(&catalog).replace('\r', "");
    Ok(vec![
        digest(&program),
        job.mode.to_owned(),
        digest_lines(rows.split('\n').map(str::to_owned).collect()),
        digest_lines(cards),
        digest(job.strategies.as_bytes()),
        sampling.seed.to_string(),
        sampling.half_width.to_string(),
        sampling.confidence.to_string(),
    ])
}

/// The counts of the games from `from` up to `to`.
struct Shard {
    path: String,
    from: usize,
    to: usize,
    counts: Vec<usize>,
}

/// Game numbers stay within the solver's 2^32.
const GAME_LIMIT: u64 = 1 << 32;

fn parse_games(text: &str) -> Option<usize> {
    text.parse::<u64>()
        .ok()
        .filter(|&value| value <= GAME_LIMIT)
        .map(|value| value as usize)
}

fn shard_text(identity: &[String], from: usize, to: usize, counts: &[usize]) -> String {
    let mut out = String::new();
    for ((key, _), value) in IDENTITY.iter().zip(identity) {
        out += &format!("{key} {value}\n");
    }
    out += &format!("from {from}\ngames {}\ncounts", to - from);
    for count in counts {
        out += &format!(" {count}");
    }
    out + "\n"
}

fn parse_shard(
    path: &str,
    contents: &str,
    identity: &[String],
    width: usize,
) -> Result<Shard, String> {
    let values: HashMap<&str, &str> = contents
        .lines()
        .map(|line| line.split_once(' ').unwrap_or((line, "")))
        .collect();
    for ((key, name), expected) in IDENTITY.iter().zip(identity) {
        if values.get(key).is_some_and(|value| value != expected) {
            return Err(format!("{path} was made with a different {name}."));
        }
    }
    let number = |key| values.get(key).and_then(|text| parse_games(text));
    let parsed = || {
        let (from, games) = (number("from")?, number("games").filter(|&games| games > 0)?);
        let counts = values
            .get("counts")?
            .split_whitespace()
            // A pair can add two to a count.
            .map(|text| parse_games(text).filter(|&count| count <= 2 * games))
            .collect::<Option<Vec<_>>>()?;
        // The counts come last and end their line, so a cut-off file shows.
        let complete =
            values.len() == IDENTITY.len() + 3 && counts.len() == width && contents.ends_with('\n');
        complete.then(|| Shard {
            path: path.to_owned(),
            from,
            to: from + games,
            counts,
        })
    };
    parsed().ok_or_else(|| format!("{path} is not a complete shard file."))
}

type Combined = (Vec<Vec<usize>>, Vec<(usize, usize)>, String);

/// Add up the shards stage by stage. The second result lists the games of the
/// first incomplete stage that no shard holds.
fn combine(job: &Job, mut shards: Vec<Shard>) -> Result<Combined, String> {
    shards.sort_by_key(|shard| shard.from);
    let (mut done, mut missing, mut plans) = (Vec::new(), Vec::new(), String::new());
    let mut rest = shards.into_iter().peekable();
    while done.len() < job.stages && missing.is_empty() {
        let (from, total, plan) = (job.stage)(&done);
        plans += &plan;
        let (mut counts, mut next) = (vec![0; job.width], from);
        while let Some(shard) = rest.next_if(|shard| shard.from < from + total) {
            if shard.from < next {
                return Err(format!("{} overlaps games already counted.", shard.path));
            }
            if shard.to > from + total {
                return Err(format!(
                    "{} goes past game {}, where its part of the run ends.",
                    shard.path,
                    from + total
                ));
            }
            if shard.from > next {
                missing.push((next, shard.from));
            }
            for (sum, count) in counts.iter_mut().zip(&shard.counts) {
                *sum += count;
            }
            next = shard.to;
        }
        if next < from + total {
            missing.push((next, from + total));
        }
        if missing.is_empty() {
            done.push(counts);
        }
    }
    match rest.next() {
        Some(shard) if missing.is_empty() => {
            Err(format!("{} holds games outside the run.", shard.path))
        }
        _ => Ok((done, missing, plans)),
    }
}

impl Options<'_> {
    pub fn requested(&self) -> bool {
        self.from.is_some() || self.games.is_some() || self.plan || !self.merge.is_empty()
    }

    pub fn check(&self, seed: Option<&str>) -> Result<(), String> {
        if !self.requested() {
            return Ok(());
        }
        let message = if seed.is_none() {
            "--from-game, --games, --plan and --merge require --seed."
        } else if self.from.is_some() != self.games.is_some() {
            "--from-game and --games go together."
        } else if self.from.is_some() && (self.plan || !self.merge.is_empty()) {
            "--from-game plays games, so it takes neither --plan nor --merge."
        } else {
            return Ok(());
        };
        Err(message.to_owned())
    }

    /// Play one range of games, list the games still to play, or merge and
    /// report. Returns what to print.
    pub(crate) fn run(
        &self,
        mut job: Job,
        identity: &[String],
        runner: &mut Runner,
        json_output: bool,
    ) -> Result<String, String> {
        if let (Some(from), Some(games)) = (self.from, self.games) {
            let (from, games) = parse_games(from)
                .zip(parse_games(games))
                .filter(|&(from, games)| games > 0 && from as u64 + games as u64 <= GAME_LIMIT)
                .ok_or_else(|| {
                    format!("--from-game and --games must give games numbered below {GAME_LIMIT}.")
                })?;
            // Only the first stage's end is known before its games are played.
            let (start, total, _) = (job.stage)(&[]);
            let end = start + total;
            if from + games > end && (job.stages == 1 || from < end) {
                return Err(format!(
                    "Games {from} to {} cross the end of a part of the run, at game {end}.",
                    from + games - 1
                ));
            }
            let mut counts = vec![0; job.width];
            runner.play_all(from, games, |from, to| (job.play)(from, to, &mut counts));
            return Ok(shard_text(identity, from, from + games, &counts));
        }
        let shards = self
            .merge
            .iter()
            .map(|path| {
                let contents = String::from_utf8_lossy(&read(path)?).into_owned();
                parse_shard(path, &contents, identity, job.width)
            })
            .collect::<Result<Vec<_>, String>>()?;
        let (done, missing, plans) = combine(&job, shards)?;
        if self.plan {
            return Ok(missing
                .iter()
                .map(|&(from, to)| format!("from {from} games {}\n", to - from))
                .collect());
        }
        if let Some(&(from, to)) = missing.first() {
            return Err(format!(
                "Games {from} to {} are missing from the merged files.",
                to - 1
            ));
        }
        runner.log(&plans);
        Ok((job.report)(&done, json_output))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A run of two stages of ten games, the second starting after the first.
    fn two_stages() -> Job<'static> {
        Job {
            mode: "match",
            strategies: String::new(),
            width: 1,
            stages: 2,
            stage: Box::new(|done| (10 * done.len(), 10, String::new())),
            play: Box::new(|from, to, counts| counts[0] += to - from),
            report: Box::new(|done, _| format!("{done:?}")),
        }
    }

    fn part(from: usize, to: usize) -> Shard {
        Shard {
            path: format!("{from}-{to}"),
            from,
            to,
            counts: vec![to - from],
        }
    }

    #[test]
    fn shards_must_tile_the_run() {
        let (done, missing, _) =
            combine(&two_stages(), vec![part(10, 20), part(4, 10), part(0, 4)]).unwrap();
        assert_eq!((done, missing), (vec![vec![10], vec![10]], vec![]));
        let (done, missing, _) = combine(&two_stages(), vec![part(2, 5)]).unwrap();
        assert_eq!((done.len(), missing), (0, vec![(0, 2), (5, 10)]));
        let (done, missing, _) = combine(&two_stages(), vec![part(0, 10)]).unwrap();
        assert_eq!((done.len(), missing), (1, vec![(10, 20)]));
        for (shards, message) in [
            (vec![part(0, 6), part(5, 10)], "5-10 overlaps"),
            (vec![part(5, 11)], "5-11 goes past game 10"),
            (
                vec![part(0, 10), part(10, 20), part(20, 21)],
                "20-21 holds games outside",
            ),
        ] {
            let error = combine(&two_stages(), shards).err().unwrap();
            assert!(error.contains(message), "{error}");
        }
    }

    #[test]
    fn shard_files_are_checked() {
        let identity: Vec<String> = ["p", "match", "c", "d", "s", "1", "5", "95"]
            .map(str::to_owned)
            .to_vec();
        let text = shard_text(&identity, 3, 7, &[1, 8]);
        let shard = parse_shard("f", &text, &identity, 2).unwrap();
        assert_eq!((shard.from, shard.to, shard.counts), (3, 7, vec![1, 8]));
        for (index, (_, name)) in IDENTITY.iter().enumerate() {
            let mut changed = identity.clone();
            changed[index] = "x".to_owned();
            let error = parse_shard("f", &text, &changed, 2).err().unwrap();
            assert_eq!(error, format!("f was made with a different {name}."));
        }
        for damaged in [
            String::new(),
            text.trim_end().to_owned(),
            text.replace("seed 1\n", ""),
            text.replace("from 3", "from x"),
            text.replace("games 4", "games 0"),
            text.replace("counts 1 8", "counts 1"),
            text.replace("counts 1 8", "counts 1 9"),
            text.replace("counts 1 8", "counts 1 -1"),
        ] {
            let error = parse_shard("f", &damaged, &identity, 2).err().unwrap();
            assert_eq!(error, "f is not a complete shard file.", "{damaged:?}");
        }
        assert!(read("absent").unwrap_err().contains("absent"));
    }
}
