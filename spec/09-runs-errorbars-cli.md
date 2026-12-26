# Milestone 9: parallel runs, error bars and the full command line

The solver becomes usable: ask for an estimate to a stated precision, compare
two decks, play a match, and spread the work over processors and machines.

Guarantees from this milestone: SAMPLE-2, SAMPLE-3, PARALLEL-1, SIDE-1 to
SIDE-3, BOUNDS-1 and BOUNDS-2 of [guarantees.md](guarantees.md), and LIMIT-1
and LIMIT-2.

## Deck files

Lines `COUNT NAME`; a line `Sideboard` begins the sideboard; blank lines and
lines starting `#` are ignored. A sideboard holds 15 cards or none. A main deck
holds at least one card and at most 10000. `--deck-a` and `--deck-b` now name
such files.

## `estimate`

    mtg estimate --cards cards.toml --deck-a a.txt --deck-b b.txt \
        --errorbar 1 --confidence 95 [--seed N] [--json]

`--errorbar` is the half-width wanted, in percentage points, 0.01 to 50.
`--confidence` is the chance that every interval printed holds its true value,
50 to 99.9999 percent. Without `--seed` one is taken from the clock and printed.

**The number of games is fixed before any is played.** Game `g` has A starting
when `g` is even, so each seating has half.

**Intervals are exact binomial (Clopper-Pearson).** With `s` interval sides
sharing the risk, each side's share is
`tail = (1 - confidence/100) / s * (1 - 10^-4)`. For `k` wins in `n` games the
upper limit is the least `p` with `P(X <= k) <= tail`, `X` binomial `(n, p)`,
found to within `2^-50`; it is 1 when `k = n`. The lower limit is 1 less the
upper limit for `n - k` wins. Reported limits are rounded **outward** to a
millionth.

**Games needed** for a half-width `w`: call `n` wide when the interval for
`floor(n/2)` wins in `n` has half-width above `w`. Double from 1 until `n` is not
wide, then bisect between the last wide and first not wide number, and take the
latter.

A match of one game has `s = 4` (two seatings, two limits). The average of the
seatings is reported with limits the means of theirs.

The command prints the number of games, times a first batch, prints the
estimated duration and continues without asking. `--progress` reports every five
seconds.

## Comparing

`--compare-deck FILE` or `--compare-strategy FILE`, or both, reports how much
the change to A moves its win rate. Both arrangements play each game number:
**paired**. To shuffle alike, the cards the two decks share are listed first, in
card order, and the rest last, before shuffling. For each seating, the chance
that only the variant wins and that only the original wins each get an interval
with `s = 8`; the difference lies between the lower of one less the upper of the
other. A pilot of `min(n, max(100, n/20))` pairs, with `n` the games needed for
half the wanted half-width, sizes the run and is not counted in it. A second
game that is proved to be the same as the first may be skipped (SAMPLE-3).

## Matches

`--best-of N` (3, 5, 7 or 9), with optional `--sideboarded-deck-a`,
`--sideboarded-deck-b`, `--sideboarded-strategy-a` and `-b`. A sideboarded deck
must come from the main deck and sideboard by one-for-one swaps (SIDE-1). A coin
flip decides who starts game 1; each game's loser starts the next. The match's
chance is computed exactly from the four per-game chances (starting or not,
before and after sideboarding), with limits from the four games' limits,
`s = 8`, sized so that the match's half-width is at most the one asked.

## Several processors and machines

`--num-cpus N` sets the threads. The report does not depend on it (PARALLEL-1).

`--plan` lists the ranges of game numbers still to play. `--from-game N --games
COUNT` plays one range and prints its counts. `--merge FILE`, repeated, combines
such files; it refuses files from another program, card file, deck, strategy,
seed or setting, and ranges that overlap or leave a gap. `--hosts FILE` runs the
ranges over SSH and prints what one machine would.

## Limits and refusals

`--max-ram SIZE` (default: half the machine's memory) is honoured: the program
stops with an error naming the limit before passing it. A request that cannot be
met (more memory than the limit, more than 2^32 games) is refused before any
game. Limits given to `--hosts` apply on every host.

## Output

A table, or with `--json` one object. Both hold the seed, the games played, and
for each rate its wins, games and limits.

## Checks

- A fixed seed gives the same report in every version, on one thread or many,
  in one run or merged from ranges.
- Limits are checked against a table of exact values.
- `check.sh` holds milestone 9.
