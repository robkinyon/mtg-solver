# Dafny implementation

This implementation uses [Dafny](https://dafny.org/), a verification-aware
programming language.

See the [design document](DESIGN.md) for the solver flow, exact counting model,
proof boundaries, and extension points. The [matchup play style](PLAY_STYLE.md)
describes strategy, interaction and lookahead decisions in English. See
[configuring strategies](STRATEGIES.md) for TOML policies, and
[historical tournament backtesting](BACKTESTING.md) for card-data acquisition,
format legality timelines and retrospective comparisons.

The Dafny modules and proofs live in `src/`. The Rust CLI in `rust-cli/` and the
Go CLI in `golang-cli/` both call a solver generated from those Dafny sources.

Each solve starts with a layer of opening-hand states and advances it one turn
at a time. A state and its remaining card counts identify paths that can be
merged by adding their exact weights. A win accounts for every order of the
remaining physical cards, and surviving paths with no draws left count as
exhausted. The native Rust and Go tables in `src/native_map.rs` and
`src/go/NativeMap/` implement the trusted map contract in `src/NativeMap.dfy`.
Dafny computes the keys and weights. The `reference/` modules contain examples and scripted or
hand-specified deals used separately from the generated CLI.

## One-time installation

These commands install the tools needed for every `run.sh` mode on a new
x86-64 Ubuntu 22.04 or compatible Linux host. The versions match the CI
toolchains (Dafny 4.11.0, Z3 4.12.1, Rust 1.93.1 and Go 1.26).
Python 3 is used to start the solver with its memory limit and by the end-to-end
tests. On another architecture or Linux
distribution, use its corresponding release archives and system packages.

Install system utilities and the native linker and compiler toolchain.

```sh
sudo apt-get update
sudo apt-get install -y bash ca-certificates curl unzip tar git build-essential libicu70 libssl3 zlib1g python3
mkdir -p "$HOME/.local/opt" "$HOME/.local/bin"
```

Download the Dafny distribution, which includes its compatible Z3 solver,
and a Go toolchain.

```sh
dafny_install_dir="$HOME/.local/opt/dafny-4.11.0"
go_install_dir="$HOME/.local/opt/go1.26.8"
mkdir -p "$dafny_install_dir" "$go_install_dir"
curl -fL https://github.com/dafny-lang/dafny/releases/download/v4.11.0/dafny-4.11.0-x64-ubuntu-22.04.zip -o /tmp/dafny-4.11.0.zip
unzip /tmp/dafny-4.11.0.zip -d "$dafny_install_dir"
curl -fL https://go.dev/dl/go1.26.8.linux-amd64.tar.gz -o /tmp/go1.26.8.linux-amd64.tar.gz
tar -xzf /tmp/go1.26.8.linux-amd64.tar.gz -C "$go_install_dir" --strip-components=1
```

Install Rust and Cargo through Rustup.

```sh
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain 1.93.1 --component llvm-tools
```

Add the following environment settings to `~/.bashrc` (or the startup file
for your shell), then reload it. The explicit Z3 path also works on hosts
without the Dafny VS Code extension.

```sh
export PATH="$HOME/.local/opt/dafny-4.11.0/dafny:$HOME/.local/opt/go1.26.8/bin:$HOME/.local/bin:$HOME/.cargo/bin:$PATH"
export Z3_SOLVER_PATH="$HOME/.local/opt/dafny-4.11.0/dafny/z3/bin/z3-4.12.1"
```

Install `goimports`, which the Go translation uses to format its generated
sources.

```sh
GOBIN="$HOME/.local/bin" go install golang.org/x/tools/cmd/goimports@v0.42.0
```

From the repository root, check both toolchains by verifying, building and
testing each target. The first Rust build downloads its Cargo dependencies.

On a laptop or shared host, run these as `tools/capped COMMAND`, so that nothing is
ever OOM-killed (see [AGENTS.md](../AGENTS.md)).

```sh
./dafny/run.sh --target go all
./dafny/run.sh --target go test
./dafny/run.sh --target rust all
./dafny/run.sh --target rust test
```

## Usage

From the repository root:

* `./dafny/run.sh verify` verifies all Dafny sources.
* `./dafny/run.sh build` verifies and translates changed Dafny sources to Go,
  then builds the CLI. Go is the default target.
* `./dafny/run.sh --deck decks/mountain-12-mox-8-bolt-20.txt` translates
  and compiles the code, then analyzes the requested deck.
* `./dafny/run.sh --target go build` builds `dafny/build/dafny-cli-go`.
  Use `./dafny/run.sh test` for the Go tests.
* `./dafny/run.sh --target rust all` verifies Dafny and builds the Rust CLI.
  Rust runs and builds use Cargo's optimized release profile. Use
  `./dafny/run.sh --target rust test` for the Rust tests.

CI also runs the same [end-to-end deck fixtures](tests/README.md) against both
compiled CLIs. That document includes local test and performance benchmark commands.

The CLI reads a text decklist of printed card names and counts. The
[decks directory](../decks/) contains the decks used by the regression and
performance suites. The solver analyzes seven-card opening hands (clamped
to deck size) and all remaining draw orders against 20 opposing life.

The shared [card catalog](cards.tsv) is a tab-separated data file. Each CLI's
reader checks the syntax and names of every row, and puts only the cards the
decks name into the solver's order. Card definitions use independent
effect fields; game rules determine when each effect applies. Add rows for
cards using the existing mechanics. Set `MTG_CARD_CATALOG` to use a different
catalog. Data changes require no translation or rebuild.

The last column, `abilities`, lists space-separated names, or `0`:
`enters_tapped` keeps a land or artifact from providing mana until its
controller's next turn, `unless_lands=N` lifts that when the controller
already has `N` other lands, `gain_life=N` gives its controller `N` life as it
enters, and `legendary` keeps its controller from casting a second copy while
one remains. `flying` creatures can be blocked only by creatures with `flying`
or `reach`. A `deathtouch` creature destroys any
creature it damages in combat. A `defender` creature cannot attack, and nothing destroys an
`indestructible` one. Opposing spells and abilities cannot target
a `hexproof` creature. A `vigilance` creature does not tap to attack. A `first_strike` creature deals its damage first, and a
`double_strike` creature deals it first and again. A
`trample` creature deals the player the damage its blocker does not need to die. The
controller of a `lifelink` creature gains the combat damage it deals. `opponent_discards` makes the opponent discard a card as the
creature enters. A creature with `drain=N` makes the opponent lose `N` life and its
controller gain `N` as it enters. A `bounce` creature returns the opposing creature
removal would choose to its owner's hand as it enters. A creature with `mill=N` puts the top `N` cards
of its controller's library into the graveyard as it enters.
`return_creature=N`, `return_permanent=N`, `return_instant=N` and `return_any=N`
bring back up to `N` such cards from the graveyard as the card enters or
resolves. `recur=COST` pays `COST` to return the card itself from the graveyard
to hand. A deck cannot mix those or `reanimate` with `mill`. An instant is a combat trick if it has a `pump` value, `pump_power=N`,
`pump_toughness=N`, or grants `first_strike`, `trample`, `indestructible`,
`hexproof`, `deathtouch`, `lifelink` or `vigilance` (`grant_first_strike` and so
on) until end of turn. `reanimate=COST` pays `COST` to return the card from the graveyard to the
battlefield, tapped. A removal instant with `tapped_discount=N` costs `N` less
when every copy of the creature it targets is tapped. A card with `cycling=COST` is
discarded for a card by paying `COST` with mana left at the end of a turn: a
spell that costs more than the lands in play plus one, or a land beyond
`cycle_lands_above`. At most one card or land is cycled a turn. A land with `draw_cost=N` can be sacrificed for
a card by paying `N` mana. A `fetch_basic` land is sacrificed for a `basic` land
from the library. A land with `pay_life=N` enters tapped
unless its controller pays `N` life. A creature with `creature_gain_life=N` gains its controller
`N` life whenever another creature of theirs enters. `destroy_creature` destroys any creature, and
`kill_toughness=N` kills only a creature of toughness `N` or less.

Mana sources have tap abilities. A basic land produces one mana of its color,
and the ten original dual lands each offer a choice of two colors. Llanowar
Elves can tap for green after its summoning sickness ends. Giant Growth adds
+3/+3 to one creature until end of turn, and Terror destroys an eligible nonblack,
nonartifact creature. Hill Giant, Axebane Beast and Dross Crocodile are examples
of four-mana creatures using the existing creature rules.

### Supported cards

[card_pool.py](tools/card_pool.py) imports cards from the Standard sets of the
last two years and lists the rest, with what each still needs, in
[UNSUPPORTED_CARDS.md](UNSUPPORTED_CARDS.md). Both files are regenerated from
data downloaded into a directory outside the repository:

```sh
./dafny/tools/card_pool.py fetch /path/to/pool
./dafny/tools/card_pool.py update /path/to/pool
```

A card is imported only when everything about it that can matter in this engine
is modelled. These conventions decide what can matter:

- Reminder text and flavour text are not rules. A basic land type gives its mana ability.
- A supertype, type, subtype or color matters only if a supported card or rule
  refers to it. Terror refers to artifacts and to black; nothing refers to
  creature types or to enchantment creatures.
- "Any target" means a player or a creature, the only targets the engine has.
- A condition that no supported card can satisfy, such as controlling a
  planeswalker, is never true. The importer lists which these are.
- Where a card leaves a choice, the engine's deterministic policy makes it. The
  engine's simplified timing and combat apply to every card alike.

The default land policy selects a legal land that enables the most spells
in hand, then favors coverage of unmet colored requirements. Lookahead can
evaluate alternate land plays. For example:

```sh
./dafny/run.sh --deck decks/green-black-aggro-12.txt
./dafny/run.sh --deck decks/taiga-pup-tusker-12.txt
```

The complete deal count is displayed in scientific notation, truncated to two
decimal places. All probability calculations still use the exact integer count.

Use `--strategy FILE` to select a TOML policy and `--lookahead TURNS`
to override its forecast horizon. The default aggressive strategy uses 2. The forecast uses the known hand and battlefield and assumes no
future draws. It can change a play, activation, or decision to pass when the
change moves lethal damage to an earlier turn. Use `--lookahead 0` to run the
default card policy without forecasts. `./dafny/run.sh strategy --strategy FILE` says in
plain language what a player with that file does.

Use `match` with `--deck-a` and `--deck-b` decklists to report win percentages with each
starting player and the equally weighted average. The solver counts every
pair of independently shuffled decks, including combat and interaction.
A player loses on an attempted draw from an empty library.

```sh
./dafny/run.sh match --deck-a decks/mountain-8-bolt-7.txt --deck-b decks/mox-5-pup-9.txt
```

Every deck and strategy file is named by an option; a bare file name is an error.
Deck paths are relative to the directory from which you invoke `run.sh`.
Each line contains a count and card name, such as `12 Mountain`. The
`Deck` header is optional. A `Sideboard` header ends the main deck; it
holds 15 cards or none, and its cards matter only to
[sideboarding](#matches-of-several-games). Blank lines, repeated card names, case
differences, and Arena set codes with collector numbers are supported.

Single-deck and match analysis merge equivalent weighted states after each
turn and discard the completed layer. Both modes report progress on terminal
stderr every five seconds and at layer boundaries, including a heartbeat
while preparing opening hands. Add `--progress` to show it when stderr is redirected.
The reported weighted-deal coverage is exact before display rounding. The
layer ETA uses states processed per unit of time, since the sizes of future
layers are unknown. In match mode the progress turn counts individual player turns, starting
at 1 for the player on the play and 2 for the other player's first turn.
For example, turn 41 is the starting player's 21st turn. With two 40-card
decks and seven-card opening hands, a seating can reach turn 68 (the second
player's failed draw). The turn counter resets for the second seating.

For small matches, `--check-reference` also evaluates the depth-first solver
and checks both seatings' exact win counts. The
[design document](DESIGN.md) describes the algorithm, and the
[testing documentation](tests/README.md) records benchmark configurations and results.

### Native code coverage

`./dafny/run.sh coverage` (Go) and `./dafny/run.sh --target rust coverage`
report each hand-written native file and fail unless every Go statement and every
Rust line is executed. CI runs both. Generated code, test files and Rust test
modules are not counted. The first column holds the in-process unit tests alone;
the second adds runs of the built binary (the CLI tests for Rust, and one
deck to reach `main` for Go), which the gate uses.

Rust coverage needs `llvm-cov` and `llvm-profdata` from the compiler's own LLVM.
Rustup provides them with `rustup component add llvm-tools`. For any other
`rustc`, put matching tools in a directory and set `LLVM_TOOLS_DIR` to it.

### Dafny specification research tools

`./dafny/run.sh mutdafny [--limit N] [src/FILE.dfy [SYMBOL]]` mutates the
implementation with [MutDafny](https://github.com/MutDafny/mutdafny) and lists
the mutants that still verify. Each mutant re-verifies its file, so select a
symbol or set a limit: six mutants of `src/Mana.dfy` take about three minutes,
and that file alone has 2,687. A survivor may be equivalent to the original, or
rejected only by a caller in another file.

`./dafny/run.sh ironspec [src/FILE.dfy]` tries
[IronSpec](https://github.com/GLaDOS-Michigan/IronSpec) and currently always
fails with the reason: its Dafny 3.8.1 rejects 18 of the 24 source files, and
the other six declare none of the predicates it analyzes.

Both are pinned third-party research code and are not run by CI. The first use
downloads and builds one under `dafny/build/third-party/`, which `clean`
removes. Both need `bwrap`, `git` and the .NET SDK; downloads, builds and runs
are sandboxed to that directory, with read access to the system installation.

## Resource limits

Single-deck analysis runs independent groups of draw transitions on the available
CPU cores. Both targets merge the results into one shared next-turn layer.
The amount of work buffered for concurrent execution is bounded, and the number
of workers follows the process's available CPUs automatically.

```sh
./dafny/run.sh --num-cpus 8 --max-ram 16G --deck deck1.txt
./dafny/run.sh --target rust match --deck-a deck1.txt --deck-b deck2.txt --num-cpus 4 --max-ram 8G
```

On Linux, `--num-cpus` limits the solver's CPU affinity to the requested number
of available CPUs. The count must be positive and cannot exceed the process's
available CPUs. The solver always runs under a memory limit. Without `--max-ram`,
it is the smaller of three quarters of physical memory and the memory free at
start, so an oversized analysis fails instead of exhausting the machine.
`--max-ram` limits the solver's resident memory, including swapped pages. Plain
integers denote GiB, and explicit `K`, `M`, `G`, `T` or `B` units are accepted.
The requested size must be positive and cannot exceed physical memory or an
inherited address-space or cgroup memory limit. Both options apply to the
compiled solver process after the build. Match analysis currently evaluates states
serially.

The solver watches its own memory use, so a limited run ends in one of three
ways. It finishes exactly. It nears the limit, keeps fewer states, counts the
rest as unknown and reports ranges. Or it cannot shrink, for instance while
dealing the opening hands, which no state budget covers, and exits with status 3
and a message saying roughly how much memory the run needs. Results shaped by
memory pressure can differ between runs; a report with nothing unknown is exact.
A run also stops this way if the system itself runs out of free memory.

The limit is checked every few milliseconds rather than enforced by the kernel:
neither Go nor Rust can recover from a refused allocation. For a hard limit as
well, run the built solver in a cgroup set somewhat above `--max-ram`; on a host
where nothing may be OOM-killed, use `tools/capped` instead. The kernel
then kills the process rather than letting it grow. On a systemd system with
cgroups v2 this needs no extra privileges:

```sh
systemd-run --user --scope -p MemoryMax=9G -p MemorySwapMax=0 \
  python3 dafny/resource_limits.py dafny/build/dafny-cli-go --max-ram 8G --deck deck1.txt
```

## Sampled estimates

For decks too large to solve exactly, `montecarlo` estimates the results from
sampled games. It requires `--errorbar POINTS`, the half-width wanted for each
interval in percentage points (0.01 to 50), and `--confidence PERCENT` (50 to
99.9999), the chance that all reported intervals hold their true values
together. Name one deck with `--deck`, or two with `--deck-a` and `--deck-b`.

```sh
./dafny/run.sh montecarlo --errorbar 1 --confidence 95 \
  --deck decks/red-aggro-40.txt
./dafny/run.sh montecarlo --errorbar 1 --confidence 95 \
  --deck-a decks/mountain-8-bolt-7.txt --deck-b decks/mox-5-pup-9.txt
```

The number of games is fixed before any is played, from the widest case of the
exact binomial (Clopper-Pearson) interval, so results never stop a run early.
The command prints that number, times a first batch, prints the estimated
duration, and carries on without asking. Every interval is an exact binomial one
at its share of the allowed failure chance.

For one deck the report gives the chance of winning on each turn and of
exhaustion. Turns that no sampled game won are summed up in one line giving the
most each could be. All turns share the failure chance, so a 40-card deck needs
about three times the games of a single interval.

For a match each seating gets an interval, about 12,500 games for each starting
player at ±1 point and 95%. The average's limits are the means of the two
seatings' limits, so it holds whenever they do.

### Comparing two decks or strategies

Add `--compare-deck FILE`, `--compare-strategy FILE`, or both, to report how
much that change to deck A moves its win rate against deck B. `--compare-deck`
replaces deck A, and `--compare-strategy` replaces the strategy A plays. To
compare deck A with a copy of it that has some cards changed:

```sh
./dafny/run.sh montecarlo --errorbar 2 --confidence 95 \
  --deck-a decks/red-aggro-40.txt --deck-b decks/green-black-aggro-20.txt \
  --compare-deck my-variant.txt
```

`--errorbar` is then the half-width of the *difference*, variant less original.
Both play the same shuffles: cards the two decks share are drawn at the same
time by both. A pilot chooses the number of pairs, and the less often the two
disagree, the fewer are needed. The second game of a pair is left unplayed when
it is proven identical to the first. The report ends with the games played and
the number that two separate estimates, with the same guarantee, would have
needed. The [design](DESIGN.md#paired-comparisons) states what is guaranteed.

`--seed N` repeats a run: the same seed, decks and settings give the same report
on both targets, with any number of CPUs and any catalog row order. Without it
the seed comes from the clock and is printed with the report. `--json`,
`--progress`, `--lookahead`, `--strategy`, `--num-cpus` and `--max-ram` apply,
and `--strategy-a` and `--strategy-b` with two decks. `--check-reference` and
`--max-states` belong to exact solves and are rejected.

The intervals are statistical statements about the deterministic strategy's win
rates, not proven bounds like those of a state budget.

### Matches of several games

`--best-of 3` (or 5, 7 or 9) also estimates the chance of winning a match.
A sideboarded matchup is just another matchup: the first game uses the main
decks and strategies, and every later game these, each optional and defaulting
to what the first game used:

- `--sideboarded-deck-a FILE` and `--sideboarded-deck-b FILE`, whose main deck
  is the deck as played after sideboarding. It must be made from the cards in
  the main deck and `Sideboard` of the first game's file by swapping cards one
  for one, so it has as many cards as that main deck. Only cards that are
  played need to be supported.
- `--sideboarded-strategy-a FILE` and `--sideboarded-strategy-b FILE`.

```sh
./dafny/run.sh montecarlo --best-of 3 --errorbar 2 --confidence 95 \
  --deck-a decks/mountain-4-pup-8-side-bolt-4.txt --deck-b decks/mountain-8-bolt-7.txt \
  --sideboarded-deck-a decks/mountain-4-pup-4-bolt-4.txt
```

A coin flip decides who starts the first game, and each game's loser is on the
play in the next. The report gives both pairings' games, then the match.
`--errorbar` is the half-width of the match's interval, at most: longer matches
magnify the uncertainty of each game, so they need more games. All intervals
hold together with the requested confidence. `--best-of` does not combine with
`--compare-deck` or `--compare-strategy`.

### Running on several machines

`distribute.py` spreads one `montecarlo` run across machines you can log in to
with SSH. List one destination per line, as `ssh` takes it, in a file of your
own (`#` starts a comment), and pass the usual options:

```sh
python3 dafny/distribute.py --hosts ~/mtg-hosts.txt --cli dafny/build/dafny-cli-go \
  --errorbar 0.5 --confidence 95 \
  --deck-a decks/red-aggro-40.txt --deck-b decks/green-black-aggro-20.txt
```

It copies the binary, decks, strategies and card catalog to each host under
`--remote-dir` (default `.cache/mtg-montecarlo` in the remote home), times each
host on `--probe-games` games, shares the rest in proportion to speed, gives a
failed host's games to the others, and prints the same report as one machine
with that `--seed` would. Hosts need the same operating system and processor
type as the binary and Python 3, and SSH must log in without a password prompt.
Name this machine in the hosts file to use it too, if you can SSH to it.
`--max-ram` and `--num-cpus` apply to every host, which runs the solver under the
same [limits](#resource-limits) as here: without them a host uses all its CPUs
and its own default memory limit. A host that cannot meet them is dropped.

The pieces also work by hand. All take the run's own options and `--seed`:
`--plan` lists the ranges of games still to play, `--from-game N --games COUNT`
plays one range and prints its counts, and `--merge FILE`, repeated, combines
such files. Merging rejects files from another binary, card catalog, deck,
strategy, seed or setting, and ranges that overlap or leave a gap. A comparison
takes two rounds, because its pilot fixes the number of pairs: `--plan` lists
the pilot's games first and the rest once the pilot's files are merged in.

## State budget and error bounds

The size of the exact-state layers depends on the deck. `--max-states COUNT`
limits the states each layer stores. When a layer would exceed it, the states
with the fewest deals are dropped, and every deal they stand for is counted as
unknown instead of being analyzed. The report then gives a range for each
result, such as `A 41.20% to 43.75%, B ..., unknown 2.55%`: the true value is
at least the first figure and at most the first figure plus unknown. Ranges are
rounded outward, and `--json` adds an `unknown` deal count next to the wins,
which are then lower bounds. Wins, exhaustion, and unknown always add up to all
deals. A report with nothing unknown is exact and identical to one without a
budget. Catalog row order does not affect which states are dropped.

```sh
./dafny/run.sh match --max-states 1000000 --deck-a deck1.txt --deck-b deck2.txt
./dafny/run.sh match --max-ram 8G --deck-a deck1.txt --deck-b deck2.txt
```

Without `--max-states`, the budget is read from `MTG_MAX_STATES`, and 0 means
unlimited. `run.sh` and the test runner set that variable from the memory limit
when it is not already set, so `--max-ram` also sizes the budget. A compiled
binary run directly is unlimited unless given either one. The budget from the
memory limit keeps results repeatable while memory is plentiful; the solver
tightens it if memory runs short, and under a memory limit even `--max-states 0`
sheds states rather than exceed it. A tighter budget widens the ranges, and very
large decks can leave most deals unknown.

## Heuristic deck search

Use [deck_search.py](deck_search.py) to search for promising fixed-size decks
from a card pool in the same TSV format as [cards.tsv](cards.tsv). The given
catalog supplies the card definitions to both the search and the matchup solver.
By default, candidates contain 60 cards, at most four copies of each printed
card, and any number of basic lands.

```sh
./dafny/deck_search.py dafny/cards.tsv --output search-results
```

For a smaller or restricted format, override the construction rules:

```sh
./dafny/deck_search.py dafny/cards.tsv --deck-size 40 --max-copies 4 \
  --card-limit 'Black Lotus=1' --card-limit 'Mox Ruby=1' \
  --opponent decks/red-aggro-40.txt --output search-results-40
```

`--deck-size` selects the exact candidate size, which defaults to the usual
constructed minimum. `--max-copies` and `--basic-land-max-copies` accept
nonnegative integers or `unlimited`. Repeat `--card-limit 'Card Name=N'` to
set individual limits, including banned cards (`0`), restricted cards (`1`)
and exemptions (`unlimited`). Basic lands are recognized by their printed
names (including snow-covered basics and Wastes). The solver catalog must
contain all cards used by supplied opponents, whose deck sizes and copy limits
are independent of the candidate construction rules. Format-specific legality
and special printed copy restrictions can be represented through the supplied
catalog and per-card overrides.

The search constructs diverse initial decks using the catalog's mana colors,
mana production, casting costs and card effects. Each round evaluates a
small population in both starting positions using the exact matchup solver.
It retains the leading candidates and selects promising one-card substitutions
for the next round. Previously evaluated matchups are reused, including when
resuming a search.

The ranking averages win rates against distinct opponents within the tested
population. Additional `--opponent` decklists participate in each round and are evaluated
before the candidate-to-candidate pairings.
A matchup that exceeds its time limit remains unresolved. The report includes
a score interval accounting for its possible outcomes. Rankings based on
unresolved matchups are provisional. Timed-out pairs remain unresolved in
the saved search. Full-size decks with many card types can make individual
exact evaluations expensive even with a small candidate population.

The output directory contains:

- `results.jsonl` records the pool, solver identity, every attempted matchup,
  its exact win counts or timeout, and elapsed time.
- `report.md` describes the populations, leading decks, and matchup results.
- `best/round-N/` contains the leading decklists from fully evaluated rounds.
  Provisional leaders with partial results are written under `provisional/`.

Rerun the same command to resume. The application checks that the pool,
deck size, search population, opponents, lookahead, solver and catalog match
the saved search. The number of rounds and computation budgets can be
increased to continue the search.

### Search controls

| Option | Default | Meaning |
| --- | ---: | --- |
| `--deck-size` | 60 | Exact size of each candidate |
| `--max-copies` | 4 | Maximum copies of each nonbasic card |
| `--basic-land-max-copies` | unlimited | Maximum copies of each basic land |
| `--card-limit` | none | Per-card copy limit override (repeatable) |
| `--population` | 6 | Maximum candidate decks in one round |
| `--elite` | 2 | Leading candidates retained for improvement |
| `--rounds` | 4 | Maximum search rounds |
| `--max-matchups` | 60 | Total distinct matchup attempts in the saved search |
| `--time-budget` | 600 | Evaluation seconds allowed per invocation, after building |
| `--match-timeout` | 120 | Maximum seconds for an individual exact matchup |
| `--lookahead` | 0 or strategy file | Override the solver forecast horizon during search |
| `--strategy` | aggro | TOML strategy policy |
| `--top` | 20 | Number of ranked decks to display, including ties |

Go is the default solver target. Use `--target rust`, `--num-cpus`, and
`--max-ram` to select the target and limit solver resources. The application
builds the solver once and evaluates matchups sequentially.

For machine consumers, `./dafny/run.sh match --json --deck-a FILE --deck-b FILE`
returns exact win counts as decimal strings. `./dafny/run.sh --json --deck FILE`
returns every single-deck turn bucket, exhaustion count and denominator.
Both commands accept `--check-reference` for exact comparison with the
independent unmerged recurrence on small inputs. `decklist --deck FILE` validates
and normalizes a decklist without running an analysis.

See [Approximation options](APPROXIMATION_OPTIONS.md) for proposed methods of
reducing the cost of individual matchup evaluations and measuring their error.
See [Performance equivalence](PERFORMANCE_EQUIVALENCE.md) for the proof and
regression strategy for preserving exact results across optimizations.

## Offline approximation experiments

[approximation_tests.py](approximation_tests.py) builds the Go target once and
runs the exact solver and experimental estimators on the match E2E fixtures.
It requires the same local tools as the Go CLI and does not contact an external
service. From the repository root:

```sh
./dafny/approximation_tests.py --list
./dafny/approximation_tests.py --case pups_4_8_vs_5_7 \
  --coverage 50,64,80,90,95,100 --pair-percent 20 \
  --samples 1000,10000 --repetitions 3 --output approximation-results
```

For a larger experiment, select the performance fixture and allow a longer
per-run timeout:

```sh
./dafny/approximation_tests.py --fixtures dafny/tests/performance.json \
  --case pup_40_card_performance --timeout 7200 --max-ram 8G \
  --output approximation-40-card
```

For the extended offline experiment suite, which adds 40-card and 60-card
matchups, three horizons, mana extremes, mirrors, and multicolor interaction:

```sh
./dafny/approximation_tests.py --fixtures dafny/tests/approximation-performance.json \
  --coverage 64,80,90,95 --pair-percent 20 \
  --samples 1000,10000 --repetitions 3 --timeout 7200 \
  --output approximation-large
```

Use repeatable `--case` arguments to run a subset, or `--list` to see the
available cases. The 40-card mixed mirror and 60-card matchup may take much
longer than the other cases. Each exact baseline must complete before its
approximations can be compared. These experiment fixtures are intentionally
excluded from routine CI.

The methods are `joint` (highest-weight opening pairs until the selected
probability mass is reached), `independent` (highest-weight openings to the
specified mass in each deck), `pairs` (highest-weight fraction of opening
pairs), and `sample` (uniform physical card draws without replacement in
independent simulated matches). Use `--methods` to select one or more.
All selected deterministic branches are solved exactly through the same
Dafny turn transitions and weighted state merging as the normal CLI.
Monte Carlo samples use those same turn transitions, with the number of
samples specified **per seating**. The fixture lookahead is preserved unless
`--lookahead` overrides it. Seeds are recorded and configurable.

The report provides wall-clock speedup, actual opening-pair fraction and
resolved probability mass, signed error, favored deck, and uncertainty
intervals. The JSONL log includes raw integer counts, per-seating results,
conditional estimates, and errors in the winning margin. Deterministic
estimates assign half the unresolved mass to each player, giving a worst-case
absolute error of half the unresolved mass. For example, joint coverage of
90% guarantees at most five percentage points of error. Independent coverage
of 90% per deck guarantees at most 9.5 percentage points. Rounding up to a
whole opening class may increase coverage. Sample intervals are approximate
confidence intervals. Exact reference runs that time out are recorded without
attempting to measure error against an unknown result.

`--num-cpus`, `--max-ram`, and `--timeout` bound individual solver runs. A case
that cannot fit in the memory limit is recorded as failed and the remaining cases run.
Use a fresh output directory for each experiment. Experimental match commands are
Go-only and the normal `match` command continues to compute exact results.
