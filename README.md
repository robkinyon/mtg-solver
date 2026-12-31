# mtg-solver

This is my personal project to create a goldfish solver for the game Magic, the
Gathering. The idea is that a user provides:

* a deck (list of cards with numbers of each one)
* a function that implements a turn
* play/draw and mulligan

Given those two things, the solver will find every unique combination of cards
and play a game, calling the function for each turn. The opponent will be a
goldfish - a player who has a deck of N colorless basic land who will draw a
card, play a land, then end the turn.

The output will be a histogram of wins-by-turn. One of those turns will be "E",
for "End of deck". The sum of these numbers will be the total number of unique
combinations for the deck specification.

Part of what the solver will do is reduce the number of games that need to be
played to the absolute minimum to ensure all combinations are exercised. The
shortcuts taken are:

* If a deck layout wins on turn 4, there's no reason to shuffle the cards that
weren't seen. (implemented)
* There's no reason to rerun a combination that only differs by the order of the
cards in the initial hand.

# Implementations

I'm doing all this development in Termux on my Samsung S20+ using DeX via a
portable touchscreen monitor and bluetooth keyboard (no mouse).

The Ruby, Rust and Python implementations described below are in [attic/](attic/README.md).

## Ruby

This is the implementation I started with because it was quickest to sketch out
the details. It is not performant enough on my S20+.

Make sure `export GEM_HOME=~/.gem` is set, otherwise stuff won't work.

## Rust

I'm using this to learn Rust and (hopefully) it will be performant enough on my
S20+.

## Dafny

The [Dafny implementation](dafny/README.md) verifies the exact deal-counting
algorithm and compiles it to either Go or Rust. It supports single-deck
goldfishing and interactive two-deck match analysis. Go is the default target.

### One-time installation

For a new Linux host, follow the [one-time installation instructions](dafny/README.md#one-time-installation).
They cover Dafny, Z3, Go, Rust, and the test dependencies for every `run.sh` mode.

### Usage

On a laptop or shared host, run these as `tools/capped COMMAND`, so that nothing is
ever OOM-killed (see [AGENTS.md](AGENTS.md)).

```sh
./dafny/run.sh --deck decks/mountain-12-bolt-28.txt
./dafny/run.sh --deck decks/red-aggro-40.txt
./dafny/run.sh match --deck-a decks/mountain-12-pup-28.txt --deck-b decks/mountain-14-pup-26.txt
./dafny/run.sh --target rust match --deck-a decks/mountain-8-bolt-7.txt --deck-b decks/mox-5-pup-9.txt
```

The [decks directory](decks/) contains analyzed decks and test fixtures.

Use the [heuristic deck search](dafny/README.md#heuristic-deck-search) to
select promising fixed-size decks from a supplied card pool and improve them
using bounded rounds of exact matchups.

See the [matchup play style](dafny/PLAY_STYLE.md) for the decision policy and
interaction rules, and the [design document](dafny/DESIGN.md) for the solver's
architecture. See [historical backtesting](dafny/BACKTESTING.md) and
[configuring play strategies](dafny/STRATEGIES.md) for the data-driven workflows.

## Python

The [Python implementation](attic/python/README.md) is a standalone exact
Mountain/Jackal Pup match solver using weighted turn layers.
