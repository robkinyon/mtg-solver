# mtg in Rust with Verus

On a laptop or shared host, run these as `../tools/capped COMMAND`, so that nothing is
ever OOM-killed (see [AGENTS.md](../AGENTS.md)).

    ./check.sh                      # everything CI runs
    cargo run --release -- --help   # the program

`check.sh` needs `rustup`, `curl` and `unzip` on x86-64 Linux. The compiler is
pinned in `rust-toolchain.toml`, dependencies in `Cargo.toml` and `Cargo.lock`,
and Verus and cargo-llvm-cov, with their checksums, in `scripts/tools.sh`,
which downloads them into `~/.local/share/mtg-tools`.

The program is in `mtg/`; `packages/seeded-shuffle` and `packages/turn-game` are
meant for other projects.
To review the claims, read `mtg/src/statements.rs` and what it reads: the card
file in `cards.rs`, decks in `deck.rs`, the rules in `rules.rs`, the strategy in
`strategy.rs`, and each package's `src/spec.rs`. The code that runs (`load.rs`,
`deck_list.rs`, `greedy.rs`, `game.rs` and each package's `exec.rs`) is verified
to compute what they define, as each function's `ensures` says. The other files
are proofs: `proofs.rs` says why the statements hold.

Card files are TOML. The `toml` crate (pinned in `Cargo.lock`) parses them, and
`parse.rs` copies its tree into the one `load.rs` reads; Verus checks neither.
What the tree means is checked from there on.

## What Verus does not check

Reading the command line and printing, listed by function in `unverified.txt`.
Everything else is inside `verus!`; `scripts/unverified.sh` fails otherwise.
No line is excluded from coverage. Proofs and specifications are erased from
the compiled program, so coverage is of the code that runs.
