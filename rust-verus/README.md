# mtg in Rust with Verus

    ./check.sh                      # everything CI runs
    cargo run --release -- --help   # the program

`check.sh` needs `rustup`, `curl` and `unzip` on x86-64 Linux. The compiler is
pinned in `rust-toolchain.toml`, dependencies in `Cargo.toml` and `Cargo.lock`,
and Verus and cargo-llvm-cov, with their checksums, in `scripts/tools.sh`,
which downloads them into `~/.local/share/mtg-tools`.

The program is in `mtg/`; `packages/seeded-shuffle` is meant for other projects.
`mtg/src/statements.rs` says what is claimed and `proofs.rs` why it holds.

## What Verus does not check

Reading the command line and printing, listed by function in `unverified.txt`.
Everything else is inside `verus!`; `scripts/unverified.sh` fails otherwise.
No line is excluded from coverage. Proofs and specifications are erased from
the compiled program, so coverage is of the code that runs.
