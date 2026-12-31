# Attic

Earlier implementations of the solver, kept for reference. They are no longer
developed. The solver is now specified in [`spec/`](../spec/README.md) and built
from it in `lean/`, `haskell/`, `cpp/` and `rust-verus/`, alongside the
[`dafny/`](../dafny/README.md) version that preceded the specification.

In the order they were built:

1. [`ruby_v1/`](ruby_v1/) (from October 2024): the first version, written to
   spec out the code and work out the approach.
2. [`v1_rust/`](v1_rust/) (November 2024): the first Rust attempt, set aside
   within a week.
3. [`rust/`](rust/) (from November 2024): the Rust goldfish solver, started
   over and extended until December 2026.
4. [`ruby_v2/`](ruby_v2/) (from November 2025): a rewrite of the Ruby version
   that groups identical cards and memoizes equivalent states.
5. [`python/`](python/) (December 2026): a standalone exact match solver for
   Mountain and Jackal Pup only, written alongside the Dafny solver.

This project started out as an attempt for me to learn Rust and to scratch a
very old itch - how can we know what the perfect 40-card burn deck would have
looked like if there were no card restrictions. I'd tried to solve this problem
mathematically for years before giving up and just writing a program.

I originally wrote this in Ruby because I wanted a functioning prototype to make
it easier to learn Rust. And also because I hadn't written any serious Ruby in 6+
years and I think the language is very pleasant to work in.
