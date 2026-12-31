# Physical recommendations

What each kind of work needs. "Measured" figures were observed on this project
(2026-12); everything else is an estimate with headroom. Nothing may ever be
OOM-killed: run local work through `tools/capped`, which by default stops a job
at 5 GB (`LIMIT_MB` changes that), and never raise the limit past what the host
can spare.

The reference laptop is an i5-7300U (2 cores, 4 threads) with 14 GB of RAM.
The CI workflows run on GitHub's hosted Ubuntu runners.

## By activity

| Activity | RAM | CPU | Where |
| --- | --- | --- | --- |
| Editing, reading, static checks | 2 GB free | any | laptop |
| Lean, Haskell, C++ or Rust build and tests, incrementally | 8 GB machine | 2 cores; 4 is better | laptop, one at a time |
| A language's full `check.sh` | 16 GB machine; Lean's needs more than 3 GB | 4 cores | CI |
| Verus, one function or module | 16 GB machine; one proof once reached 11 GB | 4 cores; one proof uses about one | laptop under `tools/capped`, else CI |
| Verus, everything | 16 GB | 4 cores or more | CI |
| Dafny, one symbol | 8 GB machine | 2 cores | laptop under `tools/capped` |
| Dafny, full verification and end-to-end suites | 16 GB | 4 cores or more | CI |
| Sampling games (`play`) | under 100 MB a process (under 500 MB for a sanitizer build) | one core a process; scales by running more processes | anywhere |
| Exact Dafny solving, up to 40 cards of 6 kinds | 4 GB (`--max-ram 4G`) | 4 cores or more | laptop or larger |
| Exact Dafny solving, larger decks or richer cards | 32 GB or more; one approximation run passed 14 GB | as many as `--num-cpus` will use | a large host |

A GPU is of no use to any of these.

## Disk

| What | Measured size |
| --- | --- |
| Lean toolchain (`~/.elan`) | 6.3 GB |
| Haskell toolchain (`~/.ghcup`) | 3.6 GB |
| Rust toolchains and Cargo | 1.8 GB |
| Verus, vcpkg and C++ tools | 0.9 GB |
| Build trees: Dafny, Rust with Verus | about 2.5 GB each |
| Build trees: Lean, C++ | about 0.9 GB each |
| Build tree: Haskell | 0.2 GB |

Allow 30 GB free for all toolchains and one working copy, and about 8 GB for
each further copy that is built. An SSD matters more than spare processor
speed for builds.

## Measured

Time on the reference laptop for 1000 sampled games of one matchup, one
process each:

| Build | Time | Peak memory |
| --- | --- | --- |
| C++, release | 2.3 s | 5 MB |
| Rust with Verus, release | 3.0 s | 3 MB |
| Lean | 13.5 s | 64 MB |
| Haskell | 23.6 s | 13 MB |
| C++, sanitizers | 46.8 s | 448 MB |

Exact solving times and memory for particular decks are in
[dafny/tests/README.md](dafny/tests/README.md).

## Buying a machine

For verification, memory comes first: 32 GB lets one heavy proof run beside
other work. For sampling and exact solving, cores come first.
