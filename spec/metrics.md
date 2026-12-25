# Metrics

One row per milestone and language, filled in when it merges. Tokens and time
are the building agent's, including its fixes. "Failed runs" are CI runs that
failed after the agent said it was done. "Interventions" are times a person or
the coordinating agent had to correct course.

| Milestone | Language | Tokens | Minutes | Failed runs | Interventions | Lines of code | Lines of tests | Disagreements |
|---|---|---|---|---|---|---|---|---|
| 1 | Lean | 107k | 6 | 0 | 0 | 30 | 29 | not run |
| 1 | Haskell | 67k | 8 | 0 | 0 | 24 | 33 | not run |
| 1 | C++ | 74k | 11 | 0 | 0 | 24 | 65 | not run |
| 2 | Lean | 172k | 16 | 0 | 0 | 420 | 116 | not run |
| 2 | Haskell | 95k | 6 | 0 | 0 | 134 | 210 | not run |
| 2 | C++ | 121k | 19 | 0 | 0 | 187 | 447 | not run |

Lines are non-blank and not comments, in the program and its tests; build and
check files are not counted. The three built on one laptop at the same time, so
minutes are rough.

## Notes

- Lean's code at milestone 2 includes 264 lines of theorems and their proofs.
  It proves SAFE-2 and SHUFFLE-1, 3 and 4 (not the last step from unbiased
  draws to equally likely orderings); Haskell and C++ test them.
- Lean at milestone 2: one build used about 13 GB of memory before the agent
  stopped it (the kernel evaluating the generator's arithmetic).
- Lean at milestone 2: while looking for that build, the agent's process listing
  showed the coordinator's command for the Haskell version (commit message and
  pull request text, no code), after its design and proofs were written.
