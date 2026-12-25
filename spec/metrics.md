# Metrics

One row per milestone and language, filled in when it merges. Tokens and time
are the building agent's, including its fixes. "Failed runs" are CI runs that
failed after the agent said it was done. "Interventions" are times a person or
the coordinating agent had to correct course.

| Milestone | Language | Tokens | Minutes | Failed runs | Interventions | Lines of code | Lines of tests |
|---|---|---|---|---|---|---|---|
| 1 | Lean | 107k | 6 | 0 | 0 | 30 | 29 |
| 1 | Haskell | 67k | 8 | 0 | 0 | 24 | 33 |
| 1 | C++ | 74k | 11 | 0 | 0 | 24 | 65 |

Lines are non-blank and not comments, in the program and its tests; build and
check files are not counted. The three built on one laptop at the same time, so
minutes are rough.
