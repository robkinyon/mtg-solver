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
| 3 | Lean | 98k | 7 | 0 | 0 | 879 | 156 | 0 |
| 3 | Haskell | 197k | 12 | 0 | 0 | 285 | 560 | 0 |
| 3 | C++ | 219k | 31 | 0 | 0 | 431 | 1078 | 0 |
| 4 | Lean | 115k | 15 | 0 | 0 | 988 | 203 | 0 |
| 4 | Haskell | 114k | 12 | 0 | 0 | 346 | 738 | 0 |
| 4 | C++ | 134k | 21 | 0 | 0 | 510 | 1322 | 0 |
| 1–4 | Rust + Verus | 84k | 69 | 0 | 0 | 2632 | 330 | 0 |
| 5 | Lean | 248k | 38 | 0 | 0 | 2817 | 534 | 0 |
| 5 | Haskell | 239k | 49 | 0 | 0 | 770 | 1769 | 0 |
| 5 | C++ | 346k | 67 | 0 | 0 | 1255 | 2602 | 0 |
| 5 | Rust + Verus | 190k | 147 | 0 | 0 | 9562 | 472 | 0 |
| 6 | Lean | 244k | 128 | 0 | 2 | 7328 | 821 | 0 |
| 6 | Haskell | 137k | 185 | 0 | 1 | 1358 | 2680 | 0 |
| 6 | C++ | 155k | 187 | 0 | 1 | 2089 | 4162 | 0 |
| 6 | Rust + Verus | 153k | 197 | 1 | 1 | 20637 | 850 | 0 |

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
- Milestone 3: each version matched Dafny on 24,696 games. Haskell's and C++'s
  tokens and minutes cover two agents, the game and then the clause statements.
  Lean's cover the game only: the coordinating agent wrote its statements and
  clause proofs, without measuring them, so those rows are not comparable.
- Milestone 4: each version matched Dafny on 24,696 games. One agent per
  language wrote the code, the statements and the proofs or checks, so these rows
  are comparable.
- Rust + Verus, milestones 1 to 4: built afterwards by one agent, from chapters
  the other three had already tested, so tokens and minutes are not comparable.
  Its lines of code include specifications and proofs. It matched Dafny on
  24,696 games.
- Milestone 5: the chapter was corrected twice while the agents were building
  (payment and land drops, then lands that make no mana), so tokens and time
  include that rework. Each version matched a reference model written from the
  chapter on 18,000 games.
- Milestone 5: review then changed the design (tapped permanents, hands as lists
  of cards, a mana pool, seven phases). Tokens and minutes in the Lean, Haskell
  and C++ rows are the first build; rebuilding took about a further 84, 76 and
  122 minutes, and Lean needed a fix for a slow strategy. Rust + Verus was built
  once, on the final design, so its tokens and minutes are not comparable.
- Milestone 5 lines are the finished programs, counted by one script. For Lean at
  milestone 4 that script gives 820 and 272, not the 988 and 203 recorded then.
- Milestone 6: tokens are the largest context one builder reported, minutes the
  total of its runs. Rust + Verus lost the time of one run to a usage limit, so
  its minutes are low. Each version matched the reference model on 18,000 games.
  An intervention is a correction to the coordinating agent's reading of the
  chapter or to the version's behaviour.
- Milestone 6: the comparisons did not catch three versions skipping the
  declare-blockers step when every attacker had left (508.8), because it rarely
  changes a winner.
