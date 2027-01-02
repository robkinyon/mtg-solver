# Specification

One solver, built several times from the same words: in Lean, Haskell, C++ and
Rust with Verus.
It estimates Magic: The Gathering matchups by playing sampled games. It does not
solve games exactly.

The point of building it more than once is to learn how much each language helps or
hinders an agent turning a specification into correct, fast code.

## Milestones

[events.md](events.md) defines what the rules report as they go, which
milestones 3 to 6 each add to.

Every version finishes milestone N before any starts milestone N+1. Each
milestone has a chapter here, merged before the work starts.

| | Milestone | Chapter |
|---|---|---|
| 1 | Project setup | [01-setup.md](01-setup.md) |
| 2 | Random numbers and shuffling | [02-shuffling.md](02-shuffling.md) |
| 3 | A tiny runnable game | [03-first-game.md](03-first-game.md) |
| 4 | The general turn-game layer | [04-turn-game.md](04-turn-game.md) |
| 5 | Cards, mana and turns | [05-cards-mana-turns.md](05-cards-mana-turns.md) |
| 6 | Combat and spells, including responses on the opponent's turn | [06-combat-spells.md](06-combat-spells.md) |
| 7 | Card mechanics, in three parts | [07-mechanics.md](07-mechanics.md) |
| 8 | Strategy files and lookahead | |
| 9 | Parallel runs, error bars and the full command line | |
| 10 | Performance | |

Seeded games must come out the same in every version and in the Dafny solver,
which serves as the check until it is retired. Fixes to the game rules come
after all three reach that point.

## Guarantees

[guarantees.md](guarantees.md) lists what every version has to demonstrate, each
with an ID such as `SHUFFLE-1`. Lean and Rust with Verus prove each one. Haskell and C++ test it; C++
has no proofs. Every version names the ID where it does so, and its checks fail
if an ID from a finished milestone is missing.

[goals.md](goals.md) sets those guarantees under the solver's goals and splits
them into clauses, each with a statement that is reviewed apart from its proof.
It covers everything through milestone 7, part 7A; a clause of later work
reads *to do*.

## Rules of the comparison

- A fresh agent builds each version from this directory and the files a chapter
  names. It does not read the other versions or the Dafny solver.
- All agents get the same model, effort and brief.
- A chapter that proves unclear is fixed here, for everyone.
- [metrics.md](metrics.md) records what each milestone took.
