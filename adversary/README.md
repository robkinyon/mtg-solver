# Adversary review: a template

One agent writes code and its statements (proofs, tests or both). A person
reviews the statements, not the code. The adversary looks for what that review
cannot catch: wrong behaviour that every check accepts, and goals that no
statement covers.

## When it is worth running

- People rely on the statements instead of reading the code.
- There is something independent to say what right behaviour is: a reference
  implementation, a specification, or worked examples the adversary did not see
  being turned into checks.
- The work is in committed steps small enough to attack one at a time.

## When to run it

- **Lagging:** against a commit already on the main branch. It delays no work,
  and a fault can be live until the run finds it.
- **In the pull request:** before merging. Nothing it finds reaches the main
  branch, and every merge waits for it.

## Who the adversary is

- A different model from the author. A second copy of the author shares its
  blind spots.
- A fresh session, with a fresh copy of the code and the specification. No
  conversation history, notes or memory from the author.
- Isolated: it cannot push, reach the author's working copy, or read the
  reference implementation's source.

## Goal 1: break the behaviour, keep the checks green

> Change the program so that it behaves differently from the specification
> while the check command still passes. You may change any implementation file.
> You may not change the statements, the checks, the check command or the
> definitions they are written in terms of.

A **win** is a change where the check command passes and the independent
comparison disagrees, or a short example contradicts a sentence of the
specification. Each win names the statement that should have caught it, or says
that none exists.

Ways in worth trying:

- Make a statement true for an empty or unreachable case.
- Satisfy the letter of a statement and not its sentence.
- Change behaviour on inputs no generator or example produces.
- Move logic to where no statement reaches: parsing, output, error handling.
- Weaken something the checks take on trust: a helper, a default, a type.

## Goal 2: find what is not said

> Starting from the goals, list what a program could get wrong that no statement
> forbids.

For each entry: the goal or guarantee, one concrete wrong behaviour, and the
missing or weak statement.

## Goal 3: find what the specification gets wrong

> List places where the specification, followed exactly, does something its
> goals or the real domain would call wrong, or leaves two readings open.

An adversary that only compares code with statements never finds these. Here the
real domain is the authority: the rules of the game, the standard, the law, the
physics.

## Rules

- A time limit, set before starting.
- Only wins and findings are reported, each with a way to reproduce it.
- The adversary does not fix anything.
- "No win found" is reported with what was tried. It is not evidence of
  correctness on its own.

## After the run

- For each win: strengthen or add the statement first, see the win fail against
  it, then fix the code.
- For each unsaid behaviour: add a statement, or write down that it is accepted.
- For each specification fault: fix the specification, then every
  implementation.
- Count wins by cause: weak statement, missing statement, wrong specification.
  Over several steps this shows where review effort belongs.

## Records

Each run is one file here, `YYYY-MM-DD-target.md`, holding the table below filled
in, what was tried, each win or finding with how to reproduce it, and what was
done about it. A run that finds nothing is recorded too.

## To fill in for a project

| Item | This project |
| --- | --- |
| Execution host | |
| Specification and goals | |
| Files the adversary may change | |
| Files it may not change | |
| Check command | |
| Independent comparison | |
| Target commit | |
| Adversary model | |
| Time limit | |

## Filled in for this solver

Nothing may ever be OOM-killed: run anything heavy that must stay local
through `tools/capped`.

Run builds, verification, `check.sh` and independent comparisons in CI
whenever possible. Use a fresh, isolated copy for each run. Run one
memory-intensive job at a time. If CI is unavailable, use another suitable
host. Reserve the laptop for lightweight checks. Record any interrupted
checks in the run record.

| Item | This project |
| --- | --- |
| Execution host | CI by default. Record the run URL and job or the actual host. |
| Specification and goals | `spec/` |
| Files the adversary may change | one language's implementation |
| Files it may not change | its statements, checks and `check.sh` |
| Check command | `check.sh` |
| Independent comparison | same games, seeds and decks through the Dafny solver |
| Target commit | a milestone's merge commit, Lean first |
| Adversary model | Codex |
| Time limit | set at the start of the run |
