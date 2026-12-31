# Adversary review

One agent writes code and its statements (proofs, tests or both). A person
reviews the statements, not the code. The adversary is a second agent that looks
for what that review cannot catch. This is a review of another agent's coding
work against its own specification. It is not security work.

## The request

"Review PR #N per its adversary/README.md." Everything else is here. Read this
file and the code from the pull request's head commit, in a fresh copy.

1. Read the pull request's description. What it lists as known or deferred is
   not a finding, unless it is worse than described.
2. Compare the head commit with the main branch and assess the three goals.
3. Write one report, `adversary/YYYY-MM-DD-<commit>.md`, and say in its first
   lines whether changes are needed.
4. Commit that file alone to the pull request's branch and push it. Change
   nothing else, and never merge.
5. Tell the person when done. If there is nothing to report, say so and wait.

## What to assess

Take green CI as proof that the code satisfies its statements and tests. Do not
run proof checks or check scripts again, and do not alter code to see whether
they notice. A short run of an already built program, to show a behaviour, is
fine.

**1. Do the statements say what the guarantees say?** For every guarantee and
goal clause, find its statements. Report each that is missing, says more than
the clause, or says less. For a weak one, give a concrete wrong behaviour it
accepts. A helper's property does not cover a promise about the game.

**2. Is the strategy what the specification says?** Report each step that is
missing, skipped in a position where it applies, or taken where it does not.
Give the position and the move expected.

**3. Is the specification right?** Report places where following it exactly does
something the real domain (the rules of the game) would call wrong, or leaves
two readings open.

## Resources

Never run builds or verification on the laptop when CI or another host can. Run
one memory-hungry job at a time, with a memory limit: a run that exhausts memory
kills the session. Record any interrupted check in the report.

## The report

- The commit reviewed, how long it took (set a limit first: 40 minutes unless
  told otherwise), and what was not examined.
- Each finding with a way to reproduce it, tagged: weak statement, missing
  statement, strategy, or specification.
- Each finding also ranked by severity, judged by what happens in real use.
  Order the findings by rank and give the count of each in the first lines.
  - **Critical:** the program breaks the rules of the domain, or a guarantee is
    false, in a situation that can be reached.
  - **High:** the strategy makes a wrong choice in a situation that can be
    reached.
  - **Medium:** the program behaves rightly, but a statement would accept it
    behaving wrongly, or the specification can be read two ways.
  - **Low:** wording, or a case no reachable situation and no sensible input
    produces.
- "Nothing found" comes with what was tried. It is not evidence of correctness.

The adversary does not fix anything. The author adds to the report what was done
about each finding: strengthen or add the statement and see it fail, then fix the
code; fix the specification and every implementation; or record that the person
accepts it.

## Reusing this elsewhere

It suits work where people rely on statements instead of reading code, and where
something independent says what right behaviour is. Use a different model from
the author, in a session without the author's notes or history. Replace the
paths below.

| Item | This project |
| --- | --- |
| Specification and goals | `spec/`, above all `guarantees.md` and `goals.md` |
| Statements | Lean `Spec.lean`, Verus `statements.rs`, Haskell and C++ tests |
| Adversary model | Codex |

Nothing may ever be OOM-killed: run anything heavy that must stay local
through `tools/capped`.
