# Dafny maintainability review

[DESIGN.md](DESIGN.md) describes the current solver and how to extend it. This review records what the proof cleanup and reorganization addressed and what still needs care.

## Proof cleanup

The two catalog index bounds on opening and scripted turns followed from the equal vector widths and the rule that each card index equals its catalog position. The `BeginTurn` call to `ZeroCountsLength` established a fact about a vector it never built. Removing those three items in a scratch copy of `ed34975` passed the full verifier before the production changes were made.

The cleanup also removed unused factorial and Vandermonde lemmas, folded unit outcome insertion into weighted insertion, and replaced multiple count-prefix definitions and helper proofs with the shared deck sum operations. The explicit enumerator now accepts an empty vector, and its prefix equality lemma only requires that both vectors contain the compared prefix. Opening-hand enumeration uses named predicates for facts common to its recursive steps. Across production and reference files, the refactor reduced explicit `requires`, `ensures`, `invariant`, and `decreases` clauses from 597 to 440 and lemma declarations from 43 to 31. These are source counts, separate from the number of obligations Dafny checks. [OpeningHandSeeding.dfy](src/OpeningHandSeeding.dfy) · [OpeningHandWeights.dfy](src/OpeningHandWeights.dfy) · [DeckEnumeration.dfy](reference/DeckEnumeration.dfy)

Keep conditions that express real assumptions. Deck and catalog widths define what each count coordinate means. An opening hand can use only copies present in the deck. The action measure proves that turn resolution terminates. The frontier requires exact map lookup and disjoint pending keys so path weights cannot be attributed to a different state or consumed twice. Mass conservation alone would not detect a swap between equal-weight states. Positive denominators make normalization safe at the Rust boundary. [TurnEngine.dfy](src/TurnEngine.dfy) · [DrawFrontier.dfy](src/DrawFrontier.dfy) · [NativeMap.dfy](src/NativeMap.dfy) · [ExactFractions.dfy](src/ExactFractions.dfy)

## Organization and interfaces

| Change | Reason |
| --- | --- |
| Separate opening weights and proofs, opening-hand enumeration, and frontier advancement | The public aggregation module can concentrate on the full analysis and its results. Each traversal module owns the facts it needs for its part of the proof. |
| Share count and state mutations | Cards reuse the same hand and permanent operations. The default draw hook handles the common case and card-specific effects stay with the card. |
| Put examples and explicit enumeration under `reference/` | Verification still covers these modules. The Rust CLI translates only the production entry point and its dependencies. A script that ends with cards remaining or requests an unavailable draw has its own result, separate from a complete deal. |
| Make the catalog and resolver enforce shared rules | Catalog flags are unique, nonempty, and distinct from help. The resolver owns the land allowance for all cards, so a new land cannot omit the counter update. |
| Give the native map a generic interface and tighten result contracts | The frontier uses the map to store exact path weights. The solver contract gives the histogram width and positive processed count the Rust CLI relies on. Reference opening probabilities require the hand size to match the clamped draw size. |

## Future changes to evaluate

- Keep the trusted native interface small. Dafny's verification assumes that native lookup returns the value for the exact key. Compare exact buckets with an independent small-deck enumerator when changing key fields, phase order, or store behavior.
- Keep the existing termination measure until a card requires a different one. Effects that draw while resolving an action, create permanents, or move them back to hand may need a new progress measure. Additional draws or returning cards to the library also change the frontier model. [TurnEngine.dfy](src/TurnEngine.dfy) · [DrawFrontier.dfy](src/DrawFrontier.dfy)
- Give the play policy its own interface when the solver starts evaluating alternate choices. Lotus currently estimates pending mana and damage under the deterministic policy. A richer model needs to specify how to compare choices and how that changes the interpretation of the outcome distribution. [CardCatalog.dfy](src/CardCatalog.dfy)
- Prefer small proof changes. A mathematically redundant assertion can still make automation stable or explain an important lemma. Treat removal as a candidate until verification succeeds within the normal resource budget. Cross-module termination settings and assertion isolation should be assessed separately from domain constraints.

## Detecting redundant proof code

Dafny 4.11.0 can report unused assumptions, contradictory assumptions, and suggestions for hiding assertions or reveals via `dafny verify --analyze-proofs`. Use the production and reference source lists from `run.sh`. An initial CI job can run with `--allow-warnings --log-format text` and report new findings separately from ordinary verification failures. A small probe found both an unused `requires` and a vacuous `ensures`. It also missed an implied requirement that supported another redundant assertion. [Dafny proof dependency reference](https://dafny.org/v4.11.0/DafnyRef/DafnyRef#sec-analyzing-proof-dependencies) · [Dafny team's explanation of proof cores](https://dafny.org/blog/2023/10/27/proof-dependencies/)

For a stronger check on changed code, make a scratch copy and remove one candidate precondition, invariant, proof step, or explicit termination measure. Reverify with the same pinned Dafny and Z3 versions and compare proof resource use. Passing shows that this version of the proof can establish its obligations without the candidate. A timeout is inconclusive. Keep client-side proof examples when evaluating postconditions, since removing a postcondition weakens the contract even if the implementation still verifies. Removing one item at a time also cannot rule out groups of mutually redundant facts. [DARe proof reduction study](https://arxiv.org/abs/1706.04023)

Check for unused declarations separately using reachability over resolved symbols. Account for production exports, reference examples, and Rust consumers before treating a declaration as dead. Dafny verifies uncalled lemmas and its dependency report does not by itself flag them. No automated redundancy check can certify that every remaining clause is necessary or worth keeping.
