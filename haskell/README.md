# mtg (Haskell)

Estimates Magic: The Gathering matchups by playing sampled games. So far the
program shuffles a deck, and plays games between decks of lands, creatures and
instants read from a TOML card file, with combat and the stack. The specification is in [spec/](spec/).

## Commands

Needs GHC 9.12.5 and cabal 3.16 (`ghcup install ghc 9.12.5`), and `cabal update`
once.

On a laptop or shared host, run these as `../tools/capped COMMAND`, so that nothing is
ever OOM-killed (see [AGENTS.md](../AGENTS.md)).

```sh
cabal build all              # build, with warnings as errors
cabal test all               # run the tests
cabal run mtg -- --version   # run the program
cabal run mtg -- shuffle --cards 3,2,2 --seed 42 --stream 7
cabal run mtg -- play --cards spec/vectors/cards.toml \
    --deck-a "Test Jackal=20,Mountain=20" --deck-b "Grizzly Bears=18,Forest=22" --seed 42 --games 40
./check.sh                   # everything CI runs (x86-64 Linux)
```

To change dependencies, edit the `.cabal` file, delete `cabal.project.freeze`,
run `cabal update` and then `cabal freeze`.

## Layout

- `mtg/` is the program. In `mtg/src/Mtg/`, `Card.hs` holds cards, the card
  file and decks (`Toml.hs` wraps the TOML package), `Game.hs` the rules and
  every legal move, `Strategy.hs` which of them a player picks, and `Sample.hs`
  the sampled games.
- `turn-game/` is the layer the game is built on, for any game of two players
  who move in turn: a package for other projects too.
- `seeded-shuffle/` is the generator and the shuffle, for any list: a package
  for other projects too.

Another such package gets a directory beside these, which `cabal.project` picks
up by itself, and a coverage line in `check.sh`.

## Checks

- `-Wall` and further warnings, all errors.
- hlint, pinned and fetched by `check.sh`. `.hlint.yaml` also forbids the
  partial functions of the standard libraries.
- Line coverage is measured with GHC's HPC, which is finer than lines: it counts
  expressions, alternatives, guards and declarations, and `check.sh` requires
  100% of each, of the program as the tests run it and of each library under its
  own tests. No code is excluded. The tests' own modules are not measured.
- Every guarantee in `spec/guarantees.md` up to the milestone `check.sh` names
  must appear in the name of a test that ran.
- Every clause in `spec/goals.md` up to that milestone needs its statement and
  a check that ran.
- A test that names a clause or a SHUFFLE guarantee needs `Spec:` and `Why:`
  comments above it.

## What a person reviews

- `mtg/test/Statements.hs`: each clause as a function that returns a truth value.
- `mtg/test/Generators.hs`: the inputs they are tried on.
- `mtg/test/Document.hs`: the card files the statements speak of, and what
  counts as the same file in another order.
- The definitions: `mtg/src/Mtg/` and `turn-game/src/TurnGame.hs`.
- `check.sh`.
