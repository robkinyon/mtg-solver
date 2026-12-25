# mtg, in C++

Estimates Magic: The Gathering matchups by playing sampled games. For now the
cards are creatures that cost nothing and blanks, and nobody blocks. The
specification is in `spec/`.

## Setup

- g++ 15.2.0; the build refuses any other version.
- The tools in `requirements.txt`, on `PATH`:

      python3 -m venv ~/mtg-tools
      ~/mtg-tools/bin/pip install -r requirements.txt
      export PATH="$HOME/mtg-tools/bin:$PATH"

- A [vcpkg](https://github.com/microsoft/vcpkg) checkout, with `VCPKG_ROOT` set
  to it. The library versions come from `builtin-baseline` in `vcpkg.json`, so
  the checkout must contain that commit.

## Commands

    ./check.sh                       # everything CI runs
    cmake --preset release           # configure
    cmake --build build/release      # build
    ctest --test-dir build/release   # test
    build/release/apps/mtg/mtg --help
    build/release/apps/mtg/mtg shuffle --cards 3,2,2 --seed 42 --stream 7
    build/release/apps/mtg/mtg play --deck-a 3=10,1=5,0=25 --deck-b 2=17,0=23 --seed 42 --games 40

`check.sh` checks formatting, builds with warnings as errors and tests in three
configurations (release, coverage, address and undefined-behavior sanitizers),
runs `clang-tidy`, and requires 100% line coverage. No line is excluded. It also
fails unless a test names each guarantee of `guarantees.md` up to the latest
finished milestone. The sanitizer build turns on the standard library's bounds
checks as well.

## Guarantees

Tests show them; nothing is proved. Property tests use RapidCheck, with new
random inputs on each run; a failure prints how to repeat it.

## Layout

- `apps/mtg/`: the program, the game it plays (`include/` and `src/game.cpp`) and
  their tests.
- `packages/<name>/`: a library meant for other projects, with its own
  `CMakeLists.txt`, `include/` and `tests/` (and `src/` if it has something to
  compile), added from the top-level `CMakeLists.txt`.
- `packages/seeded-shuffle/`: header-only shuffles of any list, fixed by a seed
  and a stream.
