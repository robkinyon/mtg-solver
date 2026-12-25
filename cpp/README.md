# mtg, in C++

Estimates Magic: The Gathering matchups by playing sampled games. For now the
program only identifies itself. The specification is in `spec/`.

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

`check.sh` checks formatting, builds with warnings as errors and tests in three
configurations (release, coverage, address and undefined-behavior sanitizers),
runs `clang-tidy`, and requires 100% line coverage. No line is excluded.

## Layout

- `apps/mtg/`: the program and its tests.
- `packages/<name>/`: a library meant for other projects, with its own
  `CMakeLists.txt`, `include/`, `src/` and `tests/`, added from the top-level
  `CMakeLists.txt`. There are none yet.
