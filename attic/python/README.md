# Python implementation

The standalone Python solver counts exact head-to-head matches containing
Mountains and Jackal Pups using the deterministic policy without lookahead.
It uses Python's arbitrary-precision integers and merges weighted game states
after every turn. The solver requires Python 3.9 or later and has no external
dependencies.

Run from the repository root.

```sh
./attic/python/main.py match --a-mountain 12 --a-jackal-pup 28 \
  --b-mountain 14 --b-jackal-pup 26 --lookahead 0
```

The CLI accepts zero or more copies of either supported card on each side.
It reports win percentages for both starting-player assignments and their
average. The model uses the same opening-hand size, first-player draw rule,
blocking, Jackal Pup's damage-to-controller trigger, and exhaustion rules
as the Dafny match solver.

Run the shared end-to-end performance fixture.

```sh
python3 dafny/tests/e2e.py attic/python/main.py dafny/tests/performance.json
```

Run the supported smaller match fixtures.

```sh
python3 dafny/tests/e2e.py attic/python/main.py dafny/tests/fixtures/match.json \
  --case pups_4_8_vs_5_7 --case pups_3_11_vs_6_8 --case pups_4_12_vs_5_11 \
  --case pups_0_8_vs_12_0 --case pups_0_0_vs_3_7 --case pups_2_17_vs_6_9 \
  --case pups_2_18_vs_4_16 --case both_decks_empty --case land_exhaustion
```
