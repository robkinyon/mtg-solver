# Milestone 2: random numbers and shuffling

Every sampled game starts from shuffled libraries. A shuffle is fixed by a seed
and a stream number, so that any game can be replayed, and every version must
produce the same one.

Guarantees from this milestone: SAFE-1, SAFE-2 and SHUFFLE-1 to SHUFFLE-4 of
[guarantees.md](guarantees.md).

## The generator

All arithmetic is on unsigned 64-bit words and wraps. `gamma` is
`0x9e3779b97f4a7c15`.

    mix(z):  z = (z xor (z >> 30)) * 0xbf58476d1ce4e5b9
             z = (z xor (z >> 27)) * 0x94d049bb133111eb
             return z xor (z >> 31)

    start(seed, stream):  state = mix(mix(seed + gamma) xor stream)
    next:                 state = state + gamma; return mix(state)

This is SplitMix64 with its own way of starting a stream. Use a library only if
it gives exactly these words.

`below(bound)`, for a bound above zero, is a uniform number under it: with
`rejected = 2^64 mod bound`, take words from `next` until one is at least
`rejected`, and return it `mod bound`. This always ends: `gamma` is odd, so the
state visits every word, and `mix` is a bijection.

## The shuffle

For `n` cards, for each `i` from 0 to `n - 1` in turn: let
`j = i + below(n - i)` and swap the cards at `i` and `j`.

Write it so that the swapping takes its draws from outside, apart from the
generator. Then SHUFFLE-3 is a statement about two things:

- for `n` positions, each sequence of draws, the `i`th under `n - i`, gives a
  different ordering, so all `n!` orderings come from exactly one sequence;
- `below` is unbiased: the words it accepts divide evenly among the results.

## The package

The generator and shuffle are meant for other projects: put them in a package of
their own, `seeded-shuffle`, with its own tests, that shuffles a list of
anything and knows nothing of cards.

## The command

    mtg shuffle --cards 3,2,2 --seed 42 --stream 7

prints `0 0 2 2 1 0 1`.

- `--cards` is a comma-separated list of how many copies the deck holds of card
  0, card 1 and so on. The deck lists its cards in card order, all copies of
  card 0 first, and is then shuffled. The counts total at most 10000. An empty
  list is malformed; `--cards 0` is an empty deck.
- `--seed` and `--stream` are decimal numbers from 0 to 2^64 - 1.
- All three options are required.
- The output is one line, the card numbers separated by single spaces; an empty
  deck prints an empty line.
- A missing, repeated or malformed option, or a value out of range, names the
  problem on standard error, prints nothing on standard output and exits 2.

## Record

A [record](audit.md) carries the seed, the game number and both shuffled
libraries. The rules audit computes the shuffles again and refuses any other
order.

## Checks

- Every line of [vectors/shuffle.txt](vectors/shuffle.txt) is reproduced by the
  built program.
- `check.sh` holds the number of the latest finished milestone, now 2, reads
  `guarantees.md` from `spec/` or `../spec/`, and fails unless each ID up to
  that milestone is named where the version demonstrates it.
- Where a test cannot run over every input, it runs over many generated ones
  with a property-testing package.
