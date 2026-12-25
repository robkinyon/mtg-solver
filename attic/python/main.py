#!/usr/bin/env python3
"""Run an exact Mountain/Jackal Pup match."""

import argparse

from solver import Deck, analyze_match, complete_deals, percentage


def nonnegative(value: str) -> int:
    count = int(value)
    if count < 0:
        raise argparse.ArgumentTypeError("card counts must be non-negative")
    return count


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    match = commands.add_parser("match", help="count both starting-player assignments")
    for side in ("a", "b"):
        match.add_argument(f"--{side}-mountain", type=nonnegative, default=0)
        match.add_argument(f"--{side}-jackal-pup", type=nonnegative, default=0)
    match.add_argument("--lookahead", type=int, choices=[0], default=0)
    args = parser.parse_args()

    a = Deck(args.a_mountain, args.a_jackal_pup)
    b = Deck(args.b_mountain, args.b_jackal_pup)
    a_starts, b_starts = analyze_match(a, b)
    total = complete_deals(a) * complete_deals(b)
    print(f"Complete deal pairs per seating: {total}")
    print(f"A on the play: A {percentage(a_starts[0], total)}, B {percentage(a_starts[1], total)}")
    print(f"B on the play: A {percentage(b_starts[0], total)}, B {percentage(b_starts[1], total)}")
    print(
        f"Average: A {percentage(a_starts[0] + b_starts[0], 2 * total)}, "
        f"B {percentage(a_starts[1] + b_starts[1], 2 * total)}"
    )


if __name__ == "__main__":
    main()
