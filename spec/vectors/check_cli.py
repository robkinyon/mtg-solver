"""Shared checks of the executable boundary. Run with the path to mtg."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

VECTORS = Path(__file__).resolve().parent
BINARY = Path(sys.argv[1]).resolve()


def run(*args, expected=None, problem=None):
    result = subprocess.run([BINARY, *args], capture_output=True, check=False)
    if expected is None:
        ok = (result.returncode == 2 and not result.stdout
              and b"usage:" in result.stderr.lower()
              and (problem is None or problem.encode() in result.stderr))
    else:
        ok = (result.returncode == 0 and not result.stderr
              and result.stdout == expected.encode() + b"\n")
    if not ok:
        raise SystemExit(f"{args}: exit {result.returncode}, stdout {result.stdout[:80]!r} "
                         f"({len(result.stdout)} bytes), stderr {result.stderr[:300]!r}")


def options():
    for flag in ("--help", "--version"):
        for bad in ("--bogus", "positional"):
            run(flag, bad, problem=bad)
            run(bad, flag, problem=bad)
    run("--help", "--version")
    run("--version", "--help")


def sparse_shuffles():
    # A singleton cannot move. A longer sparse deck must retain its labels
    # in the same order as the corresponding dense, independently fixed vector.
    for index in (255, 256, 257, 1024):
        run("shuffle", "--cards", "0," * index + "1", "--seed", "0", "--stream", "0",
            expected=str(index))
    counts = "3," + "0," * 255 + "2," + "0," * 255 + "2"
    run("shuffle", "--cards", counts, "--seed", "42", "--stream", "7",
        expected="0 0 512 512 256 0 256")


def games(cards):
    def play(a, b, seed, count):
        return ("play", "--cards", str(cards), "--deck-a", a, "--deck-b", b,
                "--seed", seed, "--games", str(count))

    # The opener skips the draw. The other player immediately loses.
    empty = "Kite=0" if cards.suffix == ".tsv" else "Test Kite=0"
    for count in (1, 2, 65535, 65536, 100000):
        run(*play(empty, empty, "0", count), expected="AB" * (count // 2) + "A" * (count % 2))
    # The same seed fixes the first games, whatever the requested run length.
    row = next(line for line in (VECTORS / "play.txt").read_text().splitlines()
               if not line.startswith("#") and line.split("|")[2] == "42")
    a, b, seed, _, winners = row.split("|")
    run(*play(a, b, seed, 20), expected=winners[:20])
    args = play(a, b, seed, 65536)
    result = subprocess.run([BINARY, *args], capture_output=True, check=False)
    if (result.returncode or result.stderr or len(result.stdout) != 65537
            or not result.stdout.endswith(b"\n") or set(result.stdout[:-1]) - set(b"AB")
            or not result.stdout.startswith(winners.encode())):
        raise SystemExit(f"seed 42, 65536 games: expected prefix {winners}, got {result.stdout[:40]!r}")


def card_limits(cards):
    # Milestone 6 allows zero toughness and removes the creature on resolution.
    for cost, toughness, valid in (("10000", 1, True), ("9999G", 1, True),
                                   ("10001", 1, False), ("10000G", 1, False),
                                   ("0", 0, cards.suffix == ".toml")):
        if cards.suffix == ".tsv":
            row = "name\ttype\tcost\ttap_mana\tpower\ttoughness\tcolors\n"
            row += f"Giant\tCreature\t{cost}\t0\t20\t{toughness}\t0\n"
        else:
            row = f'[[card]]\nname = "Giant"\ntype = "Creature"\nmana_cost = "{cost}"\n'
            row += f"power = 20\ntoughness = {toughness}\n"
        cards.write_text(row)
        run("play", "--cards", str(cards), "--deck-a", "Giant=8", "--deck-b", "Giant=9",
            "--seed", "0", "--games", "1", expected="B" if valid else None)


if __name__ == "__main__":
    catalog = VECTORS / "cards.toml"
    if not catalog.exists():
        catalog = VECTORS / "cards.tsv"
    with tempfile.TemporaryDirectory() as directory:
        # Instrumented Haskell binaries write coverage files to the current directory.
        os.chdir(directory)
        options()
        sparse_shuffles()
        games(catalog)
        card_limits(Path(directory) / catalog.name)
