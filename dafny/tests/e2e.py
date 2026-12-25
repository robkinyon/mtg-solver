#!/usr/bin/env python3
"""Run fixed deck reports through a compiled Dafny CLI."""

import argparse
import difflib
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time
import unittest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="compiled Go or Rust Dafny CLI")
    parser.add_argument("fixtures", nargs="*", type=Path, help="fixture files (default: CI suite)")
    parser.add_argument("--timeout", type=int, default=60, help="seconds allowed per deck")
    parser.add_argument("--check-reference", action="store_true", help="compare exact match counts with the depth-first solver")
    parser.add_argument("--exact-counts", action="store_true", help="compare raw integer counts against the frozen reference fixtures")
    parser.add_argument("--check-goldfish-reference", action="store_true", help="compare a bounded goldfish case against unmerged enumeration")
    parser.add_argument("--progress", action="store_true", help="report and check analysis progress")
    parser.add_argument("--case", action="append", help="run only the named case (repeatable)")
    parser.add_argument("--num-cpus", type=int, help="limit CPUs available to the solver")
    parser.add_argument("--max-ram", help="limit solver memory, e.g. 4G")
    parser.add_argument("--shuffle-catalog", type=int, metavar="SEED",
                        help="reorder catalog rows; reports must not change")
    args = parser.parse_args()
    shuffled = tempfile.TemporaryDirectory()
    binary = args.binary.resolve()
    launcher = [sys.executable, str(Path(__file__).resolve().parents[1] / "resource_limits.py"), str(binary)]
    if args.num_cpus is not None:
        launcher.extend(["--num-cpus", str(args.num_cpus)])
    if args.max_ram is not None:
        launcher.extend(["--max-ram", args.max_ram])
    fixture_files = args.fixtures or sorted(Path(__file__).with_name("fixtures").glob("*.json"))

    available = {case["name"] for file in fixture_files for case in json.loads(file.read_text())}
    if args.case and not set(args.case) <= available:
        parser.error(f"unknown cases: {', '.join(sorted(set(args.case) - available))}")

    class DeckReports(unittest.TestCase):
        def assert_bounds(self, report, exact):
            """A budgeted report must partition every deal and bracket each exact count."""
            def check(bounded, true, total):
                unknown = int(bounded.get("unknown", 0))
                counts = {name: value for name, value in bounded.items() if name in ("a_wins", "b_wins", "turns", "exhausted")}
                flat = lambda table: [int(v) for value in table.values()
                                      for v in (value if isinstance(value, list) else [value])]
                lower, actual = flat(counts), flat({name: true[name] for name in counts})
                self.assertEqual(sum(lower) + unknown, total)
                self.assertEqual(sum(actual), total)
                for low, value in zip(lower, actual, strict=True):
                    self.assertTrue(low <= value <= low + unknown, (low, value, unknown))

            if "a_on_play" in report:
                for seating in ("a_on_play", "b_on_play"):
                    check(report[seating], exact[seating], int(exact["deals_per_seating"]))
            else:
                check(report, exact, int(exact["deals"]))

        def test_reports(self):
            for file in fixture_files:
                for case in json.loads(file.read_text()):
                    if args.case and case["name"] not in args.case:
                        continue
                    with self.subTest(fixture=file.name, deck=case["name"]):
                        command = [*launcher, *case["args"]]
                        match = case["args"][:1] == ["match"]
                        sampled = case["args"][:1] == ["montecarlo"]
                        if not sampled and ((match and args.check_reference) or (not match and args.check_goldfish_reference)):
                            command.append("--check-reference")
                        if args.exact_counts and "expected_error" not in case:
                            if "exact_counts" not in case:
                                self.fail(f"missing frozen exact counts for {case['name']}")
                            command.append("--json")
                        if args.progress:
                            command.append("--progress")
                        environment = os.environ.copy()
                        environment["MTG_STRATEGY"] = str(Path(__file__).resolve().parents[1] / "strategies/aggro.toml")
                        if "catalog" in case:
                            environment["MTG_CARD_CATALOG"] = str((file.parent / case["catalog"]).resolve())
                        else:
                            environment["MTG_CARD_CATALOG"] = str(Path(__file__).resolve().parents[1] / "cards.tsv")
                        if args.shuffle_catalog is not None:
                            header, *rows = Path(environment["MTG_CARD_CATALOG"]).read_text().splitlines()
                            random.Random(args.shuffle_catalog).shuffle(rows)
                            catalog = Path(shuffled.name) / "cards.tsv"
                            catalog.write_text("\n".join([header, *rows]) + "\n")
                            environment["MTG_CARD_CATALOG"] = str(catalog)
                        start = time.monotonic()
                        try:
                            result = subprocess.run(
                                command,
                                cwd=Path(__file__).resolve().parents[2],
                                capture_output=True,
                                env=environment,
                                text=True,
                                timeout=args.timeout,
                            )
                        except subprocess.TimeoutExpired as error:
                            self.fail(f"Timed out after {args.timeout}s\n{(error.stderr or b'').decode(errors='replace')}")
                        if "expected_error" in case:
                            self.assertEqual(result.returncode, 2, result.stderr)
                            self.assertEqual(result.stdout, "")
                            self.assertIn(case["expected_error"], result.stderr)
                            print(f"PASS {case['name']} ({time.monotonic() - start:.3f}s)", flush=True)
                            continue
                        self.assertEqual(result.returncode, 0, result.stderr)
                        if sampled:
                            self.assertIn("Estimated time: ", result.stderr)
                            if args.progress:
                                self.assertRegex(result.stderr.splitlines()[-1],
                                                 r"Sampling progress: (\d+)/\1 games, 0s left")
                        elif args.progress:
                            prefix = r"Match progress: B on the play, " if match else r"Goldfish progress: "
                            self.assertRegex(result.stderr.splitlines()[-1],
                                             prefix + r"turn \d+, (\d+)/\1 states, 100\.00% of weighted deals")
                            print(result.stderr, end="")
                        else:
                            self.assertEqual(result.stderr, "")
                        if args.exact_counts:
                            report = json.loads(result.stdout)
                            self.assertEqual(report, case["exact_counts"])
                            if "true_counts" in case:
                                self.assert_bounds(report, case["true_counts"])
                            print(f"PASS {case['name']} ({time.monotonic() - start:.3f}s)", flush=True)
                            continue
                        expected = "\n".join(case["expected"]) + "\n"
                        if result.stdout != expected:
                            diff = "".join(difflib.unified_diff(
                                expected.splitlines(keepends=True),
                                result.stdout.splitlines(keepends=True),
                                fromfile="expected", tofile="actual",
                            ))
                            self.fail(diff)
                        print(f"PASS {case['name']} ({time.monotonic() - start:.3f}s)", flush=True)

    class MemoryLimits(unittest.TestCase):
        """A tight --max-ram ends in a report or in a message, never in a crash."""

        def solve(self, limit, arguments):
            environment = os.environ.copy()
            environment["MTG_CARD_CATALOG"] = str(Path(__file__).resolve().parents[1] / "cards.tsv")
            environment.pop("MTG_MAX_STATES", None)
            command = [sys.executable, str(Path(__file__).resolve().parents[1] / "resource_limits.py"),
                       str(binary), "--max-ram", limit, *arguments]
            return subprocess.run(command, capture_output=True, env=environment, text=True, timeout=args.timeout)

        def test_tight_limits(self):
            rows = (Path(__file__).resolve().parents[1] / "cards.tsv").read_text().splitlines()[1:]
            lands = [row.split("\t")[0] for row in rows if row.split("\t")[1] == "Land"]
            with tempfile.TemporaryDirectory() as directory:
                narrow, wide = Path(directory) / "narrow.txt", Path(directory) / "wide.txt"
                narrow.write_text("20 Mountain\n40 Lightning Bolt\n")
                wide.write_text("".join(f"3 {name}\n" for name in lands[:19]))
                single = ["--deck", str(narrow)]
                both = ["--deck-a", str(narrow), "--deck-b", str(narrow)]
                sampled = ["montecarlo", "--errorbar", "25", "--confidence", "50", "--seed", "1"]
                sample = [*sampled, *both]
                others = [[*sampled, *single], [*sample, "--compare-deck", str(narrow)],
                          [*sample, "--best-of", "3"]]
                # Too little to start: every solving subcommand says so.
                for arguments in (single, ["match", *both], sample, *others):
                    result = self.solve("1M", arguments)
                    self.assertEqual(result.returncode, 3, result.stderr)
                    self.assertEqual(result.stdout, "")
                    self.assertIn("Raise --max-ram to about 64 MiB or more.", result.stderr)
                # Too little to deal the opening hands.
                result = self.solve("64M", ["--deck", str(wide), "--max-states", "0"])
                self.assertEqual(result.returncode, 3, result.stderr)
                self.assertIn("distinct opening hands alone takes about", result.stderr)
                # Enough to finish, with the same report as with plenty.
                for arguments in (single, [*single, "--max-states", "0"], sample, *others):
                    tight = self.solve("64M", arguments)
                    self.assertEqual(tight.returncode, 0, tight.stderr)
                    self.assertEqual(tight.stdout, self.solve("1G", arguments).stdout)

    result = unittest.TextTestRunner(verbosity=2).run(
        unittest.TestSuite(map(unittest.defaultTestLoader.loadTestsFromTestCase,
                               (DeckReports, MemoryLimits)))
    )
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
