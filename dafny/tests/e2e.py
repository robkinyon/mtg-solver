#!/usr/bin/env python3
"""Run fixed deck reports through a compiled Dafny CLI."""

import argparse
import difflib
import json
from pathlib import Path
import subprocess
import time
import unittest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="compiled Go or Rust Dafny CLI")
    parser.add_argument("fixtures", nargs="*", type=Path, help="fixture files (default: CI suite)")
    parser.add_argument("--timeout", type=int, default=60, help="seconds allowed per deck")
    parser.add_argument("--check-reference", action="store_true", help="compare exact match counts with the depth-first solver")
    parser.add_argument("--progress", action="store_true", help="report and check match progress")
    parser.add_argument("--case", action="append", help="run only the named case (repeatable)")
    args = parser.parse_args()
    binary = args.binary.resolve()
    fixture_files = args.fixtures or sorted(Path(__file__).with_name("fixtures").glob("*.json"))

    available = {case["name"] for file in fixture_files for case in json.loads(file.read_text())}
    if args.case and not set(args.case) <= available:
        parser.error(f"unknown cases: {', '.join(sorted(set(args.case) - available))}")

    class DeckReports(unittest.TestCase):
        def test_reports(self):
            for file in fixture_files:
                for case in json.loads(file.read_text()):
                    if args.case and case["name"] not in args.case:
                        continue
                    with self.subTest(fixture=file.name, deck=case["name"]):
                        command = [str(binary), *case["args"]]
                        match = case["args"][:1] == ["match"]
                        if match and args.check_reference:
                            command.append("--check-reference")
                        if match and args.progress:
                            command.append("--progress")
                        start = time.monotonic()
                        try:
                            result = subprocess.run(
                                command,
                                capture_output=True,
                                text=True,
                                timeout=args.timeout,
                            )
                        except subprocess.TimeoutExpired as error:
                            self.fail(f"Timed out after {args.timeout}s\n{(error.stderr or b'').decode(errors='replace')}")
                        self.assertEqual(result.returncode, 0, result.stderr)
                        if match and args.progress:
                            self.assertRegex(result.stderr.splitlines()[-1],
                                             r"B on the play, turn \d+, (\d+)/\1 states, 100\.00% of weighted deals")
                            print(result.stderr, end="")
                        else:
                            self.assertEqual(result.stderr, "")
                        expected = "\n".join(case["expected"]) + "\n"
                        if result.stdout != expected:
                            diff = "".join(difflib.unified_diff(
                                expected.splitlines(keepends=True),
                                result.stdout.splitlines(keepends=True),
                                fromfile="expected", tofile="actual",
                            ))
                            self.fail(diff)
                        print(f"PASS {case['name']} ({time.monotonic() - start:.3f}s)", flush=True)

    result = unittest.TextTestRunner(verbosity=2).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(DeckReports)
    )
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
