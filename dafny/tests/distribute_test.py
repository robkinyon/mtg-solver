#!/usr/bin/env python3
"""Check that runs spread by distribute.py report what one run does. SSH is stubbed: each
"host" is a directory on this machine, so no network or other host is used."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CLI = None

# A stand-in for ssh taking the destination and a shell script. The host named
# "down" cannot be reached, and "flaky" fails after its first range of games.
STUB = """#!/bin/sh
host=$1
case $host in
down) echo "cannot reach $host" >&2; exit 255 ;;
esac
mkdir -p "$STUB_HOSTS/$host"
cd "$STUB_HOSTS/$host" || exit 255
case "$host $2" in
flaky*--from-game*)
    if [ -e played ]; then echo "connection lost" >&2; exit 255; fi
    touch played ;;
esac
echo "$2" >> "$STUB_HOSTS/commands"
exec sh -c "$2"
"""


class DistributedSampling(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.work = Path(temporary.name)
        self.environment = dict(os.environ, MTG_CARD_CATALOG=str(ROOT / "cards.tsv"),
                                MTG_STRATEGY=str(ROOT / "strategies/aggro.toml"),
                                STUB_HOSTS=str(self.work / "hosts"))
        self.a = self.deck("a.txt", "3 Black Lotus\n9 Jackal Pup\n")
        self.b = self.deck("b.txt", "3 Black Lotus\n9 Lightning Bolt\n")
        self.other = self.deck("other.txt", "3 Black Lotus\n5 Jackal Pup\n4 Mogg Flunkies\n")
        stub = self.deck("ssh", STUB)
        os.chmod(stub, 0o755)
        self.ssh = stub
        self.settings = ["--errorbar", "5", "--confidence", "95", "--seed", "11", "--lookahead", "0"]
        self.match = [*self.settings, "--deck-a", self.a, "--deck-b", self.b]

    def deck(self, name, text):
        path = self.work / name
        path.write_text(text)
        return str(path)

    def one_run(self, options):
        return subprocess.run([CLI, "montecarlo", *options], capture_output=True, text=True,
                              env=self.environment, timeout=300, check=True).stdout

    def distribute(self, hosts, options, status=0):
        hosts_file = self.deck("hosts.txt", "# a comment\n" + "\n".join(hosts) + "\n")
        result = subprocess.run(
            [sys.executable, str(ROOT / "distribute.py"), "--hosts", hosts_file, "--cli", CLI,
             "--ssh", self.ssh, "--probe-games", "32", *options],
            capture_output=True, text=True, env=self.environment, timeout=300)
        self.assertEqual(result.returncode, status, result.stderr)
        return result

    def test_reports_match_one_run(self):
        runs = {
            "match": self.match,
            "goldfish": [*self.settings, "--deck", self.a],
            "paired": [*self.match, "--compare-deck", self.other],
            "json": [*self.match, "--json"],
            "best of": [*self.match[2:], "--errorbar", "20", "--best-of", "3", "--sideboarded-deck-a", self.a,
                        "--sideboarded-strategy-b", str(ROOT / "strategies/aggro.toml")],
        }
        for name, options in runs.items():
            with self.subTest(name):
                shutil.rmtree(self.work / "hosts", ignore_errors=True)
                result = self.distribute(["one", "two", "down", "flaky"], options)
                self.assertEqual(result.stdout, self.one_run(options))
                self.assertIn("Dropping down: cannot reach down", result.stderr)
                self.assertIn("Dropping flaky: connection lost", result.stderr)

    def test_hosts_get_the_limits_and_their_own_files(self):
        options = ["--max-ram", "1G", "--num-cpus", "1", *self.match[2:], "--errorbar", "20", "--best-of", "3",
                   "--sideboarded-deck-a", self.a, "--sideboarded-strategy-b", str(ROOT / "strategies/aggro.toml")]
        self.distribute(["one"], options)
        played = [line for line in (self.work / "hosts/commands").read_text().splitlines()
                  if " ./cli " in line]
        self.assertTrue(played)
        for line in played:
            self.assertIn("resource_limits.py ./cli --max-ram 1G --num-cpus 1 montecarlo", line)
            # A host has none of this machine's paths.
            self.assertNotIn(str(self.work), line)
            self.assertNotIn(str(ROOT), line)

    def test_unreasonable_limits_are_refused(self):
        for limit, diagnostic in [("lots", "--max-ram: expected a positive size"),
                                  ("1000000T", "exceeding the available limit"),
                                  ("1M", "Raise --max-ram")]:
            with self.subTest(limit):
                result = self.distribute(["one"], ["--max-ram", limit, *self.match],
                                         status=2 if limit == "lots" else 1)
                self.assertIn(diagnostic, result.stderr)
                self.assertEqual(result.stdout, "")

    def test_no_host_left(self):
        result = self.distribute(["down"], self.match, status=1)
        self.assertIn("No host is left", result.stderr)
        self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("usage: distribute_test.py DAFNY_CLI")
    CLI = str(Path(sys.argv.pop(1)).resolve())
    unittest.main()
