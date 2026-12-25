"""Regression tests for heuristic candidate generation, ranking, and interrupted searches."""

from fractions import Fraction
import json
import math
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from deck_heuristics import DeckHeuristic, read_profiles, construction_pool
from deck_search import (
    Pair, Standing, add_score, append_record, existing_results, oriented_counts,
    pair_key, parse_counts, percentage, round_pairs, run_match,
)


class DeckSearchTests(unittest.TestCase):
    def test_promising_decks_and_local_improvements(self):
        profiles = read_profiles(ROOT / "cards.tsv")
        pool = construction_pool(profiles, 40)
        heuristic = DeckHeuristic(pool, 40, profiles)
        initial = heuristic.initial(6)
        self.assertEqual(len(initial), 6)
        self.assertEqual(initial, heuristic.initial(6))
        self.assertEqual(len(set(initial)), 6)
        elites = initial[:2]
        improved = heuristic.improve(elites, set(initial), 6)
        self.assertEqual(improved[:2], elites)
        self.assertGreater(len(improved), len(elites))
        self.assertTrue(set(improved[2:]).isdisjoint(initial))
        caps = dict(pool)
        for deck in initial + improved:
            self.assertEqual(sum(count for _, count in deck), 40)
            self.assertTrue(all(0 < count <= caps[name] for name, count in deck))
        for deck in improved[2:]:
            self.assertTrue(any(
                sum(abs(dict(deck).get(name, 0) - dict(parent).get(name, 0)) for name in caps) == 2
                for parent in elites
            ))

    def test_catalog_order_does_not_change_candidates(self):
        header, *rows = (ROOT / "cards.tsv").read_text(encoding="utf-8").splitlines()

        def candidates(catalog):
            profiles = read_profiles(catalog)
            heuristic = DeckHeuristic(construction_pool(profiles, 40), 40, profiles)
            initial = heuristic.initial(6)
            return initial, heuristic.improve(initial[:2], set(initial), 6)

        expected = candidates(ROOT / "cards.tsv")
        with tempfile.TemporaryDirectory() as directory:
            shuffled = Path(directory) / "cards.tsv"
            for seed in range(5):
                order = random.Random(seed).sample(rows, len(rows))
                shuffled.write_text("\n".join([header, *order]) + "\n", encoding="utf-8")
                self.assertEqual(candidates(shuffled), expected)

    def test_construction_limits(self):
        profiles = read_profiles(ROOT / "cards.tsv")
        default = dict(construction_pool(profiles, 60))
        for name in ("Mountain", "Forest", "Swamp", "Island", "Plains"):
            self.assertEqual(default[name], 60)
        for name in ("Black Lotus", "Taiga", "Lightning Bolt"):
            self.assertEqual(default[name], 4)
        heuristic = DeckHeuristic(tuple(default.items()), 60, profiles)
        for deck in heuristic.initial(6):
            self.assertEqual(sum(count for _, count in deck), 60)
            self.assertTrue(all(count <= default[name] for name, count in deck))
        overridden = dict(construction_pool(profiles, 40, 2, 10, [
            ("Black Lotus", 1), ("Taiga", None), ("Lightning Bolt", 0), ("Mountain", 25),
        ]))
        self.assertEqual(overridden["Black Lotus"], 1)
        self.assertEqual(overridden["Taiga"], 40)
        self.assertEqual(overridden["Mountain"], 25)
        self.assertEqual(overridden["Forest"], 10)
        self.assertEqual(overridden["Jackal Pup"], 2)
        self.assertNotIn("Lightning Bolt", overridden)
        with self.assertRaisesRegex(ValueError, "unknown card"):
            construction_pool(profiles, 60, overrides=[("Missing Card", 1)])
        with self.assertRaisesRegex(ValueError, "more than once"):
            construction_pool(profiles, 60, overrides=[("Mountain", 1), ("Mountain", 2)])

    def test_round_robin_exact_scores_and_bounds(self):
        decks = [(("A", 2),), (("A", 1), ("B", 1)), (("B", 2),)]
        ids = {deck: index for index, deck in enumerate(decks, 1)}
        pairs = round_pairs(decks, ids, [(("X", 2),), decks[0]])
        self.assertEqual(len(pairs), 6)
        self.assertEqual(len({pair_key(pair.a, pair.b) for pair in pairs}), 6)
        denominator = 10**40
        result = {
            "deals_per_seating": str(denominator),
            "a_on_play": {"a_wins": str(denominator // 2 + 1), "b_wins": str(denominator // 2 - 1)},
            "b_on_play": {"a_wins": str(denominator // 2), "b_wins": str(denominator // 2)},
        }
        record = {"status": "complete", "a_deck": [list(entry) for entry in decks[0]], "result": result}
        standings = {index: Standing(index, deck, 3) for deck, index in ids.items()}
        add_score(standings, Pair(1, 2, decks[0], decks[1]), record)
        self.assertGreater(standings[1].mean, standings[2].mean)
        self.assertEqual(percentage(standings[1].mean), percentage(standings[2].mean))
        self.assertEqual(standings[1].upper - standings[1].lower, Fraction(2, 3))
        self.assertEqual(oriented_counts(Pair(2, 1, decks[1], decks[0]), record),
                         (denominator, denominator // 2, denominator // 2 - 1))
        add_score(standings, Pair(1, 3, decks[0], decks[2]), {"status": "timeout"})
        self.assertEqual(standings[1].completed, 1)

    def test_partial_log_resume(self):
        metadata = {"version": 2}
        a, b = (("A", 2),), (("B", 2),)
        result = {
            "deals_per_seating": "2",
            "a_on_play": {"a_wins": "2", "b_wins": "0"},
            "b_on_play": {"a_wins": "0", "b_wins": "2"},
        }
        record = {"type": "matchup", "status": "complete", "a_deck": [list(entry) for entry in a],
                  "b_deck": [list(entry) for entry in b], "result": result}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "log.jsonl"
            with path.open("a+b") as log:
                self.assertEqual(existing_results(log, metadata), {})
                append_record(log, record)
                log.write(b'{"type":"matchup"')
            with path.open("a+b") as log:
                self.assertEqual(existing_results(log, metadata), {pair_key(a, b): record})
            self.assertTrue(path.read_bytes().endswith(b"\n"))

    def test_timeout_does_not_invent_a_result(self):
        with tempfile.TemporaryDirectory() as directory:
            result, _ = run_match([sys.executable, "-c", "import time; time.sleep(60)"],
                                  Pair(1, 2, (), ()), 0, Path(directory), {}, lambda: None, 0.05)
            self.assertIsNone(result)

    def test_real_search_and_resume(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            pool = root / "pool.tsv"
            catalog_lines = (ROOT / "cards.tsv").read_text().splitlines()
            names = {"Mountain", "Lightning Bolt", "Black Lotus", "Jackal Pup"}
            pool.write_text("\n".join([catalog_lines[0], *(line for line in catalog_lines[1:]
                                                            if line.split("\t")[0] in names)]) + "\n")
            previous_results = None
            for target in ("go", "rust"):
                output = root / target
                command = [sys.executable, str(ROOT / "deck_search.py"), str(pool),
                           "--deck-size", "10", "--lookahead", "0", "--target", target,
                           "--card-limit", "Black Lotus=3", "--card-limit", "Lightning Bolt=8",
                           "--card-limit", "Mountain=1", "--card-limit", "Jackal Pup=0",
                           "--population", "3", "--elite", "1", "--rounds", "3",
                           "--max-matchups", "30", "--time-budget", "60", "--match-timeout", "10",
                           "--opponent", str(ROOT.parent / "decks/lotus-3-pup-9.txt"),
                           "--output", str(output)]
                # Stop partway through the first round, then continue from the saved result.
                limited = command.copy()
                limited[limited.index("--max-matchups") + 1] = "1"
                first = subprocess.run(limited, capture_output=True, text=True, timeout=180)
                self.assertEqual(first.returncode, 0, first.stderr + first.stdout)
                partial = (output / "results.jsonl").read_bytes()
                self.assertEqual(len(partial.splitlines()), 2)
                self.assertIn("Matchup budget reached", (output / "report.md").read_text())

                first = subprocess.run(command, capture_output=True, text=True, timeout=180)
                self.assertEqual(first.returncode, 0, first.stderr + first.stdout)
                log = (output / "results.jsonl").read_bytes()
                self.assertTrue(log.startswith(partial))
                records = [json.loads(line) for line in log.splitlines()]
                self.assertGreater(len(records), 2)
                self.assertGreater(max(record["round"] for record in records[1:]), 1)
                self.assertLessEqual(len(records) - 1, 30)
                for record in records[1:]:
                    self.assertEqual(record["status"], "complete")
                    parse_counts(record["result"])
                results = [(record["a_deck"], record["b_deck"], record["result"]) for record in records[1:]]
                if previous_results is not None:
                    self.assertEqual(results, previous_results)
                previous_results = results
                report = (output / "report.md").read_text()
                self.assertIn("Best evaluated decks", report)
                self.assertIn("A win rate on draw", report)
                self.assertTrue(list((output / "best").glob("round-*/*.txt")))
                resumed = subprocess.run(command, capture_output=True, text=True, timeout=180)
                self.assertEqual(resumed.returncode, 0, resumed.stderr + resumed.stdout)
                self.assertEqual(log, (output / "results.jsonl").read_bytes())
                self.assertEqual(report, (output / "report.md").read_text())

                binary = ROOT / "build" / ("dafny-cli-go" if target == "go" else "cli-target/release/dafny-cli")
                normalized = subprocess.run(
                    [str(binary), "decklist", "--deck", str(ROOT.parent / "decks/lotus-bolt-10-sectioned-format.txt")],
                    capture_output=True, text=True, check=True,
                )
                self.assertEqual(normalized.stdout, "7 Lightning Bolt\n3 Black Lotus\n")
                large = ROOT.parent / "decks/mountain-30.txt"
                exact = subprocess.run(
                    [str(binary), "match", "--json", "--lookahead", "0", "--deck-a", str(large), "--deck-b", str(large)],
                    capture_output=True, text=True, check=True, timeout=30,
                )
                result = json.loads(exact.stdout)
                total = (math.comb(30, 7) * math.factorial(23)) ** 2
                self.assertEqual(result["deals_per_seating"], str(total))
                self.assertEqual(parse_counts(result), (total, total, 0))

                changed = command.copy()
                changed[changed.index("--lookahead") + 1] = "1"
                mismatch = subprocess.run(changed, capture_output=True, text=True, timeout=180)
                self.assertEqual(mismatch.returncode, 2)
                self.assertIn("different search", mismatch.stderr)
                self.assertEqual(log, (output / "results.jsonl").read_bytes())


if __name__ == "__main__":
    unittest.main()
