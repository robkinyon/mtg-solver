#!/usr/bin/env python3
"""Search for promising fixed-size decks using the compiled Dafny matchup solver."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import fcntl
from fractions import Fraction
import hashlib
import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from deck_heuristics import Deck, DeckHeuristic, read_profiles, construction_pool

from resource_limits import memory_bytes, memory_capacity, positive_count

ROOT = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Pair:
    a_id: int
    b_id: int
    a: Deck
    b: Deck


@dataclass
class Standing:
    deck_id: int
    deck: Deck
    expected: int
    total: Fraction = Fraction(0)
    completed: int = 0

    @property
    def mean(self) -> Fraction | None:
        return self.total / self.completed if self.completed else None

    @property
    def lower(self) -> Fraction:
        return self.total / self.expected if self.expected else Fraction(1, 2)

    @property
    def upper(self) -> Fraction:
        return (self.total + self.expected - self.completed) / self.expected if self.expected else Fraction(1, 2)


@dataclass
class Round:
    number: int
    standings: list[Standing]
    pairs: list[Pair]
    attempted: int = 0

    @property
    def ranked(self) -> bool:
        return all(row.completed == row.expected for row in self.standings)


def round_pairs(population: list[Deck], ids: dict[Deck, int], opponents: list[Deck]) -> list[Pair]:
    """Compare every candidate in the current population, plus distinct benchmarks."""
    # Evaluate supplied benchmarks first, so an expensive candidate matchup
    # cannot consume the whole budget before any benchmark comparison.
    pairs = [
        Pair(ids[a], -index, a, b)
        for a in population for index, b in enumerate(opponents, 1) if b not in population
    ]
    pairs.extend(
        Pair(ids[a], ids[b], a, b)
        for i, a in enumerate(population) for b in population[i + 1:]
    )
    return pairs


def pair_key(a: Deck, b: Deck) -> tuple[Deck, Deck]:
    return (a, b) if a <= b else (b, a)


def deck_from_json(entries: list) -> Deck:
    return tuple((name, count) for name, count in entries)


def read_deck(binary: Path, path: Path, environment: dict[str, str]) -> Deck:
    """Use the solver's decklist reader rather than implementing a second parser."""
    process = subprocess.run([str(binary), "decklist", str(path)], capture_output=True, text=True, env=environment)
    if process.returncode != 0:
        raise ValueError(process.stderr.strip() or f"could not read {path}")
    return tuple((name, int(count)) for count, name in
                 (line.split(" ", 1) for line in process.stdout.splitlines()))


def deck_text(deck: Deck) -> str:
    return "".join(f"{count} {name}\n" for name, count in deck)


def external_opponents(binary: Path, paths: list[Path], environment: dict[str, str]) -> list[dict]:
    seen: set[Deck] = set()
    result = []
    for path in paths:
        deck = read_deck(binary, path, environment)
        if deck in seen:
            print(f"Skipping {path}: already included in the matchup set.", file=sys.stderr)
            continue
        seen.add(deck)
        result.append({"name": path.name, "deck": [list(entry) for entry in deck]})
    return result


def file_digest(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def parse_counts(result: dict) -> tuple[int, int, int]:
    """Validate the solver's exact counts before accepting them into the log."""
    total = int(result["deals_per_seating"])
    if total <= 0:
        raise ValueError("the solver returned a nonpositive deal total")
    a_wins = []
    for seating in ("a_on_play", "b_on_play"):
        a = int(result[seating]["a_wins"])
        b = int(result[seating]["b_wins"])
        if min(a, b) < 0 or a + b != total:
            raise ValueError("the solver returned inconsistent matchup counts")
        a_wins.append(a)
    return total, a_wins[0], a_wins[1]


def oriented_counts(pair: Pair, record: dict) -> tuple[int, int, int]:
    total, play, draw = parse_counts(record["result"])
    if deck_from_json(record["a_deck"]) != pair.a:
        return total, total - draw, total - play
    return total, play, draw


def add_score(standings: dict[int, Standing], pair: Pair, record: dict) -> None:
    if record["status"] != "complete":
        return
    total, play, draw = oriented_counts(pair, record)
    win_rate = Fraction(play + draw, 2 * total)
    for index, value in ((pair.a_id, win_rate), (pair.b_id, 1 - win_rate)):
        if index in standings:
            standings[index].total += value
            standings[index].completed += 1


def rank_round(round_: Round, heuristic: DeckHeuristic) -> list[Standing]:
    # Unresolved matchups have an unknown win rate in [0, 1]. Rank by the
    # conservative lower bound rather than pretending missing results are wins.
    return sorted(round_.standings, key=lambda row: (
        -row.lower, -row.completed, -heuristic.score(row.deck), row.deck_id,
    ))


def percentage(value: Fraction | None) -> str:
    if value is None:
        return "N/A"
    # Round exact rational percentages to four decimal places.
    units = (value.numerator * 1_000_000 * 2 + value.denominator) // (2 * value.denominator)
    return f"{units // 10_000}.{units % 10_000:04d}%"


def duration(seconds: int) -> str:
    days, seconds = divmod(seconds, 86_400)
    hours, seconds = divmod(seconds, 3_600)
    minutes, seconds = divmod(seconds, 60)
    if days:
        return f"{days}d {hours}h"
    if hours:
        return f"{hours}h {minutes}m"
    if minutes:
        return f"{minutes}m {seconds}s"
    return f"{seconds}s"


def json_line(record: dict) -> bytes:
    return (json.dumps(record, ensure_ascii=False, separators=(",", ":")) + "\n").encode()


def append_record(stream, record: dict) -> None:
    stream.write(json_line(record))
    stream.flush()
    os.fsync(stream.fileno())


def existing_results(stream, metadata: dict) -> dict:
    """Replay completed log records, preserving exact results across search rounds."""
    stream.seek(0)
    header = stream.readline()
    if not header:
        append_record(stream, {"type": "search", "metadata": metadata})
        return {}
    if json.loads(header) != {"type": "search", "metadata": metadata}:
        raise ValueError("the output directory belongs to a different search; choose a new --output")
    if not header.endswith(b"\n"):
        stream.write(b"\n")
        stream.flush()
        os.fsync(stream.fileno())
        return {}
    cache = {}
    while True:
        offset = stream.tell()
        line = stream.readline()
        if not line:
            return cache
        if not line.endswith(b"\n"):
            stream.truncate(offset)
            stream.flush()
            os.fsync(stream.fileno())
            return cache
        record = json.loads(line)
        if record["type"] != "matchup" or record["status"] not in {"complete", "timeout"}:
            raise ValueError("invalid matchup log record")
        key = pair_key(deck_from_json(record["a_deck"]), deck_from_json(record["b_deck"]))
        if key in cache:
            raise ValueError("duplicate matchup in the saved log")
        if record["status"] == "complete":
            parse_counts(record["result"])
        cache[key] = record


def run_match(prefix: list[str], pair: Pair, lookahead: int | None, temporary: Path,
              environment: dict[str, str], heartbeat, timeout: float) -> tuple[dict | None, float]:
    a_path, b_path = temporary / "a.txt", temporary / "b.txt"
    a_path.write_text(deck_text(pair.a), encoding="utf-8")
    b_path.write_text(deck_text(pair.b), encoding="utf-8")
    command = [*prefix, "match", "--json"]
    if lookahead is not None:
        command.extend(["--lookahead", str(lookahead)])
    command.extend([str(a_path), str(b_path)])
    start = time.monotonic()
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=environment) as process:
        try:
            while True:
                remaining = timeout - (time.monotonic() - start)
                if remaining <= 0:
                    process.terminate()
                    try:
                        process.communicate(timeout=5)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.communicate()
                    return None, time.monotonic() - start
                try:
                    stdout, stderr = process.communicate(timeout=min(5, remaining))
                    break
                except subprocess.TimeoutExpired:
                    heartbeat()
        except BaseException:
            process.terminate()
            try:
                process.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()
                process.communicate()
            raise
        if process.returncode != 0:
            raise RuntimeError(stderr.strip() or f"solver exited with status {process.returncode}")
    result = json.loads(stdout)
    parse_counts(result)
    return result, time.monotonic() - start


def write_report(output: Path, metadata: dict, heuristic: DeckHeuristic, rounds: list[Round],
                 cache: dict, top: int, stop_reason: str) -> None:
    """Report the most recent fully evaluated population and unresolved results."""
    fully_ranked = [round_ for round_ in rounds if round_.ranked]
    chosen = fully_ranked[-1] if fully_ranked else (rounds[-1] if rounds else None)
    temporary = output / "report.md.tmp"

    def label(index: int) -> str:
        if index > 0:
            return f"Candidate {index}"
        return f"Opponent {-index} ({metadata['opponents'][-index-1]['name']})".replace("|", r"\|")

    def summary(deck: Deck) -> str:
        return ", ".join(f"{number} {name}" for name, number in deck).replace("|", r"\|") or "(empty)"

    with temporary.open("w", encoding="utf-8") as report:
        def line(text: str = "") -> None:
            print(text, file=report)

        line("# Heuristic deck search report")
        line()
        line(f"Status: **{stop_reason}**")
        line(f"- Deck size: {metadata['deck_size']}")
        line(f"- Normal copy limit: {metadata['max_copies'] if metadata['max_copies'] is not None else 'unlimited'}")
        line(f"- Basic land copy limit: {metadata['basic_land_max_copies'] if metadata['basic_land_max_copies'] is not None else 'unlimited'}")
        for name, limit in metadata['card_limits'].items():
            line(f"- {name}: {limit if limit is not None else 'unlimited'} copies")
        line(f"- Distinct matchups attempted: {len(cache):,}")
        line(f"- Completed exact matchups: {sum(record['status'] == 'complete' for record in cache.values()):,}")
        line(f"- Lookahead: {metadata['lookahead'] if metadata['lookahead'] is not None else 'strategy file'}")
        line(f"- Solver target: {metadata['target']}")
        line("- Ranking uses equally weighted exact win rates within each tested population.")
        line("- Each generation retains its leading candidates and examines promising one-card substitutions.")
        line()
        line("## Search rounds")
        line()
        line("| Round | Candidates | Attempted pairings | Exact pairings | Leading candidate | Score interval |")
        line("| ---: | ---: | ---: | ---: | --- | --- |")
        for round_ in rounds:
            leader = rank_round(round_, heuristic)[0]
            exact = sum(cache.get(pair_key(pair.a, pair.b), {}).get("status") == "complete" for pair in round_.pairs)
            line(f"| {round_.number} | {len(round_.standings)} | {round_.attempted}/{len(round_.pairs)} | {exact} | {label(leader.deck_id)} | {percentage(leader.lower)}–{percentage(leader.upper)} |")

        if chosen is not None:
            ranked = rank_round(chosen, heuristic)
            best = {row.deck_id for row in ranked if row.lower == ranked[0].lower}
            # A complete exact population establishes winners within that population.
            # A partial population only establishes provisional rankings and bounds.
            line()
            line(f"## {'Best evaluated decks' if chosen.ranked else 'Provisional candidates'} (round {chosen.number})")
            if not chosen.ranked:
                line()
                line("Some matchups remain unresolved. Their possible outcomes are included in the score interval.")
            if chosen != rounds[-1]:
                line()
                line(f"Round {rounds[-1].number} is incomplete; the table uses the most recent fully evaluated population.")
            line()
            line("| Rank | Candidate | Win rate on completed matches | Score interval | Exact matchups | Deck |")
            line("| ---: | --- | ---: | --- | ---: | --- |")
            position = 0
            previous = None
            for index, row in enumerate(ranked[:max(top, len(best))], 1):
                if previous != row.lower:
                    position, previous = index, row.lower
                line(f"| {position} | {label(row.deck_id)} | {percentage(row.mean)} | {percentage(row.lower)}–{percentage(row.upper)} | {row.completed}/{row.expected} | {summary(row.deck)} |")
            line()
            if chosen.ranked or any(row.completed for row in ranked):
                directory = output / ("best" if chosen.ranked else "provisional") / f"round-{chosen.number}"
                directory.mkdir(parents=True, exist_ok=True)
                line("## Leading decklists")
                for row in ranked:
                    if row.deck_id in best:
                        path = directory / f"candidate-{row.deck_id}.txt"
                        path.write_text(deck_text(row.deck), encoding="utf-8")
                        line()
                        line(f"- [{label(row.deck_id)}]({path.relative_to(output)})")

            line()
            line("## Matchups involving leading decks")
            line()
            line("| Deck A | Deck B | A win rate on play | A win rate on draw | A average |")
            line("| --- | --- | ---: | ---: | ---: |")
            for pair in chosen.pairs:
                if pair.a_id not in best and pair.b_id not in best:
                    continue
                record = cache.get(pair_key(pair.a, pair.b))
                prefix = f"| {label(pair.a_id)} ({summary(pair.a)}) | {label(pair.b_id)} ({summary(pair.b)}) | "
                if record is None or record["status"] != "complete":
                    line(prefix + "Unresolved | Unresolved | Unresolved |")
                else:
                    total, play, draw = oriented_counts(pair, record)
                    line(prefix + f"{percentage(Fraction(play, total))} | {percentage(Fraction(draw, total))} | {percentage(Fraction(play + draw, 2 * total))} |")
        else:
            line("No candidate population has been constructed.")
    os.replace(temporary, output / "report.md")


def nonnegative(value: str) -> int:
    count = int(value)
    if count < 0:
        raise argparse.ArgumentTypeError("expected a nonnegative integer")
    return count


def copy_limit(value: str) -> int | None:
    if value == "unlimited":
        return None
    return nonnegative(value)


def card_limit(value: str) -> tuple[str, int | None]:
    name, separator, limit = value.rpartition("=")
    if not separator or not name:
        raise argparse.ArgumentTypeError("expected CARD=COUNT or CARD=unlimited")
    return name, copy_limit(limit)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", type=Path, help="card pool in the same TSV format as dafny/cards.tsv")
    parser.add_argument("--deck-size", type=positive_count, default=60, help="candidate deck size (default constructed minimum: 60)")
    parser.add_argument("--max-copies", type=copy_limit, default=4, help="per-card maximum, or unlimited (default: 4)")
    parser.add_argument("--basic-land-max-copies", type=copy_limit, default=None, help="basic-land maximum, or unlimited (default: unlimited)")
    parser.add_argument("--card-limit", type=card_limit, action="append", default=[], help="override a printed card's maximum: CARD=COUNT or CARD=unlimited (repeatable; 0 excludes)")
    parser.add_argument("--opponent", type=Path, action="append", default=[], help="additional benchmark decklist (repeatable)")
    parser.add_argument("--output", type=Path, default=Path("deck-search-results"))
    parser.add_argument("--target", choices=["go", "rust"], default="go")
    parser.add_argument("--lookahead", type=nonnegative, help="override the strategy horizon (0 with the default search strategy)")
    parser.add_argument("--strategy", type=Path, help="TOML strategy file")
    parser.add_argument("--population", type=positive_count, default=6, help="maximum candidates per round")
    parser.add_argument("--elite", type=positive_count, default=2, help="leading candidates retained per round")
    parser.add_argument("--rounds", type=positive_count, default=4)
    parser.add_argument("--max-matchups", type=positive_count, default=60, help="total distinct matchup attempts in the saved search")
    parser.add_argument("--time-budget", type=positive_count, default=600, help="evaluation time per invocation, in seconds")
    parser.add_argument("--match-timeout", type=positive_count, default=120, help="maximum seconds for an individual exact matchup")
    parser.add_argument("--top", type=positive_count, default=20)
    parser.add_argument("--num-cpus", type=positive_count)
    parser.add_argument("--max-ram", type=memory_bytes)
    args = parser.parse_args()
    if args.strategy is None:
        args.strategy = ROOT / "strategies/aggro.toml"
        if args.lookahead is None:
            args.lookahead = 0
    if args.elite >= args.population:
        parser.error("--elite must be smaller than --population")
    if args.num_cpus is not None and args.num_cpus > len(os.sched_getaffinity(0)):
        parser.error("--num-cpus exceeds the CPUs available to this process")
    if args.max_ram is not None and args.max_ram > memory_capacity():
        parser.error("--max-ram exceeds the memory available to this process")
    try:
        subprocess.run([str(ROOT / "run.sh"), "--target", args.target, "build"], check=True)
        binary = (ROOT / "build" / ("dafny-cli-go" if args.target == "go" else "cli-target/release/dafny-cli")).resolve()
        # Hold the same solver and card definitions fixed throughout the search.
        with tempfile.TemporaryDirectory() as temporary:
            workspace = Path(temporary)
            binary = Path(shutil.copy2(binary, workspace / "dafny-cli"))
            catalog = args.catalog.resolve()
            snapshot = Path(shutil.copy2(catalog, workspace / "cards.tsv"))
            environment = os.environ.copy()
            environment["MTG_CARD_CATALOG"] = str(snapshot)
            strategy_snapshot = Path(shutil.copy2(args.strategy, workspace / "strategy.toml"))
            environment["MTG_STRATEGY"] = str(strategy_snapshot)
            prefix = [str(binary)]
            if args.num_cpus is not None or args.max_ram is not None:
                prefix = [sys.executable, str(ROOT / "resource_limits.py"), str(binary)]
                if args.num_cpus is not None:
                    prefix.extend(["--num-cpus", str(args.num_cpus)])
                if args.max_ram is not None:
                    prefix.extend(["--max-ram", f"{args.max_ram}B"])
            # The same Dafny catalog loader validates the complete pool, even
            # when the search has no supplied opponent decklists.
            empty_deck = workspace / "empty.txt"
            empty_deck.touch()
            read_deck(binary, empty_deck, environment)
            profiles = read_profiles(snapshot)
            pool = construction_pool(profiles, args.deck_size, args.max_copies,
                                     args.basic_land_max_copies, args.card_limit)
            heuristic = DeckHeuristic(pool, args.deck_size, profiles)
            opponents = external_opponents(binary, args.opponent, environment)
            opponent_decks = [deck_from_json(opponent["deck"]) for opponent in opponents]
            metadata = {
                "version": 4, "pool": [list(entry) for entry in pool], "deck_size": args.deck_size,
                "max_copies": args.max_copies, "basic_land_max_copies": args.basic_land_max_copies,
                "card_limits": dict(args.card_limit),
                "opponents": opponents, "target": args.target, "lookahead": args.lookahead,
                "population": args.population, "elite": args.elite,
                "solver_sha256": file_digest(binary), "catalog_sha256": file_digest(snapshot),
                "heuristic_sha256": file_digest(ROOT / "deck_heuristics.py"),
                "strategy_sha256": file_digest(strategy_snapshot),
            }
            output = args.output.resolve()
            output.mkdir(parents=True, exist_ok=True)
            if not (output / "results.jsonl").exists() and (output / "report.md").exists():
                raise ValueError("the output directory already contains a report; choose a new --output")
            with (output / "results.jsonl").open("a+b") as log:
                try:
                    fcntl.flock(log.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError as error:
                    raise ValueError("another deck search is already using this output directory") from error
                cache = existing_results(log, metadata)
                start = time.monotonic()
                initial_attempts = len(cache)
                population = heuristic.initial(args.population)
                ids: dict[Deck, int] = {}
                rounds: list[Round] = []
                stop_reason = "Round limit reached"
                last_update = 0.0

                def progress(round_: Round, force: bool = False) -> None:
                    nonlocal last_update
                    now = time.monotonic()
                    if not force and now - last_update < 5:
                        return
                    last_update = now
                    elapsed = now - start
                    evaluated = len(cache) - initial_attempts
                    remaining = max(0, args.time_budget - int(elapsed))
                    pending = len(round_.pairs) - round_.attempted
                    eta = "0s" if pending == 0 else (duration(int(elapsed * 1000) * pending // evaluated // 1000) if evaluated else "unknown")
                    print(f"Round {round_.number}: {round_.attempted}/{len(round_.pairs)} pairings, "
                          f"{len(cache)}/{args.max_matchups} distinct attempts, elapsed {duration(int(elapsed))}, "
                          f"round ETA {eta}, time budget left {duration(remaining)}", file=sys.stderr, flush=True)

                print(f"Searching populations of up to {args.population} decks from {len(pool)} card types.",
                      file=sys.stderr, flush=True)
                try:
                    for number in range(1, args.rounds + 1):
                        for deck in population:
                            if deck not in ids:
                                ids[deck] = len(ids) + 1
                        pairs = round_pairs(population, ids, opponent_decks)
                        standings = {ids[deck]: Standing(ids[deck], deck, 0) for deck in population}
                        for pair in pairs:
                            standings[pair.a_id].expected += 1
                            if pair.b_id in standings:
                                standings[pair.b_id].expected += 1
                        current = Round(number, list(standings.values()), pairs)
                        rounds.append(current)
                        progress(current, True)
                        for pair in pairs:
                            key = pair_key(pair.a, pair.b)
                            record = cache.get(key)
                            if record is None:
                                if len(cache) >= args.max_matchups:
                                    stop_reason = "Matchup budget reached"
                                    break
                                remaining = args.time_budget - (time.monotonic() - start)
                                if remaining <= 0:
                                    stop_reason = "Time budget reached"
                                    break
                                timeout = min(args.match_timeout, remaining)
                                result, elapsed = run_match(prefix, pair, args.lookahead, workspace, environment,
                                                            lambda: progress(current), timeout)
                                if result is None and timeout < args.match_timeout:
                                    stop_reason = "Time budget reached"
                                    break
                                record = {"type": "matchup", "round": number, "a_id": pair.a_id, "b_id": pair.b_id,
                                          "a_deck": [list(entry) for entry in pair.a], "b_deck": [list(entry) for entry in pair.b],
                                          "status": "complete" if result is not None else "timeout",
                                          "result": result, "elapsed_seconds": round(elapsed, 3)}
                                append_record(log, record)
                                cache[key] = record
                            add_score(standings, pair, record)
                            current.attempted += 1
                            progress(current)
                        progress(current, True)
                        if current.attempted < len(pairs):
                            break
                        if number == args.rounds:
                            break
                        elites = [standing.deck for standing in rank_round(current, heuristic)[:args.elite]]
                        population = heuristic.improve(elites, set(ids), args.population)
                        if len(population) == len(elites):
                            stop_reason = "No new local candidates"
                            break
                except BaseException:
                    stop_reason = "Interrupted or failed; rankings are provisional"
                    raise
                finally:
                    write_report(output, metadata, heuristic, rounds, cache, args.top, stop_reason)
            print(f"Report: {output / 'report.md'}")
            print(f"Log: {output / 'results.jsonl'}")
            return 0
    except KeyboardInterrupt:
        print("Interrupted; rerun the same command to resume from the log.", file=sys.stderr)
        return 130
    except (OSError, subprocess.CalledProcessError, ValueError, RuntimeError, KeyError) as error:
        print(f"Deck search: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
