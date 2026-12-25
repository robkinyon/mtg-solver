#!/usr/bin/env python3
"""Compare the Lean sampler with the Rust and Go builds: identical wins, then
wall time, peak memory and thread scaling. Run from the repository root."""
import argparse
import json
import os
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

BINARIES = {
    "rust": "dafny/build/cli-target/release/dafny-cli",
    "go": "dafny/build/dafny-cli-go",
    "lean": "lean/.lake/build/bin/mtg",
}


def environment(extra=None):
    return dict(os.environ, MTG_CARD_CATALOG="dafny/cards.tsv",
                MTG_STRATEGY="dafny/strategies/aggro.toml", **(extra or {}))


def run(name, args, cpus=None, extra=None):
    """Return the report, wall seconds and peak resident megabytes."""
    with tempfile.NamedTemporaryFile() as usage:
        command = ["/usr/bin/time", "-f", "%e %M", "-o", usage.name]
        env = environment(extra)
        if cpus:
            command += ["taskset", "-c", ",".join(map(str, cpus))]
            env["LEAN_NUM_THREADS"] = str(len(cpus))
        done = subprocess.run([*command, BINARIES[name], *args], env=env, capture_output=True, text=True)
        if done.returncode:
            sys.exit(f"{name} {' '.join(args)} failed: {done.stderr}")
        wall, peak = Path(usage.name).read_text().split()
    return json.loads(done.stdout), float(wall), int(peak) / 1024


def wins(report):
    return [report[seat]["a_wins"] for seat in ("a_on_play", "b_on_play")]


def sampled(case, errorbar, seed, cpus=None, extra=None):
    """Run the three builds on one match. Lean is told the game count Rust chose."""
    base = ["montecarlo", "--seed", str(seed), "--json", *case]
    main_args = [*base, "--errorbar", str(errorbar), "--confidence", "95"]
    results = {}
    games = None
    for name in ("rust", "go", "lean"):
        args = main_args if name != "lean" else [*base, "--games", games]
        results[name] = run(name, args, cpus, extra)
        games = results["rust"][0]["games_per_seating"]
    return int(games), results


def match(a, b, *extra):
    return ["--deck-a", f"decks/{a}.txt", "--deck-b", f"decks/{b}.txt", *extra]


def check():
    """Every non-budgeted match fixture, under two seeds."""
    cases = []
    for case in json.loads(Path("dafny/tests/fixtures/match.json").read_text()):
        args = case["args"]
        if args[0] == "match" and "--max-states" not in args:
            cases.append((case["name"], args[1:]))
    cases.append(("red_aggro_40", match("red-aggro-40", "red-aggro-40")))
    cases.append(("red_vs_green_black_20", match("red-aggro-20", "green-black-aggro-20")))
    cases.append(("lotus_60", match("lotus-18-pup-42", "lotus-18-bolt-42")))
    games = bad = 0
    for name, case in cases:
        for seed in (1, 18446744073709551557):
            count, results = sampled(case, 3, seed)
            found = {build: wins(result[0]) for build, result in results.items()}
            games += 2 * count
            if len({tuple(value) for value in found.values()}) != 1:
                bad += 1
                print(f"MISMATCH {name} seed {seed}: {found}")
        print(f"checked {name}", flush=True)
    print(f"{len(cases)} matches, 2 seeds, {games} games per build, {bad} mismatches")
    sys.exit(bad != 0)


def cpu_order():
    """One hardware thread of every core before any second thread."""
    seen, first, rest = set(), [], []
    for cpu in sorted(os.sched_getaffinity(0)):
        siblings = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text()
        (rest if siblings in seen else first).append(cpu)
        seen.add(siblings)
    return first + rest


PERF = [
    ("15-card bolt vs pup, lookahead 2", match("mountain-8-bolt-7", "mox-5-pup-9"), 1),
    ("20-card red vs green-black, lookahead 2", match("red-aggro-20", "green-black-aggro-20"), 1.5),
    ("40-card red mirror, lookahead 0", match("red-aggro-40", "red-aggro-40", "--lookahead", "0"), 1),
    ("40-card red mirror, lookahead 2", match("red-aggro-40", "red-aggro-40"), 2),
    ("60-card lotus pup vs bolt, lookahead 0", match("lotus-18-pup-42", "lotus-18-bolt-42", "--lookahead", "0"), 1),
]


def perf(repeats, extra, label):
    order = cpu_order()
    print(f"\nCPU order {order}; {label}")
    print("| match | games | CPUs | build | median s | games/s | games/s/CPU | peak MiB |")
    print("|---|---|---|---|---|---|---|---|")
    for name, case, errorbar in PERF:
        for count in (1, 2, 4):
            if count > len(order):
                continue
            samples = {build: [] for build in BINARIES}
            for _ in range(repeats):
                games, results = sampled(case, errorbar, 3, order[:count], extra)
                assert len({tuple(wins(r[0])) for r in results.values()}) == 1
                for build, result in results.items():
                    samples[build].append(result[1:])
            for build, runs in samples.items():
                wall = statistics.median(r[0] for r in runs)
                peak = max(r[1] for r in runs)
                print(f"| {name} | {2 * games} | {count} | {build} | {wall:.2f} | {2 * games / wall:.0f} "
                      f"| {2 * games / wall / count:.0f} | {peak:.0f} |", flush=True)


def goldfish():
    """The exact solver, as a correctness check with one timing each."""
    for case in json.loads(Path("dafny/tests/goldfish-performance.json").read_text()):
        for name in BINARIES:
            report, wall, peak = run(name, [*case["args"], "--json"])
            assert report == case["exact_counts"], (case["name"], name)
            print(f"goldfish {case['name']} {name}: {wall:.1f}s {peak:.0f} MiB, exact counts match", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["check", "perf", "goldfish"])
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--preload", help="shared library to preload, as an allocator diagnostic")
    options = parser.parse_args()
    if options.command == "check":
        check()
    elif options.command == "goldfish":
        goldfish()
    else:
        perf(options.repeats, {"LD_PRELOAD": options.preload} if options.preload else None,
             f"LD_PRELOAD={options.preload} (diagnostic)" if options.preload else "builds as shipped")
