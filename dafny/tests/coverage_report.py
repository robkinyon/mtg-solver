#!/usr/bin/env python3
"""Report line or statement coverage of the hand-written native files and fail below 100%.

Go input is one or more `go test`/`go tool covdata` text profiles; Rust input is
llvm-cov LCOV exports. The first input holds the unit tests alone, and the last
holds everything, so a file that only end-to-end runs complete is visible.
"""

from collections import defaultdict
from pathlib import Path
import os
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCES = {
    "go": ("src/go/*/*.go", "golang-cli/*.go"),
    "rust": ("src/*.rs", "rust-cli/src/*.rs"),
}


def hand_written(target):
    return sorted(path for pattern in SOURCES[target] for path in ROOT.glob(pattern)
                  if not path.name.endswith("_test.go"))


def source_name(reported, names):
    """Map a build copy or package path back to the hand-written file it came from."""
    # A test that includes a source file by path reports it as tests/../src/.
    parts = Path(os.path.normpath(reported)).parts
    # Native files are copied into the generated tree, keeping their last two Go
    # path elements or their Rust file name.
    for name in names:
        wanted = Path(name).parts
        if name.startswith("src/go/"):
            wanted = wanted[2:]
        elif name.startswith("src/"):
            wanted = ("DealAnalysis-rust",) + wanted
        if parts[-len(wanted):] == wanted:
            return name
    return None


def go_units(profile, names):
    """Return {file: {block: (statements, hit)}} from a Go text profile."""
    files = defaultdict(dict)
    for line in Path(profile).read_text().splitlines()[1:]:
        location, statements, count = line.rsplit(" ", 2)
        reported, block = location.rsplit(":", 1)
        name = source_name(reported, names)
        if name:
            hit = int(count) > 0 or files[name].get(block, (0, False))[1]
            files[name][block] = (int(statements), hit)
    return files


def rust_units(lcov, names):
    """Return {file: {line: (1, hit)}} from LCOV, leaving out trailing test modules."""
    files = defaultdict(dict)
    name, end = None, 0
    for line in Path(lcov).read_text().splitlines():
        if line.startswith("SF:"):
            name = source_name(line[3:], names)
            if name:
                source = (ROOT / name).read_text().splitlines()
                end = next((number for number, text in enumerate(source, 1)
                            if text.strip() == "#[cfg(test)]"), len(source) + 1)
        elif line.startswith("DA:") and name:
            number, count = (int(value) for value in line[3:].split(",")[:2])
            if number < end:
                hit = count > 0 or files[name].get(number, (0, False))[1]
                files[name][number] = (1, hit)
    return files


def totals(units):
    return (sum(size for size, hit in units.values() if hit),
            sum(size for size, _ in units.values()))


def show(covered, total):
    return f"{100 * covered / total:6.1f}% {covered:4}/{total:<4}" if total else f"{'missing':>17}"


def main():
    if len(sys.argv) < 3 or sys.argv[1] not in SOURCES:
        sys.exit("usage: coverage_report.py go|rust UNIT_PROFILE [... COMBINED_PROFILE]")
    target, profiles = sys.argv[1], sys.argv[2:]
    names = [str(path.relative_to(ROOT)) for path in hand_written(target)]
    parse = go_units if target == "go" else rust_units
    unit, combined = parse(profiles[0], names), parse(profiles[-1], names)

    measure = "statements" if target == "go" else "lines"
    print(f"\n{target} coverage ({measure})\n{'file':45} {'unit tests':17} with end-to-end")
    short, sums = [], [[0, 0], [0, 0]]
    for name in names:
        results = [totals(report.get(name, {})) for report in (unit, combined)]
        for total, result in zip(sums, results):
            total[0] += result[0]
            total[1] += result[1]
        print(f"{name:45} {show(*results[0])} {show(*results[1])}")
        covered, total = results[1]
        # A file that no profile mentions was never compiled into a measured binary.
        if covered != total or not total:
            missed = sorted((block for block, (_, hit) in combined.get(name, {}).items() if not hit),
                            key=lambda block: int(str(block).split(".")[0]))
            short.append(f"  {name}: {', '.join(map(str, missed)) or 'not measured'}")
    print(f"{'total':45} {show(*sums[0])} {show(*sums[1])}")
    if short:
        sys.exit("Coverage is below 100%. Uncovered:\n" + "\n".join(short))


if __name__ == "__main__":
    main()
