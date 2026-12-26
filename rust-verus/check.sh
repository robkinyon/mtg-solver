#!/usr/bin/env bash
# Everything CI runs. Fails on the first problem.
set -euo pipefail
cd "$(dirname "$0")"
source scripts/tools.sh

fail() {
    echo "check.sh: $*" >&2
    exit 1
}

echo "== no unproved claims"
if grep -rnwE 'assume|admit|assume_specification|exec_allows_no_decreases_clause|axiom' \
    --include='*.rs' --exclude-dir=target --exclude-dir=tests .; then
    fail "assumptions and loops without a decreases are not allowed"
fi

echo "== the list of what Verus does not check"
list=$(scripts/unverified.sh)
diff unverified.txt - <<<"$list" || fail "unverified.txt is out of date"

echo "== build and lint"
RUSTFLAGS=-Dwarnings cargo build --locked --workspace --all-targets
cargo clippy --locked --workspace --all-targets -- -D warnings

echo "== verify"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
cargo verus verify --locked --workspace 2>&1 | tee "$log"
if grep -qE '^(warning|note: automatically chose)' "$log"; then
    fail "Verus reported warnings"
fi

echo "== tests and line coverage"
cargo llvm-cov --locked --workspace --fail-under-lines 100 --show-missing-lines
