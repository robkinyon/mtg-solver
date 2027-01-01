#!/usr/bin/env bash
# Everything CI runs. Fails on the first problem.
set -euo pipefail
cd "$(dirname "$0")"
source scripts/tools.sh

# The latest finished milestone.
MILESTONE=6

fail() {
    echo "check.sh: $*" >&2
    exit 1
}

echo "== Verus checks every package"
for package in mtg packages/*; do
    grep -qx 'verify = true' "$package/Cargo.toml" || fail "$package is not verified"
done

echo "== no unproved claims"
if grep -rnwE 'assume|admit|assume_specification|exec_allows_no_decreases_clause|axiom' \
    --include='*.rs' --exclude-dir=target --exclude-dir=tests .; then
    fail "assumptions and loops without a decreases are not allowed"
fi

echo "== the list of what Verus does not check"
list=$(scripts/unverified.sh)
diff unverified.txt - <<<"$list" || fail "unverified.txt is out of date"

echo "== every guarantee so far is named"
spec=spec
[ -d "$spec" ] || spec=../spec
ids=$(awk -F'|' -v last="$MILESTONE" '$2 ~ /^ [A-Z]+-[0-9]+ $/ && $3 + 0 >= 1 && ($3 + 0 <= last || $2 == " KEY-1 ") && $4 !~ /Withdrawn at milestone 7/ {
    gsub(/ /, "", $2); print $2 }' "$spec/guarantees.md")
[ -n "$ids" ] || fail "no guarantees found in $spec/guarantees.md"
for id in $ids; do
    grep -rqw --include='*.rs' "$id" mtg packages || fail "$id is not named"
done

echo "== every clause so far is stated and proved"
clauses=$(awk -F'|' -v last="$MILESTONE" '$2 ~ /^ [A-Z]+-[0-9]+\.[0-9]+ $/ && $3 + 0 >= 1 &&
    (($3 + 0 <= last && $5 ~ /proved/) || $2 ~ /^ KEY-1\./) && $4 !~ /Withdrawn at milestone 7/ { gsub(/ /, "", $2); gsub(/[-.]/, "_", $2); print $2 }' \
    "$spec/goals.md")
[ -n "$clauses" ] || fail "no clauses found in $spec/goals.md"
for clause in $clauses; do
    grep -qE "^pub open spec fn $clause(<.*>)?\(\) -> bool \{$" mtg/src/statements.rs ||
        fail "$clause is not stated"
    # The proof's signature: no `requires`, and only that statement ensured.
    awk -v name="${clause,,}" -v clause="$clause" '
        $0 ~ "^pub proof fn " name "(<.*>)?\\(\\)$" {
            getline ensures
            getline brace
            found = ensures ~ "^    ensures " clause "(::<.*>)?\\(\\),$" && brace == "{"
        }
        END { exit !found }' mtg/src/proofs.rs || fail "$clause is not proved as stated"
done

echo "== every proof says what it serves"
find mtg packages -path '*/src/*.rs' -exec awk '
    FNR == 1 { spec = why = 0 }
    /^[[:space:]]*\/\// { spec += /Spec:/; why += /Why:/; next }
    /^[[:space:]]*#\[/ { next }
    /(^| )proof fn / && !(spec && why) { print FILENAME ":" FNR ": no Spec: and Why:"; bad = 1 }
    { spec = why = 0 }
    END { exit bad }' {} + || fail "comment every proof"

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

# Check the built program against the shared command-line contract.
python3 "$spec"/vectors/check_cli.py target/debug/mtg
