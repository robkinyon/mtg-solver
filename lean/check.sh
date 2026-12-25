#!/usr/bin/env bash
# Everything CI runs; stops at the first failure.
set -euo pipefail
cd "$(dirname "$0")"

# The latest finished milestone.
milestone=3

if grep -rnwE 'sorry|native_decide|unsafe|partial|extern' --include='*.lean' --exclude-dir=.lake .; then
  echo "forbidden word in a Lean source" >&2
  exit 1
fi

# The package also builds on its own, with the same compiler.
cmp lean-toolchain packages/seeded-shuffle/lean-toolchain

# SAFE-1: indexing carries a proof; the accessors that panic instead are not used.
if grep -rnE '\]!|(get|head|getLast|flag|as)!|panic' Main.lean Mtg.lean Mtg packages/seeded-shuffle/SeededShuffle; then
  echo "panicking accessor in the program" >&2
  exit 1
fi

# Every guarantee up to the milestone is named where the version demonstrates it.
guarantees=spec/guarantees.md
[[ -f $guarantees ]] || guarantees=../spec/guarantees.md
ids=$(awk -F'|' -v milestone="$milestone" \
  '$2 ~ /^ [A-Z]+-[0-9]+ $/ && $3 + 0 >= 1 && $3 + 0 <= milestone { print $2 }' "$guarantees")
[[ -n $ids ]] || { echo "no guarantees found in $guarantees" >&2; exit 1; }
for id in $ids; do
  grep -rqw --include='*.lean' --exclude-dir=.lake "$id" Mtg packages ||
    { echo "guarantee $id is not named in the program or its packages" >&2; exit 1; }
done

# Every theorem says which part of the specification it serves and why it is needed.
awk 'FNR == 1 { doc = "" }
  /^\/--/ { doc = ""; open = 1 }
  open { doc = doc " " $0; if (/-\/$/) open = 0; next }
  /^(private )?theorem / && !(doc ~ /Spec:/ && doc ~ /Why:/) { print FILENAME ": " $0; bad = 1 }
  { doc = "" }
  END { exit bad }' $(find Mtg packages -name '*.lean' -not -path '*/.lake/*') >&2 ||
  { echo "theorem without a Spec and a Why comment" >&2; exit 1; }

# Every clause of goals.md up to the milestone has its statement and a proof of exactly that.
goals=$(dirname "$guarantees")/goals.md
clauses=$(awk -F'|' -v milestone="$milestone" \
  '$2 ~ /^ [A-Z]+-[0-9]+\.[0-9]+ $/ && $3 + 0 >= 1 && $3 + 0 <= milestone { print $2 }' "$goals")
[[ -n $clauses ]] || { echo "no clauses found in $goals" >&2; exit 1; }
for clause in $clauses; do
  statement=${clause//[-.]/_}
  grep -qx "def $statement : Prop :=" Mtg/Spec.lean &&
    grep -qE "^theorem ${statement,,} : Spec\.$statement( :=|\$)" Mtg/Guarantees.lean ||
    { echo "clause $clause has no statement with its proof" >&2; exit 1; }
done

lake build --wfail mtg tests
lake test
(cd packages/seeded-shuffle && lake build --wfail SeededShuffle tests && lake test)

mapfile -t program < <(find Main.lean Mtg.lean Mtg -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | sort)
mapfile -t package < <(cd packages/seeded-shuffle &&
  find SeededShuffle.lean SeededShuffle -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | sort)
audit=(lean -DwarningAsError=true --run)
lake env "${audit[@]}" scripts/Audit.lean "${program[@]}" "${package[@]}" Tests
(cd packages/seeded-shuffle && lake env "${audit[@]}" ../../scripts/Audit.lean SeededShuffleTests)

sources=()
for module in "${program[@]}"; do sources+=(".lake/build/ir/${module//.//}.c"); done
for module in "${package[@]}"; do
  sources+=("packages/seeded-shuffle/.lake/build/ir/${module//.//}.c")
done
scripts/coverage.sh "${sources[@]}"
