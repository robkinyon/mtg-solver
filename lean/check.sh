#!/usr/bin/env bash
# Everything CI runs; stops at the first failure.
set -euo pipefail
cd "$(dirname "$0")"

# The latest finished milestone.
milestone=6

if grep -rnwE 'sorry|native_decide|unsafe|partial|extern' --include='*.lean' --exclude-dir=.lake .; then
  echo "forbidden word in a Lean source" >&2
  exit 1
fi

# Each package also builds on its own, with the same compiler. Its library is named here.
declare -A packages=([seeded-shuffle]=SeededShuffle [turn-game]=TurnGame)
for package in "${!packages[@]}"; do
  cmp lean-toolchain "packages/$package/lean-toolchain"
done

# SAFE-1: indexing carries a proof; the accessors that panic instead are not used.
if grep -rnE '\]!|(get|head|getLast|flag|as)!|panic' --include='*.lean' --exclude-dir=.lake \
  Main.lean Mtg.lean Mtg packages; then
  echo "panicking accessor in the program" >&2
  exit 1
fi

# Every guarantee up to the milestone is named where the version demonstrates it.
guarantees=spec/guarantees.md
[[ -f $guarantees ]] || guarantees=../spec/guarantees.md
ids=$(awk -F'|' -v milestone="$milestone" \
  '$2 ~ /^ [A-Z]+-[0-9]+ $/ && $3 + 0 >= 1 && ($3 + 0 <= milestone || $2 == " KEY-1 ") && $4 !~ /Withdrawn at milestone 7/ { print $2 }' "$guarantees")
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
  '$2 ~ /^ [A-Z]+-[0-9]+\.[0-9]+ $/ && $3 + 0 >= 1 && ($3 + 0 <= milestone || $2 ~ /^ KEY-1\./) && $4 !~ /Withdrawn at milestone 7/ { print $2 }' "$goals")
[[ -n $clauses ]] || { echo "no clauses found in $goals" >&2; exit 1; }
for clause in $clauses; do
  statement=${clause//[-.]/_}
  grep -qx "def $statement : Prop :=" Mtg/Spec.lean &&
    grep -qE "^theorem ${statement,,} : Spec\.$statement( :=|\$)" Mtg/Guarantees.lean ||
    { echo "clause $clause has no statement with its proof" >&2; exit 1; }
done

lake build --wfail mtg tests
lake test
for package in "${!packages[@]}"; do
  (cd "packages/$package" && lake build --wfail "${packages[$package]}" tests && lake test)
done

# The modules of a library in the current directory.
modules() {
  find "$1.lean" $([[ -d $1 ]] && echo "$1") -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | sort
}
mapfile -t program < <(echo Main; modules Mtg)
audit=(lean -DwarningAsError=true --run)
sources=()
package_modules=()
for package in "${!packages[@]}"; do
  library=${packages[$package]}
  mapfile -t found < <(cd "packages/$package" && modules "$library")
  package_modules+=("${found[@]}")
  for module in "${found[@]}"; do
    sources+=("packages/$package/.lake/build/ir/${module//.//}.c")
  done
  (cd "packages/$package" && lake env "${audit[@]}" ../../scripts/Audit.lean "${library}Tests")
done
lake env "${audit[@]}" scripts/Audit.lean "${program[@]}" "${package_modules[@]}" Tests

for module in "${program[@]}"; do sources+=(".lake/build/ir/${module//.//}.c"); done
scripts/coverage.sh "${sources[@]}"

# Check the built program against the shared command-line contract.
python3 "${guarantees%/*}"/vectors/check_cli.py .lake/build/bin/mtg
