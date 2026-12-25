#!/usr/bin/env bash
# Everything CI runs; stops at the first failure.
set -euo pipefail
cd "$(dirname "$0")"

if grep -rnwE 'sorry|native_decide|unsafe|partial|extern' --include='*.lean' --exclude-dir=.lake .; then
  echo "forbidden word in a Lean source" >&2
  exit 1
fi

lake build --wfail mtg tests
lake test

mapfile -t program < <(find Main.lean Mtg.lean Mtg -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | sort)
lake env lean -DwarningAsError=true --run scripts/Audit.lean "${program[@]}" Tests
scripts/coverage.sh "${program[@]}"
