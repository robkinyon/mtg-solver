#!/usr/bin/env bash
# Runs the tests against a gcov build of the program and fails unless every function
# compiled from its Lean sources is executed. Arguments: the C files Lean generated for
# the program and its packages.
set -euo pipefail

build=.lake/build/coverage
rm -rf "$build"
mkdir -p "$build"
prefix=$(lean --print-prefix)

objects=()
for source in "$@"; do
  object="$build/$(basename "$source" .c)_${#objects[@]}.o"
  gcc --coverage -O0 -I "$prefix/include" -c "$source" -o "$object"
  objects+=("$object")
done
mapfile -t dependencies < <(find .lake/packages/Cli/.lake/build/ir -name '*.c.o.export')
# gcc, not Lean's bundled clang, which lacks the gcov runtime.
LEAN_CC=gcc leanc --coverage -o "$build/mtg" "${objects[@]}" "${dependencies[@]}" -L"$prefix/lib"

MTG="$build/mtg" lake test >"$build/tests.log" || { cat "$build/tests.log"; exit 1; }

# The compiler emits several functions for one definition: `___boxed` and `___redArg` entry
# points, and `___at___` copies specialised to a caller, under the caller's package. A definition
# counts as executed if any of them is. Match splitters, the eliminators of inductive types and
# what `deriving DecidableEq` adds around its comparison (the instance, which callers inline, and
# an enumeration's `ofNat`) have no source of ours. The comparisons themselves, `decEq`, are
# still required.
gcov --no-output --function-summaries --object-directory "$build" "${objects[@]}" | awk '
  /^Function / { name = $2; gsub(/\047/, "", name); next }
  name ~ /^lp_(mtg|seeded_x2dshuffle|turn_x2dgame)_/ && /^Lines executed:/ {
    sub(/^lp_(mtg|seeded_x2dshuffle|turn_x2dgame)_/, "", name)
    sub(/___at___.*/, "", name)
    while (sub(/___(boxed|redArg|impl)$/, "", name)) { }
    if (name ~ /(Mtg|SeededShuffle|TurnGame)_/ && name !~ /_splitter$|_elim$|_ctorElim$|_ctorIdx$/ &&
        name !~ /^(Mtg|TurnGame)_(instDecidableEq[A-Za-z]+|(Color|Keyword|Kind|Phase|Side)_ofNat)$/) {
      seen[name] = 1
      if ($0 !~ /^Lines executed:0\.00%/) executed[name] = 1
    }
  }
  /^Lines executed:/ { name = "" }
  END {
    for (name in seen) {
      total++
      if (!(name in executed)) { print "not executed: " name; missed++ }
    }
    if (total == 0) { print "no functions found"; exit 1 }
    printf "Function coverage: %d of %d (%.1f%%)\n", total - missed, total, 100 * (total - missed) / total
    exit missed > 0
  }'
