#!/usr/bin/env bash
# Runs the tests against a gcov build of the program and fails unless every function
# compiled from its Lean sources is executed. Arguments: the program's modules.
set -euo pipefail

build=.lake/build/coverage
rm -rf "$build"
mkdir -p "$build"
prefix=$(lean --print-prefix)

objects=()
for module in "$@"; do
  object="$build/${module//./_}.o"
  gcc --coverage -O0 -I "$prefix/include" -c ".lake/build/ir/${module//.//}.c" -o "$object"
  objects+=("$object")
done
mapfile -t dependencies < <(find .lake/packages/Cli/.lake/build/ir -name '*.c.o.export')
# gcc, not Lean's bundled clang, which lacks the gcov runtime.
LEAN_CC=gcc leanc --coverage -o "$build/mtg" "${objects[@]}" "${dependencies[@]}" -L"$prefix/lib"

MTG="$build/mtg" lake test >"$build/tests.log" || { cat "$build/tests.log"; exit 1; }

# `___boxed` wrappers and `_spec_` copies of library code have no Lean source of ours.
gcov --no-output --function-summaries --object-directory "$build" "${objects[@]}" | awk '
  /^Function / { name = $2; gsub(/\047/, "", name); next }
  name ~ /^lp_mtg_/ && name !~ /___boxed$|_spec_/ && /^Lines executed:/ {
    total++
    if ($0 ~ /^Lines executed:0\.00%/) { print "not executed: " name; missed++ }
  }
  /^Lines executed:/ { name = "" }
  END {
    if (total == 0) { print "no functions found"; exit 1 }
    printf "Function coverage: %d of %d (%.1f%%)\n", total - missed, total, 100 * (total - missed) / total
    exit missed > 0
  }'
