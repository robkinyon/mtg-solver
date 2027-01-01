#!/usr/bin/env bash
# Everything CI runs. Needs g++, the tools in requirements.txt and VCPKG_ROOT.
set -euo pipefail
cd "$(dirname "$0")"
: "${VCPKG_ROOT:?set VCPKG_ROOT to a vcpkg checkout}"

for tool in clang-format clang-tidy cmake gcovr ninja; do
    version=$(sed -n "s/^$tool==//p" requirements.txt)
    "$tool" --version | grep -qwF "$version" || {
        echo "$tool $version is required" >&2
        exit 1
    }
done

# The latest finished milestone. A test must name each guarantee up to it.
milestone=6
guarantees=spec/guarantees.md
[ -f "$guarantees" ] || guarantees=../spec/guarantees.md
# Its table rows read "| ID | milestone | guarantee |".
mapfile -t ids < <(awk -F '|' -v latest="$milestone" \
    '$2 ~ /-[0-9]+ *$/ && $3 + 0 >= 1 && ($3 + 0 <= latest || $2 == " KEY-1 ") && $4 !~ /Withdrawn at milestone 7/ { gsub(/ /, "", $2); print $2 }' "$guarantees")
[ "${#ids[@]}" -gt 0 ] || {
    echo "no guarantees found in $guarantees" >&2
    exit 1
}
for id in "${ids[@]}"; do
    grep -rqwF -- "$id" apps/*/tests packages/*/tests || {
        echo "no test names guarantee $id" >&2
        exit 1
    }
done

# A test must be named after each clause up to it, call the clause's predicate and
# say which part of the specification it serves and why, as must every test that
# shows a SHUFFLE guarantee.
goals=$(dirname "$guarantees")/goals.md
statements=apps/mtg/tests/statements.hpp
checks=apps/mtg/tests/statements_test.cpp
# Its clause rows read "| ID | milestone | claim | ...".
mapfile -t clauses < <(awk -F '|' -v latest="$milestone" \
    '$2 ~ /-[0-9]+\.[0-9]+ *$/ && $3 + 0 >= 1 && ($3 + 0 <= latest || $2 ~ /^ KEY-1\./) && $4 !~ /Withdrawn at milestone 7/ { gsub(/ /, "", $2); gsub(/[-.]/, "_", $2); print $2 }' \
    "$goals")
[ "${#clauses[@]}" -gt 0 ] || {
    echo "no clauses found in $goals" >&2
    exit 1
}
for clause in "${clauses[@]}"; do
    grep -q "^inline bool $clause(" "$statements" || {
        echo "no predicate for clause $clause in $statements" >&2
        exit 1
    }
    # From the test's first line to its closing brace.
    sed -n "/^TEST_CASE(\"$clause\")/,/^}/p" "$checks" | grep -qF "statements::$clause(" || {
        echo "no check of clause $clause in $checks" >&2
        exit 1
    }
done
# The comment right above a test must hold "Spec:" with a quotation, and "Why:".
awk -v checks="$checks" '
    /^\/\// { comment = comment $0 " "; next }
    /^TEST_CASE\(/ {
        at = FILENAME ":" FNR
        # A long title is on the lines after.
        title = $0
        while (title !~ /\{/ && (getline more) > 0) title = title more
        if ((FILENAME == checks || title ~ /SHUFFLE-/) && comment !~ /Spec: .*".*Why: ./) {
            print at ": no Spec: and Why: comment" > "/dev/stderr"
            bad = 1
        }
    }
    { comment = "" }
    END { exit bad }
' apps/*/tests/*.cpp packages/*/tests/*.cpp

mapfile -t files < <(git ls-files --cached --others --exclude-standard '*.cpp' '*.hpp')
mapfile -t sources < <(printf '%s\n' "${files[@]}" | grep '\.cpp$')

clang-format --dry-run -Werror "${files[@]}"

for preset in release coverage sanitize; do
    cmake --preset "$preset"
    cmake --build "build/$preset"
    # Counts left by an earlier run would add to this one's coverage.
    find "build/$preset" -name '*.gcda' -delete
    # Coverage counts what generated games happen to reach, so its build takes
    # one seed and measures the same on every run. The others draw their own.
    seed=()
    if [ "$preset" = coverage ]; then seed=(RC_PARAMS=seed=1); fi
    env "${seed[@]}" ctest --test-dir "build/$preset" --output-on-failure --no-tests=error
done

# clang has to be told where the pinned g++ keeps its standard library, and
# does not know all of g++'s warning flags. It also reports what RapidCheck's
# headers use that C++23 deprecates; the g++ builds still refuse deprecations.
clang-tidy -p build/release --quiet \
    --extra-arg=--gcc-install-dir="$(dirname "$(g++ -print-libgcc-file-name)")" \
    --extra-arg=-Wno-unknown-warning-option \
    --extra-arg=-Wno-deprecated-declarations \
    "${sources[@]}"

# A line of a template counts as run if any instance of it runs. A line with only a
# brace is not counted: g++ puts the clean-up after an exception on it.
gcovr --root . --filter '(apps|packages)/.*/(src|include)/' --merge-lines --fail-under-line 100 \
    --exclude-noncode-lines --print-summary build/coverage

# Check the built program against the shared command-line contract.
python3 "${guarantees%/*}"/vectors/check_cli.py build/release/apps/mtg/mtg
