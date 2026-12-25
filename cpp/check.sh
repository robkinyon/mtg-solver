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

mapfile -t files < <(git ls-files --cached --others --exclude-standard '*.cpp' '*.hpp')
mapfile -t sources < <(printf '%s\n' "${files[@]}" | grep '\.cpp$')

clang-format --dry-run -Werror "${files[@]}"

for preset in release coverage sanitize; do
    cmake --preset "$preset"
    cmake --build "build/$preset"
    # Counts left by an earlier run would add to this one's coverage.
    find "build/$preset" -name '*.gcda' -delete
    ctest --test-dir "build/$preset" --output-on-failure --no-tests=error
done

# clang has to be told where the pinned g++ keeps its standard library, and
# does not know all of g++'s warning flags.
clang-tidy -p build/release --quiet \
    --extra-arg=--gcc-install-dir="$(dirname "$(g++ -print-libgcc-file-name)")" \
    --extra-arg=-Wno-unknown-warning-option \
    "${sources[@]}"

gcovr --root . --filter '(apps|packages)/.*/(src|include)/' --fail-under-line 100 \
    --print-summary build/coverage
