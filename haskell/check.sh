#!/usr/bin/env bash
# Everything CI runs. Needs ghc 9.12.5 with its hpc, cabal, git, curl and
# x86-64 Linux.
set -euo pipefail
cd "$(dirname "$0")"

# The latest finished milestone, whose guarantees have to be demonstrated.
milestone=3

# Separate from dist-newstyle: this build is instrumented for coverage.
build=dist-check

hlint_version=3.10
hlint_sha256=ccabc8802a58154699a3583b8dddc5ea2e6d65753a62c45c0e80088ebb16b42b
hlint=$build/hlint-$hlint_version/hlint
if [[ ! -x $hlint ]]; then
  mkdir -p "$build"
  curl -fsSL -o "$build/hlint.tar.gz" \
    "https://github.com/ndmitchell/hlint/releases/download/v$hlint_version/hlint-$hlint_version-x86_64-linux.tar.gz"
  echo "$hlint_sha256  $build/hlint.tar.gz" | sha256sum --check --quiet
  tar -xzf "$build/hlint.tar.gz" -C "$build"
fi
git ls-files -z --cached --others --exclude-standard '*.hs' | xargs -0 "$hlint"

# cabal.project makes warnings errors. A test run of the program adds to the
# coverage its earlier runs left in mtg.tix, which GHC wants to be asked for.
options=(
  --builddir="$build"
  --ghc-options="-fhpc -hpcdir $PWD/$build/hpc -with-rtsopts=--read-tix-file=yes"
)
cabal update
cabal build all "${options[@]}"
rm -f ./*/*.tix
cabal test all "${options[@]}" --test-show-details=direct | tee "$build/test.log"

# Each guarantee of a finished milestone is named by a test that ran.
guarantees=spec/guarantees.md
[[ -f $guarantees ]] || guarantees=../spec/guarantees.md
ids=$(awk -F'|' -v milestone="$milestone" '$3 + 0 >= 1 && $3 + 0 <= milestone { print $2 }' "$guarantees")
if [[ -z $ids ]]; then
  echo "check.sh: no guarantees found in $guarantees" >&2
  exit 1
fi
for id in $ids; do
  if ! grep -qw -- "$id" "$build/test.log"; then
    echo "check.sh: no test names $id" >&2
    exit 1
  fi
done

# Fails unless the tix file shows every part of the package's code as run.
coverage() {
  local tix=$1 package=$2 report
  report=$(hpc report "$tix" --hpcdir="$build/hpc" --include="$package:")
  printf 'Coverage of %s\n%s\n' "$package" "$report"
  if grep -q 'expressions used (0/0)' <<<"$report" ||
    grep '%' <<<"$report" | grep -qv '^ *100% '; then
    echo "check.sh: coverage of $package is below 100%" >&2
    exit 1
  fi
}
# The program's, as the tests' runs of it recorded it; a library's, as its own
# tests did.
coverage mtg/mtg.tix mtg-0.1.0-inplace-mtg
coverage mtg/mtg-test.tix mtg-0.1.0-inplace
coverage seeded-shuffle/seeded-shuffle-test.tix seeded-shuffle-0.1.0-inplace
