#!/usr/bin/env bash
# Everything CI runs. Needs ghc 9.12.5 with its hpc, cabal, git, curl and
# x86-64 Linux.
set -euo pipefail
cd "$(dirname "$0")"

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
rm -f mtg/*.tix
cabal test all "${options[@]}" --test-show-details=direct

# Coverage of the program's own modules, as the tests' runs of it recorded it.
report=$(hpc report mtg/mtg.tix --hpcdir="$build/hpc")
echo "$report"
if grep '%' <<<"$report" | grep -qv '^ *100% '; then
  echo "check.sh: coverage is below 100%" >&2
  exit 1
fi
