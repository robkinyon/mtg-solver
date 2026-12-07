#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cd "$ROOT_DIR"

Z3_PATH=${Z3_SOLVER_PATH:-}
if [[ -z "$Z3_PATH" ]]; then
  Z3_PATH=$(find "$HOME/.vscode/extensions" -type f -path '*/github/dafny/z3/bin/z3-*' 2>/dev/null | sort -V | head -n 1)
fi

if [[ -z "$Z3_PATH" || ! -x "$Z3_PATH" ]]; then
  echo "Z3 not found. Set Z3_SOLVER_PATH to a z3 executable." >&2
  exit 1
fi

SOURCES=(src/Deck.dfy src/Combinatorics.dfy src/Probability.dfy src/GoldfishTurn.dfy src/OpeningTurn.dfy src/MountainBoltSimulation.dfy src/OutcomeDistribution.dfy src/Aggregation.dfy)
BUILD_DIR=build

verify() {
  echo "Verifying Dafny sources"
  dafny verify --solver-path "$Z3_PATH" "${SOURCES[@]}"
}

build() {
  echo "Building Dafny sources as C#"
  mkdir -p "$BUILD_DIR"
  dafny build --solver-path "$Z3_PATH" --target cs --output "$BUILD_DIR/mtg-solver.dll" src/Probability.dfy
}

clean() {
  rm -rf "$BUILD_DIR"
}

case "${1:-all}" in
  verify) verify ;;
  build) build ;;
  clean) clean ;;
  all) verify && build ;;
  *)
    echo "Usage: $0 [verify|build|clean|all]" >&2
    exit 2
    ;;
esac
