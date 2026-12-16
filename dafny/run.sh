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

SOURCES=(
  src/Decks.dfy src/Combinatorics.dfy src/ExactFractions.dfy src/TurnEngine.dfy
  src/CardCatalog.dfy src/OpeningTurn.dfy src/DealOutcomes.dfy src/NativeMap.dfy
  src/DrawFrontier.dfy src/OpeningHandWeights.dfy src/OpeningHandSeeding.dfy src/DealAnalysis.dfy
)
REFERENCE_SOURCES=(
  reference/DeckEnumeration.dfy reference/OpeningHandProbabilities.dfy
  reference/ScriptedDeals.dfy reference/VerificationExamples.dfy
)
NATIVE_SOURCE=src/native_map.rs
BUILD_DIR=build
TRANSLATION_OPTIONS=(
  rs src/DealAnalysis.dfy "$NATIVE_SOURCE"
  --solver-path "$Z3_PATH"
  --enforce-determinism
  --include-runtime
  --output "$BUILD_DIR/DealAnalysis.rs"
)
TRANSLATION_STAMP="$BUILD_DIR/.deal-analysis-rust-translation-key"

# Fingerprint source contents, translation options, and tool versions so stale generated Rust is
# rebuilt.
translation_key() {
  local dafny_version z3_version
  dafny_version=$(dafny --version 2>&1)
  z3_version=$("$Z3_PATH" -version 2>&1)

  {
    printf '%s\0' "$dafny_version" "$z3_version" "${TRANSLATION_OPTIONS[@]}"
    for source in "${SOURCES[@]}" "$NATIVE_SOURCE"; do
      printf '%s\0' "$source"
      sha256sum "$source"
    done
  } | sha256sum | cut -d' ' -f1
}

# Verify production and reference sources, including the standard sequence proofs used by reference.
verify() {
  echo "Verifying Dafny sources"
  dafny verify --solver-path "$Z3_PATH" --standard-libraries "$@" "${SOURCES[@]}" "${REFERENCE_SOURCES[@]}"
}

# Reuse a complete cached translation, or regenerate Rust and record its cache key after success.
translate() {
  mkdir -p "$BUILD_DIR"

  local cache_key cached_key
  cache_key=$(translation_key)
  cached_key=""
  if [[ -f "$TRANSLATION_STAMP" ]]; then
    IFS= read -r cached_key < "$TRANSLATION_STAMP" || true
  fi

  if [[ "$cached_key" == "$cache_key" &&
        -s "$BUILD_DIR/DealAnalysis-rust/src/DealAnalysis.rs" &&
        -s "$BUILD_DIR/DealAnalysis-rust/src/${NATIVE_SOURCE##*/}" &&
        -s "$BUILD_DIR/DealAnalysis-rust/runtime/Cargo.toml" &&
        -s "$BUILD_DIR/DealAnalysis-rust/runtime/src/lib.rs" &&
        -s "$BUILD_DIR/DealAnalysis-rust/runtime/src/big_int.rs" &&
        -s "$BUILD_DIR/DealAnalysis-rust/runtime/src/system/mod.rs" ]]; then
    echo "Dafny Rust translation is up to date"
    return
  fi

  echo "Translating Dafny sources to Rust"
  rm -f "$TRANSLATION_STAMP"
  dafny translate "${TRANSLATION_OPTIONS[@]}"
  printf '%s\n' "$cache_key" > "$TRANSLATION_STAMP.tmp"
  mv "$TRANSLATION_STAMP.tmp" "$TRANSLATION_STAMP"
}

# Translate when needed, then forward arguments to the Rust CLI.
run() {
  translate
  CARGO_TARGET_DIR="$BUILD_DIR/cli-target" \
    cargo run --manifest-path cli/Cargo.toml -- "$@"
}

# Translate when needed, then compile the generated library and its CLI.
build() {
  translate
  CARGO_TARGET_DIR="$BUILD_DIR/cli-target" \
    cargo build --manifest-path cli/Cargo.toml
}

# Remove generated Rust, the translation stamp, and the Cargo target directory together.
clean() {
  rm -rf "$BUILD_DIR"
}

case "${1:-all}" in
  verify) shift; verify "$@" ;;
  build) build ;;
  run) shift; run "$@" ;;
  --*) run "$@" ;;
  translate) translate ;;
  clean) clean ;;
  all) verify && build ;;
  *)
    echo "Usage: $0 [verify|build|run|translate|clean|all] [card options]" >&2
    echo "Run $0 --help to list card options." >&2
    exit 2
    ;;
esac
