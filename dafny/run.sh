#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
INVOCATION_DIR=$PWD
cd "$ROOT_DIR"

Z3_PATH=${Z3_SOLVER_PATH:-}
if [[ -z "$Z3_PATH" ]]; then
  Z3_PATH=$(find "$HOME/.vscode/extensions" -type f -path '*/github/dafny/z3/bin/z3-*' 2>/dev/null | sort -V | head -n 1)
fi

if [[ -z "$Z3_PATH" || ! -x "$Z3_PATH" ]]; then
  echo "Z3 not found. Set Z3_SOLVER_PATH to a z3 executable." >&2
  exit 1
fi

BUILD_DIR=build

# Target options precede the command or cards.
target=go
case "${1:-}" in
  --target)
    if [[ $# -lt 2 ]]; then
      echo "--target requires rust or go." >&2
      exit 2
    fi
    target=$2
    shift 2
    ;;
  --target=*) target=${1#--target=}; shift ;;
esac

case "$target" in
  rust|rs)
    target=rust
    native_sources=(src/native_map.rs src/parallel_map.rs src/shuffle.rs)
    translation_inputs=(rs --rust-sync dfyconfig.toml "${native_sources[@]}")
    translation_output="$BUILD_DIR/DealAnalysis.rs"
    generated_files=(
      "$BUILD_DIR/DealAnalysis-rust/src/DealAnalysis.rs"
      "$BUILD_DIR/DealAnalysis-rust/src/native_map.rs"
      "$BUILD_DIR/DealAnalysis-rust/src/parallel_map.rs"
      "$BUILD_DIR/DealAnalysis-rust/src/shuffle.rs"
      "$BUILD_DIR/DealAnalysis-rust/runtime/Cargo.toml"
      "$BUILD_DIR/DealAnalysis-rust/runtime/src/lib.rs"
      "$BUILD_DIR/DealAnalysis-rust/runtime/src/big_int.rs"
      "$BUILD_DIR/DealAnalysis-rust/runtime/src/system/mod.rs"
    )
    ;;
  go|golang)
    target=go
    native_sources=(src/go/*/*.go)
    translation_inputs=(go dfyconfig.toml)
    translation_output="$BUILD_DIR/DealAnalysis.go"
    go_workspace="$ROOT_DIR/$BUILD_DIR/DealAnalysis-go"
    go_cache=${GOCACHE:-"$ROOT_DIR/$BUILD_DIR/go-cache"}
    generated_files=(
      "$go_workspace/src/DealAnalysis/DealAnalysis.go"
      "$go_workspace/src/dafny/dafny.go"
    )
    for source in "${native_sources[@]}"; do
      generated_files+=("$go_workspace/src/${source#src/go/}")
    done
    ;;
  *)
    printf 'Unknown target %s. Choose rust or go.\n' "$target" >&2
    exit 2
    ;;
esac

project_file=dfyconfig.toml
TRANSLATION_OPTIONS=(
  "${translation_inputs[@]}"
  --solver-path "$Z3_PATH"
  --enforce-determinism
  --isolate-assertions
  --include-runtime
  --output "$translation_output"
)
TRANSLATION_STAMP="$BUILD_DIR/.deal-analysis-$target-translation-key"

# Fingerprint source contents, translation options, and tool versions to detect stale output.
translation_key() {
  local dafny_version z3_version
  dafny_version=$(dafny --version 2>&1)
  z3_version=$("$Z3_PATH" -version 2>&1)

  {
    printf '%s\0' "$dafny_version" "$z3_version" "${TRANSLATION_OPTIONS[@]}"
    for source in "$project_file" src/*.dfy "${native_sources[@]}"; do
      printf '%s\0' "$source"
      sha256sum "$source"
    done
  } | sha256sum | cut -d' ' -f1
}

# Verify the selected production sources and the reference proofs, which use standard-library lemmas.
verify() {
  echo "Verifying Dafny sources for $target"
  dafny verify --solver-path "$Z3_PATH" --standard-libraries "$@" "$project_file" src/*.dfy reference/*.dfy
}

# Check each required translator output before reusing its fingerprint.
outputs_exist() {
  local output
  for output in "${generated_files[@]}"; do
    [[ -s "$output" ]] || return 1
  done
}

# Reuse a complete translation for this target or regenerate and stage its native adapter.
translate() {
  mkdir -p "$BUILD_DIR"

  local cache_key cached_key
  cache_key=$(translation_key)
  cached_key=""
  if [[ -f "$TRANSLATION_STAMP" ]]; then
    IFS= read -r cached_key < "$TRANSLATION_STAMP" || true
  fi

  if [[ "$cached_key" == "$cache_key" ]] && outputs_exist; then
    echo "Dafny $target translation is up to date"
    return
  fi

  echo "Translating Dafny sources to $target"
  rm -f "$TRANSLATION_STAMP"
  # Verify the full source set before translating changed inputs. Reuse the
  # proof from an all run when its fingerprint still matches.
  if [[ "${1:-}" != "$cache_key" ]]; then
    verify
    if [[ "$(translation_key)" != "$cache_key" ]]; then
      echo "Dafny inputs changed during verification; rerun the command." >&2
      return 1
    fi
  fi
  if [[ "$target" == go ]]; then
    if ! command -v go >/dev/null || ! command -v goimports >/dev/null; then
      echo "The Go target requires go and goimports on PATH." >&2
      return 1
    fi
    GO111MODULE=off GOPATH="$go_workspace" GOCACHE="$go_cache" \
      dafny translate "${TRANSLATION_OPTIONS[@]}" --no-verify
    local source
    for source in "${native_sources[@]}"; do
      cp "$source" "$go_workspace/src/${source#src/go/}"
    done
  else
    dafny translate "${TRANSLATION_OPTIONS[@]}" --no-verify
  fi
  if ! outputs_exist; then
    echo "Dafny $target translation did not produce the expected files." >&2
    return 1
  fi
  printf '%s\n' "$cache_key" > "$TRANSLATION_STAMP.tmp"
  mv "$TRANSLATION_STAMP.tmp" "$TRANSLATION_STAMP"
}

# Run Go tools against the package layout emitted by the Dafny translator.
go_in_workspace() {
  GO111MODULE=off GOPATH="$go_workspace" GOCACHE="$go_cache" go "$@"
}

# Forward the deck arguments to the selected CLI and preserve its exit status.
run() {
  build
  cd "$INVOCATION_DIR"
  local cli
  if [[ "$target" == go ]]; then
    cli="$ROOT_DIR/$BUILD_DIR/dafny-cli-go"
  else
    cli="$ROOT_DIR/$BUILD_DIR/cli-target/release/dafny-cli"
  fi
  if [[ "${1:-}" == --help || "${1:-}" == -h ||
        ( ( "${1:-}" == match || "${1:-}" == montecarlo ) && ( "${2:-}" == --help || "${2:-}" == -h ) ) ]]; then
    printf 'run.sh resource options: --num-cpus COUNT --max-ram SIZE (GiB by default, e.g. 8G).\n' >&2
  fi
  exec python3 "$ROOT_DIR/resource_limits.py" "$cli" "$@"
}

# Translate when needed, then compile the selected CLI and its generated library.
build() {
  translate "${1:-}"
  if [[ "$target" == go ]]; then
    go_in_workspace build -o "$BUILD_DIR/dafny-cli-go" ./golang-cli
  else
    CARGO_TARGET_DIR="$BUILD_DIR/cli-target" \
      cargo build --release --manifest-path rust-cli/Cargo.toml
  fi
}

# Verify the full project once, then translate the same verified inputs.
verify_and_build() {
  local verified_key
  verified_key=$(translation_key)
  verify && build "$verified_key"
}

go_test_packages=(NativeMap Deal GoldfishGame MatchPlay ParallelMap Shuffle ./golang-cli)

# Exercise the selected handwritten CLI and native map against the generated solver.
test_target() {
  translate
  if [[ "$target" == go ]]; then
    go_in_workspace test "${go_test_packages[@]}"
  else
    CARGO_TARGET_DIR="$BUILD_DIR/cli-target" \
      cargo test --locked --manifest-path rust-cli/Cargo.toml
  fi
}

# Measure the handwritten native code and fail when any of it goes unexecuted.
coverage() {
  translate
  local out="$ROOT_DIR/$BUILD_DIR/coverage-$target"
  rm -rf "$out/profiles"
  mkdir -p "$out/profiles"
  "coverage_$target" "$out"
}

# Unit tests run in process. Only the program entry point needs a built binary.
coverage_go() {
  local out=$1 packages
  packages=$(IFS=,; printf '%s' "${go_test_packages[*]}")
  go_in_workspace test -coverpkg="$packages" -coverprofile="$out/unit.out" "${go_test_packages[@]}"
  go_in_workspace build -cover -coverpkg="$packages" -o "$out/dafny-cli" ./golang-cli
  GOCOVERDIR="$out/profiles" python3 tests/e2e.py "$out/dafny-cli" --case empty
  go_in_workspace tool covdata textfmt -i="$out/profiles" -o "$out/e2e.out"
  { cat "$out/unit.out"; tail -n +2 "$out/e2e.out"; } > "$out/all.out"
  python3 tests/coverage_report.py go "$out/unit.out" "$out/all.out"
}

# tests/parsing.rs runs in process. The other tests under rust-cli/tests spawn the
# binary, so they count as end-to-end.
coverage_rust() {
  local out=$1 tools
  tools=${LLVM_TOOLS_DIR:-$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | sed -n 's/^host: //p')/bin}
  if [[ ! -x "$tools/llvm-cov" || ! -x "$tools/llvm-profdata" ]]; then
    echo "Coverage needs llvm-cov and llvm-profdata matching rustc: add the llvm-tools rustup component or set LLVM_TOOLS_DIR." >&2
    return 1
  fi
  local cargo_test=(cargo test --release --locked --manifest-path rust-cli/Cargo.toml)
  local -x CARGO_TARGET_DIR="$out/target" RUSTFLAGS="-C instrument-coverage"
  local -x LLVM_PROFILE_FILE="$out/profiles/%m-%p.profraw"

  local objects=() executable
  while IFS= read -r executable; do
    objects+=(-object "$executable")
  done < <("${cargo_test[@]}" --no-run --message-format=json | python3 -c '
import json, sys
for line in sys.stdin:
    executable = json.loads(line).get("executable")
    if executable:
        print(executable)')
  # Build scripts are instrumented too and have already written profiles.
  rm -f "$out"/profiles/*

  export_coverage() {
    "$tools/llvm-profdata" merge -sparse "$out"/profiles/*.profraw -o "$out/$1.profdata"
    "$tools/llvm-cov" export -format=lcov -instr-profile="$out/$1.profdata" "${objects[@]}" > "$out/$1.lcov"
  }
  "${cargo_test[@]}" --lib --bins --test parsing
  export_coverage unit
  "${cargo_test[@]}" --test '*'
  export_coverage all
  python3 tests/coverage_report.py rust "$out/unit.lcov" "$out/all.lcov"
}

# Remove both targets' generated code and build outputs.
clean() {
  rm -rf "$BUILD_DIR"
}

case "${1:-all}" in
  verify) shift; verify "$@" ;;
  build) build ;;
  test) test_target ;;
  coverage) coverage ;;
  run) shift; run "$@" ;;
  translate) translate ;;
  clean) clean ;;
  mutdafny) shift; Z3_PATH=$Z3_PATH exec tools/mutdafny.sh "$@" ;;
  ironspec) shift; Z3_PATH=$Z3_PATH exec tools/ironspec.sh "$@" ;;
  all) verify_and_build ;;
  *) run "$@" ;;
esac
