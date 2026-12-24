#!/usr/bin/env bash
# Mutate Dafny implementations with MutDafny and report mutants that still verify.
set -euo pipefail
ROOT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT_DIR/tools/third_party.sh"

usage() {
  cat >&2 <<'USAGE'
Usage: run.sh mutdafny [--limit N] [src/FILE.dfy [SYMBOL]]
Mutate the named declaration, the whole file, or every source file.
--limit stops after N mutants of each file. Each mutant re-verifies its file.
USAGE
  exit 2
}

limit=0
if [[ "${1:-}" == --limit ]]; then
  [[ "${2:-}" =~ ^[1-9][0-9]*$ ]] || usage
  limit=$2
  shift 2
fi
[[ $# -le 2 && "${1:-}" != -* ]] || usage
symbol=${2:-}
if [[ $# -gt 0 ]]; then
  [[ -f "$ROOT_DIR/$1" && "$1" == src/*.dfy ]] || usage
  files=("$1")
else
  files=()
  for file in "$ROOT_DIR"/src/*.dfy; do files+=("src/${file##*/}"); done
fi

: "${Z3_PATH:?run this through run.sh}"
use_tool_directory mutdafny
# MutDafny needs its own fork of Dafny 4.10.1, which adds a plugin hook.
fetch_commit https://github.com/MutDafny/mutdafny ff1b103e694821e0548844b0b7dcfb1f7cafdd91 source
dafny=/tool/source/dafny/Binaries/Dafny.dll
plugin=/tool/source/mutdafny/bin/Debug/net8.0/mutdafny.dll
if [[ ! -f "$TOOL_DIR/built" ]]; then
  echo "Building MutDafny and its Dafny fork; the first build takes several minutes"
  sandbox online bash -ec '
    cd source
    git submodule update -q --init --depth 1 dafny
    rm -f dafny/global.json  # it pins a .NET 8 SDK; build with the installed one
    # The fork embeds a Java runtime that mutating Dafny never uses, and its Gradle
    # build fails here, so an empty jar stands in.
    sed -i "s|Command=\"./gradlew build\"|Command=\"mkdir -p build/libs \&amp;\&amp; touch build/libs/DafnyRuntime-4.10.1.jar\"|" \
      dafny/Source/DafnyRuntime/DafnyRuntime.csproj
    dotnet build -v q dafny/Source/Dafny/Dafny.csproj
    dotnet build -v q mutdafny/mutdafny.csproj' > "$TOOL_DIR/build.log" 2>&1 || {
    echo "MutDafny failed to build; see $TOOL_DIR/build.log" >&2
    exit 1
  }
  touch "$TOOL_DIR/built"
fi

# The plugin writes its targets and mutant sources to the working directory.
run_dafny() {
  sandbox offline bash -c 'cd /tool/work && exec "$@"' dafny \
    dotnet "$dafny" verify "$file" --solver-path /z3 --standard-libraries --allow-warnings "$@"
}

# MutDafny can select a method but not a function, so select any declaration by
# the bytes it spans: up to its closing brace or the next declaration.
span() {
  python3 - "$ROOT_DIR/$1" "$symbol" <<'PYTHON'
import re, sys
source, name = open(sys.argv[1], "rb").read(), re.escape(sys.argv[2].encode())
keywords = rb"(?:(?:ghost|opaque|static|twostate)[ \t]+)*(?:function|method|predicate|lemma|const)"
start = re.search(rb"^([ \t]*)" + keywords + rb"[ \t]+(?:\{[^}\n]*\}[ \t]*)*" + name + rb"\b", source, re.M)
if not start:
    sys.exit(f"{sys.argv[2]} is not declared in {sys.argv[1]}")
end = re.compile(rb"^[ \t]{0,%d}(?:\}|datatype\b|type\b|class\b|" % len(start[1]) + keywords + rb"\b)", re.M)
following = end.search(source, start.end())
print(start.start(), following.start() if following else len(source))
PYTHON
}
if [[ -n "$symbol" ]]; then
  range=$(span "${files[0]}") || exit 2
  read -r from to <<< "$range"
fi

rm -rf "$TOOL_DIR/work"
mkdir -p "$TOOL_DIR/work"
cp -r "$ROOT_DIR/src" "$ROOT_DIR/reference" "$TOOL_DIR/work/"
started=$SECONDS
killed=0 survived=0 invalid=0 timed_out=0 survivors=()
for file in "${files[@]}"; do
  echo "== $file"
  if ! run_dafny > "$TOOL_DIR/baseline.log" 2>&1; then
    echo "MutDafny's Dafny 4.10.1 does not verify the unmutated $file; see $TOOL_DIR/baseline.log" >&2
    exit 1
  fi
  rm -f "$TOOL_DIR/work/targets.csv"
  run_dafny --plugin "$plugin,scan uri:${file##*/}" > "$TOOL_DIR/scan.log" 2>&1 || true
  if [[ ! -s "$TOOL_DIR/work/targets.csv" ]]; then
    echo "No mutation targets found; see $TOOL_DIR/scan.log"
    continue
  fi
  targets=()
  while IFS= read -r target; do
    start=${target%%-*}
    [[ -z "$symbol" ]] || { [[ "$start" =~ ^[0-9]+$ ]] && ((start >= from && start < to)); } || continue
    targets+=("$target")
  done < "$TOOL_DIR/work/targets.csv"
  echo "${#targets[@]} mutation targets"
  tried=0
  for target in "${targets[@]}"; do
    [[ $limit -eq 0 || $tried -lt $limit ]] || break
    tried=$((tried + 1))
    IFS=, read -r position operator argument <<< "$target"
    rm -f "$TOOL_DIR"/work/*.dfy
    output=$(run_dafny --plugin "$plugin,mut $position $operator $argument" 2>&1) || true
    # The offset counts from the start of the file. Operator-wide targets have none,
    # and a span beginning at zero names no line.
    location=$file
    [[ ! "${position%%-*}" =~ ^[1-9][0-9]*$ ]] ||
      location+=:$(($(head -c "${position%%-*}" "$ROOT_DIR/$file" | wc -l) + 1))
    description="$location $operator $argument"
    if ! compgen -G "$TOOL_DIR/work/*.dfy" >/dev/null ||
        ! grep -q 'Dafny program verifier finished' <<< "$output"; then
      outcome=invalid invalid=$((invalid + 1))
    elif grep -q 'verifier finished.* 0 errors' <<< "$output" && ! grep -q 'time out' <<< "$output"; then
      outcome=survived survived=$((survived + 1))
      survivors+=("$description")
    elif grep -q 'verifier finished.* 0 errors' <<< "$output"; then
      outcome="timed out" timed_out=$((timed_out + 1))
    else
      outcome=killed killed=$((killed + 1))
    fi
    echo "  $outcome: $description"
  done
done

echo "MutDafny: $killed killed, $survived survived, $timed_out timed out, $invalid invalid in $((SECONDS - started))s"
if [[ $survived -gt 0 ]]; then
  echo "Survivors still verify their own file; a caller elsewhere may still reject them."
  printf '  %s\n' "${survivors[@]}"
fi
