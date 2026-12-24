#!/usr/bin/env bash
# Check whether IronSpec can analyze a source file of this project.
set -euo pipefail
ROOT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
source "$ROOT_DIR/tools/third_party.sh"

files=("$@")
if [[ $# -gt 1 || ( $# -eq 1 && ( "$1" != src/*.dfy || ! -f "$ROOT_DIR/$1" ) ) ]]; then
  echo "Usage: run.sh ironspec [src/FILE.dfy]" >&2
  exit 2
fi
[[ $# -eq 1 ]] || files=($(cd "$ROOT_DIR" && ls src/*.dfy))

: "${Z3_PATH:?run this through run.sh}"
use_tool_directory ironspec
fetch_commit https://github.com/GLaDOS-Michigan/IronSpec 28d01ef64a9eeadc28a32c0bc08d89436fe03e04 source
if [[ ! -f "$TOOL_DIR/built" ]]; then
  echo "Building IronSpec's fork of Dafny 3.8.1; the first build takes several minutes"
  # Its Gradle wrapper cannot run on a current Java, and nothing here needs the Java runtime.
  sandbox online bash -ec '
    cd source
    sed -i "s|Command=\"./gradlew -q build\"|Command=\"mkdir -p build/libs \&amp;\&amp; touch build/libs/DafnyRuntime.jar\"|" \
      Source/DafnyRuntime/DafnyRuntime.csproj
    rm -f global.json
    dotnet build -v q Source/DafnyDriver/DafnyDriver.csproj' > "$TOOL_DIR/build.log" 2>&1 || {
    echo "IronSpec failed to build; see $TOOL_DIR/build.log" >&2
    exit 1
  }
  touch "$TOOL_DIR/built"
fi

rm -rf "$TOOL_DIR/work"
mkdir -p "$TOOL_DIR/work"
cp -r "$ROOT_DIR/src" "$TOOL_DIR/work/"
started=$SECONDS
accepted=()
: > "$TOOL_DIR/resolve.log"
for file in "${files[@]}"; do
  if sandbox offline bash -c 'cd work && exec dotnet ../source/Binaries/Dafny.dll /compile:0 /noVerify "$1"' \
      ironspec "$file" >> "$TOOL_DIR/resolve.log" 2>&1; then
    accepted+=("$file")
  fi
done

# Its mutation testing and sanity checker both target a predicate, and both send
# every check to a gRPC server built with Bazel 4.0 from another repository.
targets=()
for file in "${accepted[@]}"; do
  ! grep -qE '^[[:space:]]*((ghost|opaque|static)[[:space:]]+)*predicate[[:space:]]' "$ROOT_DIR/$file" ||
    targets+=("$file")
done

{
  head -n 5 "$TOOL_DIR/resolve.log"
  echo
  echo "IronSpec cannot analyze this code base (${#files[@]} file(s) checked in $((SECONDS - started))s):"
  echo "- It is a fork of Dafny 3.8.1, which rejects the Dafny 4 source of $((${#files[@]} - ${#accepted[@]})) file(s)."
  echo "- It analyzes only predicates; of the ${#accepted[@]} file(s) it accepts (${accepted[*]:-none}),"
  echo "  ${#targets[@]} declare one."
  echo "- Its analyses also need the IronSpec-dafny-grpc-server, which this command does not provide."
  echo "Full output: $TOOL_DIR/resolve.log"
} >&2
exit 1
