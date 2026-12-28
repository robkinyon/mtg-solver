#!/usr/bin/env bash
# Lists every function Verus is told not to check, and fails on code that is
# outside `verus!` without being marked: Verus would skip it silently.
set -euo pipefail
cd "$(dirname "$0")/.."

sources=$(find . -path ./target -prune -o -path '*/src/*.rs' ! -name tests.rs -print | sed 's|^\./||' | sort)
mark='#[cfg_attr(verus_only, verifier::external)]'

# Modules marked external as a whole.
external_files=$(for file in $sources; do
    awk -v directory="$(dirname "$file")" -v mark="$mark" '
        marked && /^(pub )?mod [a-z_]+;$/ { sub(/;$/, ""); print directory "/" $NF ".rs" }
        { marked = $0 == mark }' "$file"
done)

for file in $sources; do
    if grep -qxF "$file" <<<"$external_files"; then
        grep -oE '\bfn [a-z_0-9]+' "$file" | sed "s|^fn |$file |"
        continue
    fi
    awk -v file="$file" -v mark="$mark" '
        /^verus! \{$/ { inside = 1; next }
        /^\} \/\/ verus!$/ { inside = 0; next }
        inside && /verifier::external/ { marked = 1 }
        inside && marked && match($0, /(fn|struct|enum|impl|trait|mod) [A-Za-z_0-9]+/) {
            split(substr($0, RSTART, RLENGTH), item, " ")
            print file, item[2]
            marked = 0
        }
        inside || /^[[:space:]]*(\/\/.*)?$/ || /^(pub )?(use|mod) [^{}]*(\{[^{}]*\})?;$/ { next }
        /^#\[cfg\(test\)\]$/ { next }
        /^#!?\[(allow\([a-z_]+\)|cfg\(verus_only\)|cfg_attr\(not\(verus_only\), allow\(dead_code\)\))\]$/ || $0 == mark { next }
        { print file ":" NR ": code outside verus!: " $0 > "/dev/stderr"; failed = 1 }
        END { exit failed }' "$file"
done
