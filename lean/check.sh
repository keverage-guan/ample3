#!/bin/bash
# Check the proof against a Mathlib v4.28.0 that is already built, without downloading anything.
# Usage (Git Bash on Windows, or Linux/macOS), from this folder:
#   bash check.sh PATH/TO/other_project/.lake/packages
# Only reads from that folder. Output goes to a temporary folder that is deleted at the end.
set -u
[ -d "${1:-}/mathlib/.lake/build/lib/lean/Mathlib" ] || { echo "no built Mathlib in '${1:-}'"; exit 2; }
cd "$(dirname "$0")" || exit 2
if pwd -W >/dev/null 2>&1; then native() { (cd "$1" && pwd -W); }; sep=';'
else native() { (cd "$1" && pwd); }; sep=':'; fi
out=$(mktemp -d) || exit 2
trap 'rm -rf "$out"' EXIT
mkdir "$out/Ample3"
path=$(native "$out")
for d in "$1"/*/.lake/build/lib/lean; do path="$path$sep$(native "$d")"; done
export LEAN_PATH="$path"
build() { lean "+$(cat lean-toolchain | tr -d '\r\n')" -o "$(native "$out")/$1.olean" "$1.lean"; }
fail() { echo "FAILED"; exit 1; }
build Ample3/Basic || fail
build Ample3/Growth & a=$!
build Ample3/Local & b=$!
wait $a; ra=$?; wait $b; rb=$?
[ $ra = 0 ] && [ $rb = 0 ] || fail
build Ample3/Main || fail
echo "OK: all files compile"
