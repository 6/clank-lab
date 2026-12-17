#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp Main.lean Cage.lean Signs.lean Fibre.lean Transport.lean Polynomial.lean Assembly.lean check.py dual.json intervals.py cage.py "$d/"
cd "$d"
unset PYTHONOPTIMIZE
export LEAN_PATH=$PWD
python3 cage.py > Distribution.lean
python3 intervals.py > Tables.lean
sha256sum Distribution.lean Tables.lean
for mod in Main Cage Distribution Signs Fibre Transport Polynomial Tables Assembly; do
    lean +leanprover/lean4:v4.34.0 -j1 -T2000000 -s64000 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
