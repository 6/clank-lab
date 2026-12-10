#!/usr/bin/env bash
# The tame-tower checks of Corollary 12 and Remark 13: checks the arithmetic hypotheses
# with PARI, builds the C engine, derives the Manin-symbol table, cross-checks it with PARI,
# runs the tame-tower and degree-49 checks, the functional-equation check of Step 8,
# and the scan of the primes q < 200000.
# Needs gcc, Python 3 and (for the PARI parts) cypari2 2.2.4 with PARI/GP 2.17.2.
# Usage: bash run_all.sh PYTHON_WITH_CYPARI2
set -euo pipefail
dir=$(cd -- "$(dirname -- "$0")" && pwd)
py=${1:-python3}
work=$(mktemp -d); trap 'rm -rf -- "$work"' EXIT
if /usr/bin/time -f "" true 2>/dev/null; then
  t() { /usr/bin/time -f "[cpu %U+%S s, peak %M KiB] $*" "$@"; }
else  # no GNU time (for example on macOS): run the steps untimed
  t() { "$@"; }
fi
cd "$work"
t "$py" -I "$dir/hypotheses.py"
t gcc -O2 -Wall -o msym11 "$dir/msym11.c"
t python3 -I "$dir/msym11.py"
cmp msym11_table.txt "$dir/msym11_table.txt"
t "$py" -I "$dir/xcheck_pari.py" "$dir"
t "$py" -I "$dir/tower_check.py" "$work/msym11" 5881 3294173
t python3 -I "$dir/fe_check.py" "$work/msym11" "$work" 29 5881 144061 3294173
t ./msym11 scan 200000 > scan.txt
echo "scan output sha256 $(sha256sum scan.txt | cut -d' ' -f1)"
t python3 -I "$dir/scan_summary.py" scan.txt
