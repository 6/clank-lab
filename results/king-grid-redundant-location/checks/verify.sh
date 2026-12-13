#!/bin/sh
set -eu
cd "$(dirname "$0")"
checks=$(pwd)
cd ../data
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
# Compare all local verdicts and exact slacks, then every five-square.
for checker in dual erasure; do
    python3 -I "$checks/$checker.py" potential.txt "$dir/$checker"
done
cmp "$dir/dual" "$dir/erasure"
echo "all verdicts, slacks and extensions agree"

# Change only the top strip of an admissible tight example to give
# it a prohibitive outgoing potential. An unrelated failure is fatal.
python3 -I - "$dir/bad" <<'PY'
from pathlib import Path
import sys

v = Path('potential.txt').read_text().split()
v[0x349] = '10000'
Path(sys.argv[1]).write_text(' '.join(v) + '\n')
PY
for checker in dual erasure; do
    status=0
    python3 -I "$checks/$checker.py" "$dir/bad" "$dir/partial" 2>"$dir/reason" || status=$?
    echo "$checker tamper exit=$status $(cat "$dir/reason")"
    test "$status" = 1
    grep -Eq '^negative slack [0-9a-f]{4}$' "$dir/reason"
done
