#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
output=$(mktemp)
trap 'rm -f "$output"' 0
trap 'exit 1' HUP INT TERM
python3 -I checks/verify_rank.py 5 101 > "$output"
cmp "$output" data/witness-101.txt
python3 -I checks/exact_minors.py
if python3 -I checks/exact_minors.py --zero-hessian-control > /dev/null 2>&1; then
  echo "The zero-Hessian guard accepted (x+y+z)^5." >&2
  exit 1
fi
echo "The quintic certificate matches both minors and every witness index."
