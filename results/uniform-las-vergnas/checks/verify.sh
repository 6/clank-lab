#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
python3 -I -O check.py ../data/H.txt
python3 -I -O independent.py ../data/H.txt
python3 -E -s -B -O replay.py
# Corruption 1: flip the first sign ('+' -> '-') in H.txt.
sed '0,/+/s/+/-/' ../data/H.txt > "$tmp/flipped.txt"
if python3 -I -O check.py "$tmp/flipped.txt" > "$tmp/log" 2>&1; then
    echo "corrupted H (flipped first sign) passed check.py" >&2
    exit 1
fi
grep -Fq 'ValueError: GP at ' "$tmp/log"
if python3 -I -O independent.py "$tmp/flipped.txt" > "$tmp/log" 2>&1; then
    echo "corrupted H (flipped first sign) passed independent.py" >&2
    exit 1
fi
grep -Fq 'FAIL: seed GP rank 4' "$tmp/log"
# Corruption 2: replace all '-' with '+' in H.txt.
tr '-' '+' < ../data/H.txt > "$tmp/positive.txt"
if python3 -I -O check.py "$tmp/positive.txt" > "$tmp/log" 2>&1; then
    echo "corrupted H (all positive) passed check.py" >&2
    exit 1
fi
grep -Fq 'ValueError: constant D at size 3' "$tmp/log"
if python3 -I -O independent.py "$tmp/positive.txt" > "$tmp/log" 2>&1; then
    echo "corrupted H (all positive) passed independent.py" >&2
    exit 1
fi
grep -Fq 'mutations containing point 12' "$tmp/log"
echo "Both checkers rejected both corrupted inputs."
