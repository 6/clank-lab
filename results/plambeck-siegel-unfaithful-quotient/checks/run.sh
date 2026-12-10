#!/bin/sh
set -eu

DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
CERT="$DIR/certificate.json"
PY="${PYTHON:-python3}"

echo "=== Checker 1: transitions.py (positive) ==="
"$PY" "$DIR/transitions.py" "$CERT"

echo "=== Checker 1: planted corruptions (must reject with intended diagnostics) ==="
OUT1="$("$PY" "$DIR/transitions.py" "$CERT" --corrupt-flip-p 6 2>&1)" && {
    echo "ERROR: transitions.py accepted --corrupt-flip-p 6" >&2
    exit 1
} || true
echo "$OUT1" | grep -qi "recursion\|mismatch\|fail" || {
    echo "ERROR: unexpected diagnostic for transitions.py --corrupt-flip-p 6: $OUT1" >&2
    exit 1
}
echo "PASS: transitions.py rejected --corrupt-flip-p 6"

OUT2="$("$PY" "$DIR/transitions.py" "$CERT" --corrupt-act 0 3 0 2>&1)" && {
    echo "ERROR: transitions.py accepted --corrupt-act 0 3 0" >&2
    exit 1
} || true
echo "$OUT2" | grep -qi "commut\|fail" || {
    echo "ERROR: unexpected diagnostic for transitions.py --corrupt-act 0 3 0: $OUT2" >&2
    exit 1
}
echo "PASS: transitions.py rejected --corrupt-act 0 3 0"

echo "=== Checker 2: box_check.cpp (compile + positive) ==="
TMPBIN="$(mktemp "${TMPDIR:-/tmp}/box_check_2085.XXXXXX")"
trap 'rm -f "$TMPBIN"' EXIT
g++ -O3 -std=c++17 "$DIR/box_check.cpp" -o "$TMPBIN"
"$TMPBIN"

echo "=== Checker 2: planted corruptions (must reject with intended diagnostics) ==="
OUT3="$("$TMPBIN" --corrupt-flip-p 6 2>&1)" && {
    echo "ERROR: box_check accepted --corrupt-flip-p 6" >&2
    exit 1
} || true
echo "$OUT3" | grep -qi "recursion\|mismatch\|fail" || {
    echo "ERROR: unexpected diagnostic for box_check --corrupt-flip-p 6: $OUT3" >&2
    exit 1
}
echo "PASS: box_check rejected --corrupt-flip-p 6"

OUT4="$("$TMPBIN" --corrupt-act 0 3 0 2>&1)" && {
    echo "ERROR: box_check accepted --corrupt-act 0 3 0" >&2
    exit 1
} || true
echo "$OUT4" | grep -qi "commut\|fail" || {
    echo "ERROR: unexpected diagnostic for box_check --corrupt-act 0 3 0: $OUT4" >&2
    exit 1
}
echo "PASS: box_check rejected --corrupt-act 0 3 0"

echo "ALL CHECKER TESTS PASSED"
