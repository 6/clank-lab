#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
sha256sum dual.json check.py audit.py splice.py replay.sh verify.sh
log=$(mktemp)
trap 'rm -f "$log"' EXIT
if (python3 splice.py && sh replay.sh) > "$log"; then
    cat "$log"
    sha256sum < "$log"
else
    cat "$log" >&2
    exit 1
fi
if [ "${1:-}" = --referee ]; then
    work=$(mktemp -d)
    trap 'rm -rf "$work"; rm -f "$log"' EXIT
    sha256sum enum.c orbits.py e2e.py
    cc -std=c11 -O2 -Wall -Wextra -o "$work/count" enum.c
    n=$("$work/count")
    python3 -I check.py dual.json "$work/views"
    python3 -I orbits.py "$work/views" "$n"
    python3 -I e2e.py dual.json
fi
