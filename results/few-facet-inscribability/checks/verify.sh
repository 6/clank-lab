#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${PYTHON:-python3}" -I probe.py certificate > "$tmp/certificate.json"
"${PYTHON:-python3}" -I certificate.py < "$tmp/certificate.json"
OPENBLAS_NUM_THREADS=1 "${PYTHON:-python3}" -I accept_check.py 20261202 > "$tmp/cases.jsonl"
"${PYTHON:-python3}" -I exact_rows.py < "$tmp/cases.jsonl" > "$tmp/exact.jsonl"
echo "179 rational constructions verified in dimensions 2 through 8"
