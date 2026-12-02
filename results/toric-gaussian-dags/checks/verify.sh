#!/bin/sh
# Run both finite checks from any working directory. Where Singular is not
# on PATH (repository CI), only the Singular-free construction check runs.
set -eu
cd "$(dirname "$0")"
singular=${SINGULAR:-Singular}
if ! command -v "$singular" >/dev/null 2>&1; then
    python3 -I construction.py
    echo "Singular classification not run: $singular is not on PATH, so classification.py did not run here; its recorded output hashes are in README.md (checks/README.md in the public bundle)."
    exit 0
fi
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -I classification.py "$singular" 5 "${ELIM_TIMEOUT:-60}" > "$out/classes"
grep -q '^TOTAL 342 DAG classes, 156 toric;' "$out/classes"
python3 -I construction.py "$out/classes" > "$out/construction"
tail -n 1 "$out/classes"
cat "$out/construction"
