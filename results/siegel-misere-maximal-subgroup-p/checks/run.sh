#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 - "$tmp/bad.json" <<'PY'
import json,sys
from pathlib import Path
d=json.loads(Path("certificate.json").read_text())
# Label 48, the class of two Xs, is an N-position. Change just its outcome.
d["p"].append(48)
Path(sys.argv[1]).write_text(json.dumps(d))
PY
for check in transitions boxes; do
    python3 "$check.py" certificate.json
    if python3 "$check.py" "$tmp/bad.json" > "$tmp/log" 2>&1; then
        echo "$check accepted the flipped outcome" >&2
        exit 1
    else
        status=$?
    fi
    grep -E 'AssertionError: (misère|outcome) recursion failed' "$tmp/log"
    echo "$check rejected flipped outcome with exit $status"
done
