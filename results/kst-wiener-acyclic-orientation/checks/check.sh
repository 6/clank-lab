#!/bin/sh
set -eu

cd "$(dirname "$0")/../lean"
export LC_ALL=C
certificate=LabelsData.lean
python3 -I ../checks/certify.py --certificate "$certificate"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

python3 -I - "$certificate" "$tmp/$certificate" <<'PY'
import sys
from pathlib import Path

source = Path(sys.argv[1]).read_text(encoding="utf-8")
marker = "  | (false, false, false) => #[\n    #[0, 2, 1,"
if source.count(marker) != 1:
    raise SystemExit("expected one corruption point")
Path(sys.argv[2]).write_text(
    source.replace(marker, marker.replace("0, 2, 1", "0, 3, 1")),
    encoding="utf-8",
)
PY

status=0
python3 -I ../checks/certify.py --certificate "$tmp/$certificate" \
    > "$tmp/python.log" 2>&1 || status=$?
if [ "$status" -ne 1 ] ||
    ! grep -Fxq 'distance certificate differs from independent Floyd–Warshall' "$tmp/python.log"; then
    cat "$tmp/python.log"
    exit 1
fi
printf '%s\n' 'Floyd–Warshall rejected the corrupted distance.'

lake env lean --root="$tmp" -o "$tmp/LabelsData.olean" "$tmp/$certificate"
status=0
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean Values.lean' sh "$tmp" \
    > "$tmp/lean.log" 2>&1 || status=$?
if [ "$status" -ne 1 ] ||
    ! grep -q 'decide.*proved that the proposition' "$tmp/lean.log"; then
    cat "$tmp/lean.log"
    exit 1
fi
printf '%s\n' 'Lean rejected the corrupted distance.'
