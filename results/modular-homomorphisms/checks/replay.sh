#!/bin/sh
set -eu
base=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
if [ -n "${MATHLIB_DIR:-}" ]; then
    python3 -B "$base/lean/replay.py" "$MATHLIB_DIR" "$work"
else
    git clone --quiet --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git "$work/mathlib"
    python3 -B "$base/lean/replay.py" "$work/mathlib" "$work" --fresh
fi
python3 -B "$base/checks/final_classifier_controls.py"
