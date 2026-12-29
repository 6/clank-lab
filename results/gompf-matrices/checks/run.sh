#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
tail -n +2 ../data/rays.txt >"$work/missing"
for mod in atlas cover
do
    python3 "$mod.py" ../data/rays.txt >"$work/counts"
    case "$mod" in
        atlas) grep -Fx "Checked 2020 rays, 15578 cells" "$work/counts";;
        cover) grep -Fx "2020 rays cover 15578 bounded triples" "$work/counts";;
    esac
    status=0
    python3 "$mod.py" "$work/missing" >"$work/error" 2>&1 || status=$?
    test "$status" = 1
    grep -E "AssertionError: \('(gap|missing)', 104, 141, 70, 37, 275\)" "$work/error"
    echo "$mod rejected missing ray $status"
done
