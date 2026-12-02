#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B check-cubic-controls.py
for mutation in moment singular indefinite; do
    status=0
    python3 -B check-cubic-controls.py --mutate "$mutation" > "$tmp/rejected" || status=$?
    test "$status" -eq 1
    case "$mutation" in
        moment) grep -q '^First mismatched moment' "$tmp/rejected" ;;
        *) grep -q '^First failed minor' "$tmp/rejected" ;;
    esac
done
python3 -B exact-controls.py
python3 -B dimension-controls.py
${CXX:-c++} -O2 -std=c++17 raw-moment-rank.cpp -o "$tmp/rank"
python3 -B raw-moment-jacobian.py "$tmp/primary"
"$tmp/rank" "$tmp/primary" raw-moment-minor-1009.txt
python3 -B raw-moment-jacobian.py --duplicate "$tmp/duplicate"
status=0
"$tmp/rank" "$tmp/duplicate" raw-moment-minor-1009.txt > "$tmp/rejected" || status=$?
test "$status" -eq 1
grep -q '^size 437 expected 861 actual 0$' "$tmp/rejected"
echo 'All exact checks passed.'
