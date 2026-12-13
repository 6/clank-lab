#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -O2 check.cc -o "$tmp/check"
sed 's/^tail 0 01/tail 0 00/' ../data/codes.txt >"$tmp/bad"
sed '1d' ../data/routes.txt >"$tmp/gap"
sed '$d' ../data/routes.txt >"$tmp/short"
# Swap the two end lengths on the first line, preserving the residue.
sed '1s/32 2$/2 32/' ../data/routes.txt >"$tmp/swap"

check() {
    case "$engine" in
        python) python3 -I check.py "$@" ;;
        cpp) "$tmp/check" "$@" ;;
    esac
}

reject() {
    if check "$2" "$3" >"$tmp/reason" 2>&1; then
        echo "accepted corruption $1"; exit 1
    else
        status=$?
    fi
    test "$status" -eq 1
    grep -Fxq "$1" "$tmp/reason" || { cat "$tmp/reason"; exit 1; }
    echo "$engine rejected $1 exit=$status"
}

for engine in cpp python; do
    result=$(check ../data/codes.txt ../data/routes.txt)
    echo "$engine $result"
    test "$result" = 'base=145 residues=1421 short=1708 rows=24 missing=7 leaves=18,30,60,264,42,78,108'
    reject square "$tmp/bad" ../data/routes.txt
    reject residues ../data/codes.txt "$tmp/gap"
    reject lengths ../data/codes.txt "$tmp/short"
    reject deletion ../data/codes.txt "$tmp/swap"
done
