#!/bin/sh
set -eu
case "$#:${1-}" in
    0:) check_lean=no ;;
    1:--lean) check_lean=yes ;;
    *) echo "Usage: sh checks/verify.sh [--lean]" >&2; exit 2 ;;
esac
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
c++ -std=c++17 -O2 -Wall -Wextra -pedantic checks/check_columns.cpp -o "$work/columns"
python3 -I checks/check_filling.py data/filling.txt
"$work/columns" data/filling.txt

# Both implementations must diagnose an incorrect, syntactically valid coefficient.
sed '1s/ 1$/ 2/' data/filling.txt > "$work/changed.txt"
if cmp -s data/filling.txt "$work/changed.txt"; then
    echo "Failed to change the first coefficient" >&2
    exit 1
fi
expect_rejection() {
    if "$@" > "$work/rejection.log" 2>&1; then
        echo "Incorrect coefficient was accepted" >&2
        exit 1
    else
        status=$?
    fi
    if [ "$status" -ne 1 ] || ! grep -Fq 'boundary differs from 3z modulo 9' "$work/rejection.log"; then
        cat "$work/rejection.log" >&2
        exit 1
    fi
}
expect_rejection python3 -I checks/check_filling.py "$work/changed.txt"
expect_rejection "$work/columns" "$work/changed.txt"
echo 'PASS both checkers rejected the changed coefficient'

if [ "$check_lean" = yes ]; then
    cd checks
    case "$(lean --version)" in
        'Lean (version 4.34.0,'*) ;;
        *) echo 'The algebraic outline uses Lean 4.34.0.' >&2; exit 1 ;;
    esac
    lean -o "$work/Bridge.olean" Bridge.lean
    prefix=$(lean --print-prefix)
    LEAN_PATH="$work" "$prefix/bin/leanchecker" Bridge
fi
