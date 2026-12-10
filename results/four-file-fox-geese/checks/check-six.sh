#!/bin/sh
# Rebuild one streamed table in temporary storage for both independent readers.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
c++ -std=c++17 -O3 certificate.cpp -o "$tmp/codec"
c++ -std=c++17 -O3 replay.cpp -o "$tmp/physical"
c++ -std=c++17 -O3 rank_gap_verifier.cpp -o "$tmp/stretch"
xz -dc ../data/six-masks.txt.xz > "$tmp/bytes"
"$tmp/codec" < "$tmp/bytes" > "$tmp/table"
"$tmp/physical" < "$tmp/table"
"$tmp/stretch" --cap 6 "$tmp/table"
if [ "${1:-}" = --controls ]; then
    for mode in unsafe missing; do
        case "$mode" in
            unsafe) sed '1s/ 150$/ 151/' "$tmp/table" > "$tmp/bad" ;;
            missing) sed '/^8 0 1 2 3 /d' "$tmp/table" > "$tmp/bad" ;;
        esac
        for checker in physical stretch; do
            case "$checker" in
                physical) set -- "$tmp/physical" ;;
                stretch) set -- "$tmp/stretch" --cap 6 - ;;
            esac
            if "$@" < "$tmp/bad" > "$tmp/err" 2>&1; then
                echo "$checker accepted $mode" >&2
                exit 1
            fi
            case "$mode" in
                unsafe) grep -Ei 'unsafe|survival|closure|witness|assertion failure' "$tmp/err" ;;
                missing) grep -Ei 'missing goal|fails the universal move|has no witness' "$tmp/err" ;;
            esac
            echo "$checker rejected $mode"
        done
    done
fi
