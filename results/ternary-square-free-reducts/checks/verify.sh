#!/bin/sh
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT HUP INT TERM
c++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic "$here/enumerate.cc" -o "$work/enumerate"

control=$(printf '012101212\n' | "$work/enumerate")
test "$control" = '4 2
012
0121012'

test "$(wc -c < "$here/witness.txt")" -eq 847
"$work/enumerate" < "$here/witness.txt" > "$work/witness"
test "$(head -n 1 "$work/witness")" = '1280 80'
test "$(wc -l < "$work/witness")" -eq 81
printf '%s\n' 'The 846-letter witness has 1,280 reachable words and 80 terminal reducts.'
