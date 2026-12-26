#!/bin/sh
# Exact check of the finite sets in Table 1, then one control where such circles exist.
# Fails unless each of the three sets is in general position and every cut with n1 points of B1 has
# more than n2 points of B2, and unless the control has cuts with exactly n1 and n2.
set -e
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -fopenmp check_sets.cpp -o "$tmp/check_sets"
t=${1:-2}
{
"$tmp/check_sets" 20 10 3 "$t" .002:19:0 .35:0:30 1:41:0
"$tmp/check_sets" 60 30 4 "$t" .3859:59:0 1:0:120 1.2791:181:0
"$tmp/check_sets" 80 60 5 "$t" .6659:79:0 1:0:300 1.0516:179:0 1.0852:106:0 1.4802:20:0 2.1079:16:0
echo "Control, some circles expected:"
"$tmp/check_sets" 40 20 4 "$t" .4606:39:0 1:0:80 1.1901:87:0 1.3065:22:0 2.0921:12:0
} | tee "$tmp/out"
awk -f accept.awk "$tmp/out"
