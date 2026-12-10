#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
c++ -O2 -std=c++17 check.cpp -o "$build/check"
"$build/check" --self-test
"$build/check" ../data/invariant.txt
python3 check.py ../data/invariant.txt

sh check-six.sh

python3 thresholds.py
