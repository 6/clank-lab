#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"

python=${PYTHON:-python3}
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT

(
    cd checks
    "$python" check_bruteforce.py cert.json
    "${CXX:-c++}" -O2 -std=c++17 -Wall -Wextra check_cpp.cpp -o "$temp/check_cpp"
    "$temp/check_cpp" cert.json
    "$python" test_corruptions.py "$temp/check_cpp"
)
(
    cd lean
    lake build
)
