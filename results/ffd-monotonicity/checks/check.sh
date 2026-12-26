#!/bin/sh
# Run both programs on the certificate, then the corruption tests.
set -eu
cd "$(dirname "$0")"
python3 -I check_bins.py ../data/witness.txt
python3 -I check_items.py ../data/witness.txt
python3 -I check_corruptions.py
echo "PASS: 3 of 3 checks"
