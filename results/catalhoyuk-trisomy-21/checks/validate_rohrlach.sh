#!/usr/bin/env bash
# Usage: bash validate_rohrlach.sh SCRATCH-DIRECTORY
# Checks the Python port in rohrlach_model.py against Rohrlach et al.'s released
# read counts and Figure 1 source table (MIT License). Needs curl and Python 3.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1" && cd "$1"
base=https://raw.githubusercontent.com/BenRohrlach/TrisomyAncientDNAStudy/6e48e126e9f96feabd9c5c82b92edcbdecfee22c
curl -fsSL "$base/Rohrlach_chrCount.tsv" -o chrcount.tsv
curl -fsSL "$base/Rohrlach_Figure1.tsv" -o figure1.tsv
sha256sum -c <<'SUMS'
8b638a029ec41d7fdeb4beae39d42c0ffdca37d019a15fdecd055df37b279d08  chrcount.tsv
4706b4623711f9b3a8d74082a99f6882b98ce1de4711ac5e042688be31817715  figure1.tsv
SUMS
python3 "$here/rohrlach_model.py" --validate chrcount.tsv figure1.tsv --summary validation.tsv
# The summary holds the values the paper quotes; paper_numbers.py reads the recorded copy.
cmp validation.tsv "$here/../data/rohrlach-validation.tsv"
