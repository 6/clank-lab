#!/usr/bin/env bash
# Usage: bash reproduce_reference.sh SCRATCH-DIRECTORY
# Run after reproduce.sh and reproduce_identity.sh in the same directory, which leave the
# verified alignments cch130.bam, cch131.bam, cch135.bam, cch146.bam, cch176.bam and
# cch158.bam and results/bam-windows.tsv there. Downloads the UCSC hg19 sequence (816 MB)
# and the CRG 50-mer alignability track of Derrien, Ribeca and colleagues (740 MB), checks
# them against the SHA-256 values recorded when the bundle's tables were made, and rebuilds
# data/damage-counts.tsv, data/damage-counts-cch158.tsv and data/reference.tsv.
# Needs curl, GNU coreutils and Python with pysam, py2bit 1.0.2, pyBigWig 0.3.30 and numpy.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
data="$here/../data"
cd "$1"
ucsc=https://hgdownload.soe.ucsc.edu/goldenPath/hg19
[[ -s hg19.2bit ]] || curl -fsSL --retry 3 "$ucsc/bigZips/hg19.2bit" -o hg19.2bit
[[ -s align50.bw ]] || curl -fsSL --retry 3 "$ucsc/encodeDCC/wgEncodeMapability/wgEncodeCrgMapabilityAlign50mer.bigWig" -o align50.bw
sha256sum -c --quiet <<'SUMS'
797bdb4391cbe23bd30268d41d0d86676fd7b36b7f8e76797b1882d585766fa3  hg19.2bit
0fcf96130aaae6dfdb319c62f7c6b67614b54967774bacc57b36af4a103e8253  align50.bw
SUMS
mkdir -p results
# damage_counts.py writes to standard output and labels each row with the BAM's file name
# (cch130.bam gives cch130); the five individuals' rows share one header.
for sample in cch130 cch135 cch146 cch176 cch131; do
    python "$here/damage_counts.py" "$sample.bam" hg19.2bit
done | awk 'NR == 1 || $1 != "sample"' > results/damage-counts.tsv
python "$here/damage_counts.py" cch158.bam hg19.2bit > results/damage-counts-cch158.tsv
python "$here/reference_windows.py" results/bam-windows.tsv hg19.2bit align50.bw > results/reference.tsv
for item in damage-counts.tsv damage-counts-cch158.tsv reference.tsv; do
    cmp "results/$item" "$data/$item"
done
echo "damage counts and reference composition reproduced"
