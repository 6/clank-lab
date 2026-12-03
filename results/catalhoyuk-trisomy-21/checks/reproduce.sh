#!/usr/bin/env bash
# Usage: bash reproduce.sh SCRATCH-DIRECTORY. Downloads about 2.1 GB; needs curl, GNU coreutils and Python with pysam.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"
work=$(cd "$1" && pwd)
mkdir -p "$work/results"
cd "$work"
while IFS=$'\t' read -r sample bio run size md5 url fastqs; do
    [[ $sample == sample ]] && continue
    if [[ ! -s $sample.bam ]]; then
        if ! curl -fsSL --retry 2 --retry-all-errors --max-time 100 -C - "$url" -o "$sample.bam.tmp" ||
                [[ $(wc -c < "$sample.bam.tmp") -ne $size ]]; then
            python "$here/resume_bam.py" "$url" "$sample.bam.tmp" "$size"
        fi
        printf '%s  %s.bam.tmp\n' "$md5" "$sample" | md5sum -c
        mv "$sample.bam.tmp" "$sample.bam"
    fi
    test "$(wc -c < "$sample.bam")" -eq "$size"
    printf '%s  %s.bam\n' "$md5" "$sample" | md5sum -c
    python "$here/bam_counts.py" "$sample.bam" "$sample.windows.tsv" "$sample.flow.tsv"
done < "$here/../data/ena-inputs.tsv"
python "$here/join_windows.py" . > results/bam-windows.tsv
python "$here/flowcells.py" . > results/flowcells.tsv
dv=https://dataverse.harvard.edu/api/access/datafile
curl -fsSL --retry 3 "$dv/13994513" -o patch.ind
curl -fsSL --retry 3 "$dv/13994514" -o patch.snp
printf '%s\n' '19a434ac954bcd10dbb8dba1d1188a09  patch.ind' '50f66178fc81b8aa087cc4b135317e59  patch.snp' | md5sum -c
python "$here/aadr_counts.py" "$dv/13994829" patch.ind patch.snp results/aadr.tsv results/aadr-ranges.tsv
for item in flowcells.tsv bam-windows.tsv aadr.tsv aadr-ranges.tsv; do
    cmp "results/$item" "$here/../data/$item"
done
python "$here/assess.py" results cch130
python "$here/assess.py" results cch135 --expect-sham
