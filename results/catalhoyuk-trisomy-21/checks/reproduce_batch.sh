#!/usr/bin/env bash
# Usage: bash reproduce_batch.sh SCRATCH-DIRECTORY
# Rebuilds the batch membership, the project-wide index counts, the batch window
# counts (about 7 GB of BAMs) and the batch AADR rows and their range digests from the
# public archives, and compares each with ../data. Needs curl, GNU coreutils and Python with pysam.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
data="$here/../data"
mkdir -p "$1"
work=$(cd "$1" && pwd)
cd "$work"
curl -fsSL --retry 3 -o filereport.tsv "https://www.ebi.ac.uk/ena/portal/api/filereport?accession=PRJEB76443&result=read_run&fields=run_accession,sample_alias,submitted_ftp,submitted_md5,submitted_bytes&format=tsv&limit=0"
python "$here/batch_members.py" filereport.tsv > batch-membership.tsv
cmp batch-membership.tsv "$data/batch-membership.tsv"
# The counts of individuals that Section 5 of the paper quotes from the file list.
python - filereport.tsv <<'PY'
import collections, csv, sys
flowcells, indexed = collections.defaultdict(set), set()
for r in csv.DictReader(open(sys.argv[1]), delimiter="\t"):
    s = r["sample_alias"].lower()
    for u in r["submitted_ftp"].split(";"):
        flowcells[s].update(fc for fc in ("H3YGVDSXY", "HYLNNDSXX") if fc in u)
        if u.endswith(".bai"):
            indexed.add(s)
both = sum(len(v) == 2 for v in flowcells.values())
if (len(indexed), both) != (384, 30):
    sys.exit(f"file list: {len(indexed)} individuals with indexed alignments, {both} on both flow cells")
PY

# Every merged-BAM index in the project.
mkdir -p bai windows
python - filereport.tsv > index-list.tsv <<'PY'
import csv, sys
for r in csv.DictReader(open(sys.argv[1]), delimiter="\t"):
    for u, m, b in zip(*(r[k].split(";") for k in ("submitted_ftp", "submitted_md5", "submitted_bytes"))):
        if u.endswith(".bam.bai") and "_merged" in u.rsplit("/", 1)[1] and "ARmerged" not in u:
            print(r["run_accession"], u, m, b, r["sample_alias"].lower(), sep="\t")
PY
# Each worker runs in a fresh shell started by xargs, which does not inherit errexit:
# set it in the worker, so that a digest mismatch stops that worker before anything
# else runs, and xargs then exits nonzero, which stops this script.
fetch_index() {
    set -euo pipefail
    [[ -s bai/$1.bai ]] || curl -fsSL --retry 4 --retry-all-errors "https://$2" -o "bai/$1.bai"
    printf '%s  %s\n' "$3" "bai/$1.bai" | md5sum -c --quiet
}
export -f fetch_index
cut -f1-3 index-list.tsv | tr '\t' ' ' | xargs -P 8 -n 3 bash -c 'fetch_index "$@"' _
python "$here/index_shares.py" --counts filereport.tsv bai > index-counts.tsv
cmp index-counts.tsv "$data/index-counts.tsv"

# The batch: every merged BAM with both flow cells and merge date 200522.
awk -F'\t' '$2 == "H3YGVDSXY,HYLNNDSXX" && $3 == "200522" {print $4}' batch-membership.tsv > batch-runs.txt
python - filereport.tsv batch-runs.txt > batch-bams.tsv <<'PY'
import csv, sys
runs = set(open(sys.argv[2]).read().split())
for r in csv.DictReader(open(sys.argv[1]), delimiter="\t"):
    if r["run_accession"] in runs:
        for u, m, b in zip(*(r[k].split(";") for k in ("submitted_ftp", "submitted_md5", "submitted_bytes"))):
            if u.endswith(".bam"):
                print(r["sample_alias"].lower(), u, m, b, sep="\t")
PY
cch135=$(awk -F'\t' '$1 == "cch135"' "$data/ena-inputs.tsv" | cut -f6,5,4 | awk -F'\t' '{sub("https://", "", $3); print "cch135\t" $3 "\t" $2 "\t" $1}')
printf '%s\n' "$cch135" >> batch-bams.tsv
count_bam() {
    set -euo pipefail
    if [[ -s windows/$1.windows.tsv ]]; then return 0; fi
    curl -fsSL --retry 4 --retry-all-errors -C - "https://$2" -o "$1.bam"
    printf '%s  %s\n' "$3" "$1.bam" | md5sum -c --quiet
    python "$HERE/bam_counts.py" "$1.bam" "windows/$1.windows.tsv" "windows/$1.flow"
    rm "$1.bam"
}
export -f count_bam
export HERE=$here
cut -f1-3 batch-bams.tsv | tr '\t' ' ' | xargs -P 8 -n 3 bash -c 'count_bam "$@"' _
[[ $(ls windows/*.windows.tsv | wc -l) -eq $(wc -l < batch-bams.tsv) ]]
python "$here/join_batch.py" windows "$data/bam-windows.tsv" > batch-windows.tsv
cmp batch-windows.tsv "$data/batch-windows.tsv"
# cch158's flow-cell counts, the source of its Table 2 flow-cell rows.
cmp <(awk -F'\t' -v OFS='\t' 'NR == 1 {print "sample", $0; next} {print "cch158", $0}' windows/cch158.flow) "$data/flowcells-cch158.tsv"

# AADR v66.p1 rows for the same individuals.
dv=https://dataverse.harvard.edu/api/access/datafile
curl -fsSL --retry 3 "$dv/13994513" -o patch.ind
curl -fsSL --retry 3 "$dv/13994514" -o patch.snp
printf '%s\n' '19a434ac954bcd10dbb8dba1d1188a09  patch.ind' '50f66178fc81b8aa087cc4b135317e59  patch.snp' | md5sum -c
samples=$(cut -f1 batch-bams.tsv | sort | while read -r s; do grep -qE "^ *$s\.SG " patch.ind && printf '%s,' "$s"; done)
python "$here/aadr_counts.py" "$dv/13994829" patch.ind patch.snp batch-aadr.tsv batch-aadr-ranges.tsv --samples "${samples%,}"
cmp <(sort batch-aadr.tsv) <(sort "$data/batch-aadr.tsv")
# The SHA-256 of every genotype byte range read, against the digests recorded in our run.
cmp <(sort batch-aadr-ranges.tsv) <(sort "$data/batch-aadr-ranges.tsv")
echo "batch inputs reproduced"
