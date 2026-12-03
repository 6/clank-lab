#!/usr/bin/env bash
# Usage: bash reproduce_identity.sh SCRATCH-DIRECTORY
# Rebuilds data/library-discordance.tsv and data/library-clusters.tsv, the comparison of the
# cch130 and cch158 libraries, from the public files: both merged alignments (about 650 MB,
# each checked against the MD5 its depositors recorded in the European Nucleotide Archive)
# and the AADR v66.p1 position file (checked against the Dataverse MD5). Needs curl, GNU
# coreutils and Python with pysam.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
data="$here/../data"
mkdir -p "$1"
cd "$1"
curl -fsSL --retry 3 -o filereport.tsv "https://www.ebi.ac.uk/ena/portal/api/filereport?accession=PRJEB76443&result=read_run&fields=run_accession,sample_alias,submitted_ftp,submitted_md5,submitted_bytes&format=tsv&limit=0"
python - filereport.tsv "$data/batch-membership.tsv" > identity-bams.tsv <<'PY'
import csv, sys
runs = {r["runs"]: r["sample"] for r in csv.DictReader(open(sys.argv[2]), delimiter="\t")
        if r["sample"] in ("cch130", "cch158")}
for r in csv.DictReader(open(sys.argv[1]), delimiter="\t"):
    if r["run_accession"] in runs:
        for u, m in zip(r["submitted_ftp"].split(";"), r["submitted_md5"].split(";")):
            if u.endswith(".bam"):
                print(runs[r["run_accession"]], u, m, sep="\t")
PY
[[ $(cut -f1 identity-bams.tsv | sort | tr '\n' ' ') == "cch130 cch158 " ]]
while IFS=$'\t' read -r sample url md5; do
    [[ -s $sample.bam ]] || curl -fsSL --retry 4 --retry-all-errors -C - "https://$url" -o "$sample.bam"
    printf '%s  %s.bam\n' "$md5" "$sample" | md5sum -c --quiet
done < identity-bams.tsv
curl -fsSL --retry 3 "https://dataverse.harvard.edu/api/access/datafile/13994514" -o patch.snp
printf '%s\n' '50f66178fc81b8aa087cc4b135317e59  patch.snp' | md5sum -c --quiet
python "$here/library_identity.py" cch130.bam cch158.bam patch.snp results
cmp results/library-discordance.tsv "$data/library-discordance.tsv"
cmp results/library-clusters.tsv "$data/library-clusters.tsv"
echo "library comparison reproduced"
