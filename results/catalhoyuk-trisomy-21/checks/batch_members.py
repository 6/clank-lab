"""List the merged BAMs of the sequencing batch from the ENA project report.

usage: python3 batch_members.py FILEREPORT > batch-membership.tsv
FILEREPORT is the ENA read_run report for PRJEB76443 with the fields run_accession,
sample_alias, submitted_ftp, submitted_md5 and submitted_bytes. For every individual
with a merged consensus BAM the output gives the flow cells named in its submitted
read files and the merge date in the BAM's name. The batch is the individuals with
both H3YGVDSXY and HYLNNDSXX and merge date 200522.
"""
import collections
import csv
import re
import sys

FLOWCELLS = ("HYLNNDSXX", "H3YGVDSXY")
MERGED = re.compile(r"/([a-z]+[0-9]+[a-z]?)(\.SG)?_merged[._]([0-9]+)\.hs37d5\.cons[^/]*\.bam$")
seen, merged = collections.defaultdict(set), {}
with open(sys.argv[1]) as f:
    for r in csv.DictReader(f, delimiter="\t"):
        s = r["sample_alias"].lower()
        for url in r["submitted_ftp"].split(";"):
            seen[s].update(fc for fc in FLOWCELLS if fc in url)
            m = MERGED.search(url)
            if m:
                merged.setdefault(s, []).append((m.group(3), r["run_accession"]))
print("sample\tflowcells\tmerge_dates\truns")
for s in sorted(merged):
    print(s, ",".join(sorted(seen[s])), ",".join(d for d, _ in merged[s]),
          ",".join(run for _, run in merged[s]), sep="\t")
