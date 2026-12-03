"""Join SAMPLE.windows.tsv files from bam_counts.py into one table, one column per individual.

usage: python3 join_batch.py WINDOW_DIR TEMPLATE > batch-windows.tsv
TEMPLATE supplies the window list (bam-windows.tsv); absent windows count zero.
"""
import csv
import sys
from pathlib import Path

files = sorted(Path(sys.argv[1]).glob("*.windows.tsv"))
names = [f.name.split(".")[0] for f in files]
counts = []
for f in files:
    with f.open() as h:
        counts.append({(r["chrom"], r["start"], r["end"]): r["q30"] for r in csv.DictReader(h, delimiter="\t")})
print("chrom\tstart\tend\t" + "\t".join(names))
with open(sys.argv[2]) as h:
    for r in csv.DictReader(h, delimiter="\t"):
        k = (r["chrom"], r["start"], r["end"])
        print("\t".join(k) + "\t" + "\t".join(c.get(k, "0") for c in counts))
