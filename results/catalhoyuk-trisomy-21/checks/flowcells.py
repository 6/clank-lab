"""Re-evaluate within each flow cell shared by all five samples, using the BAM read names."""
import csv
import sys
from fractions import Fraction
from pathlib import Path
from statistics import median

from assess import SAMPLES


def assemble(directory):
    print("sample\tflowcell\tchrom\tq30")
    for s in SAMPLES:
        with (directory / (s + ".flow.tsv")).open() as f:
            for r in csv.DictReader(f, delimiter="\t"):
                print(s, r["flowcell"], r["chrom"], r["q30"], sep="\t")


def compare(table):
    by_sample = {s: {} for s in SAMPLES}
    with table.open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            row = by_sample[r["sample"]].setdefault(r["flowcell"], {})
            row[int(r["chrom"])] = int(r["q30"])
    print("flowcell\tsample\tq30_chr21\tq30_autosomal\tchr21_ratio")
    for cell in sorted(set.intersection(*(set(x) for x in by_sample.values()))):
        totals = {s: sum(x[cell].values()) for s, x in by_sample.items()}
        chr21 = {s: x[cell][21] for s, x in by_sample.items()}
        r = {s: Fraction(chr21[s], totals[s] - chr21[s]) for s in SAMPLES}
        for s in SAMPLES:
            ratio = r[s] / median(r[k] for k in SAMPLES[1:] if k != s)
            print(f"{cell}\t{s}\t{chr21[s]}\t{totals[s]}\t{float(ratio):.6f}")


if __name__ == "__main__":
    p = Path(sys.argv[1])
    assemble(p) if p.is_dir() else compare(p)
