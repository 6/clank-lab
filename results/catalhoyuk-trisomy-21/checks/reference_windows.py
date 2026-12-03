"""Describe hg19 reference composition and exact ENCODE 50-mer mappability per BAM window."""
import argparse
import csv
import sys

import py2bit
import pyBigWig


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("windows", "twobit", "align50"):
        ap.add_argument(name)
    args = ap.parse_args()
    seq = py2bit.open(args.twobit)
    bw = pyBigWig.open(args.align50)
    sizes = seq.chroms()
    w = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    w.writerow(("chrom", "start", "end", "acgt", "gc", "map_covered_fraction", "map_mean"))
    with open(args.windows) as f:
        for r in csv.DictReader(f, delimiter="\t"):
            c, start, end = r["chrom"], int(r["start"]), int(r["end"])
            name = "chr" + c
            if end > sizes[name] or sizes[name] != bw.chroms(name):
                raise ValueError("reference lengths disagree")
            bases = seq.bases(name, start, end, fraction=False)
            covered = bw.stats(name, start, end, type="coverage", exact=True)[0] or 0
            mean = bw.stats(name, start, end, type="mean", exact=True)[0] or 0
            w.writerow((c, start, end, sum(bases.values()), bases["G"] + bases["C"],
                        f"{covered:.8f}", f"{mean:.8f}"))
    seq.close()
    bw.close()


if __name__ == "__main__":
    main()
