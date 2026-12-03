"""Chromosome 21 read shares across the project's merged BAMs, from their index files.

--counts FILEREPORT BAIDIR: read the mapped-read count of each reference from the
  pseudo-bin (37450) of every downloaded index RUN.bai and print one row per BAM.
--table COUNTS: for each BAM with at least 200,000 mapped autosomal reads (one per
  individual, the largest), divide its share of autosomal reads on each autosome by
  the median share among the other included individuals.
Index counts include every mapped read, whatever its mapping quality.
"""
import argparse
import csv
import re
import struct
import sys
from pathlib import Path
from statistics import median

MERGED = re.compile(r"/([a-z]+[0-9]+[a-z]?)(\.SG)?_merged[._][0-9]+\.hs37d5\.cons[^/]*\.bam\.bai$")
MINIMUM = 200_000
CHROMS = range(1, 23)


def mapped_per_reference(path):
    b = path.read_bytes()
    if b[:4] != b"BAI\x01":
        raise ValueError(f"{path} is not a BAM index")
    (nref,), o, out = struct.unpack_from("<i", b, 4), 8, []
    for _ in range(nref):
        (nbin,), mapped = struct.unpack_from("<i", b, o), 0
        o += 4
        for _ in range(nbin):
            binid, nchunk = struct.unpack_from("<Ii", b, o)
            o += 8
            if binid == 37450:
                _, _, mapped, _ = struct.unpack_from("<QQQQ", b, o)
            o += 16 * nchunk
        (nintv,) = struct.unpack_from("<i", b, o)
        o += 4 + 8 * nintv
        out.append(mapped)
    return out


def counts(report, directory):
    w = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    w.writerow(["run", "sample", *(f"chr{c}" for c in CHROMS)])
    with open(report) as f:
        rows = sorted(csv.DictReader(f, delimiter="\t"), key=lambda r: r["run_accession"])
    for row in rows:
        for url in row["submitted_ftp"].split(";"):
            m = MERGED.search(url)
            if m:
                # hs37d5 order: references 1-22 come first.
                c = mapped_per_reference(Path(directory) / f"{row['run_accession']}.bai")
                w.writerow([row["run_accession"], m.group(1), *c[:22]])


def ratios(path):
    """(chr21 ratio, sample, run, autosomal reads, chr21 reads, other min, other max), unrounded."""
    best = {}
    with open(path) as f:
        for row in csv.DictReader(f, delimiter="\t"):
            n = [int(row[f"chr{c}"]) for c in CHROMS]
            if sum(n) >= MINIMUM and sum(n) > best.get(row["sample"], (0,))[0]:
                best[row["sample"]] = (sum(n), row["run"], n)
    shares = {s: [x / a for x in n] for s, (a, _, n) in best.items()}
    out = []
    for s, (a, run, n) in best.items():
        ratio = [shares[s][i] / median(shares[t][i] for t in shares if t != s) for i in range(22)]
        others = [r for i, r in enumerate(ratio) if i != 20]
        out.append((ratio[20], s, run, a, n[20], min(others), max(others)))
    return sorted(out, reverse=True)


def table(path):
    out = ratios(path)
    print("sample\trun\tautosomal_reads\tchr21_reads\tchr21_ratio\tother_min\tother_max")
    for r21, s, run, a, n21, lo, hi in out:
        print(f"{s}\t{run}\t{a}\t{n21}\t{r21:.4f}\t{lo:.4f}\t{hi:.4f}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--counts", nargs=2, metavar=("FILEREPORT", "BAIDIR"))
    g.add_argument("--table", metavar="COUNTS")
    a = p.parse_args()
    counts(*a.counts) if a.counts else table(a.table)
