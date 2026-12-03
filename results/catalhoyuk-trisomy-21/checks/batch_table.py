"""Chromosome dosage for every individual in the sequencing batch.

usage: python3 batch_table.py BATCH_WINDOWS AADR_TABLE > batch.tsv

BATCH_WINDOWS has one column per individual with the reads of mapping quality at
least 30 in each 1-Mb window (bam_counts.py, joined by join_batch.py); AADR_TABLE is
aadr_counts.py output for the same individuals. Each individual is compared with
two references: the four comparison individuals of the fixed test (cch135, cch146,
cch176, cch131; a member of that set is compared with the other three), and the
median of all other individuals in the file. Ratios are odds ratios, as in assess.py.
"""
import csv
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from statistics import median

getcontext().prec = 50
FIXED = ("cch135", "cch146", "cch176", "cch131")
ARMS = [(15 + 5 * i) * 1_000_000 for i in range(6)]


def windows(path):
    out = {}
    with open(path) as f:
        rows = csv.DictReader(f, delimiter="\t")
        names = rows.fieldnames[3:]
        out = {s: ([0] * 23, [0] * 6) for s in names}
        for r in rows:
            c, a = int(r["chrom"]), int(r["start"])
            if not 1 <= c <= 22:
                continue
            for s in names:
                v = int(r[s])
                out[s][0][c] += v
                if c == 21 and ARMS[0] <= a < ARMS[-1] + 5_000_000:
                    out[s][1][(a - ARMS[0]) // 5_000_000] += v
    return out


def panel(path):
    sites, called = {}, {}
    with open(path) as f:
        for r in csv.DictReader(f, delimiter="\t"):
            s, c = r["sample"], int(r["chrom"])
            sites.setdefault(s, [0] * 23)[c] = int(r["sites"])
            called.setdefault(s, [0] * 23)[c] = int(r["called"])
    return sites, called


def depth(k, n):
    return -(1 - Decimal(k) / Decimal(n)).ln()


def measures(path, aadr):
    """Exact (unrounded) values for every individual: Fractions for read ratios, Decimals for AADR."""
    reads = windows(path)
    sites, called = panel(aadr)

    def odds(s, c):
        n = reads[s][0][c]
        return Q(n, sum(reads[s][0]) - n)

    def arm(s, i):
        return Q(reads[s][1][i], sum(reads[s][0]) - reads[s][0][21])

    def pdose(s, c):
        n, k = sites[s], called[s]
        return depth(k[c], n[c]) / depth(sum(k) - k[c], sum(n) - n[c])

    out = {}
    for s in sorted(reads):
        ref = [t for t in FIXED if t != s]
        batch = [t for t in reads if t != s]
        m = {"autosomal": sum(reads[s][0]), "chr21": reads[s][0][21], "reads": reads[s][0],
             "R": {c: odds(s, c) / median(odds(t, c) for t in ref) for c in range(1, 23)},
             "R21_batch": odds(s, 21) / median(odds(t, 21) for t in batch),
             "arms": [arm(s, i) / median(arm(t, i) for t in ref) for i in range(6)],
             "aadr_calls": None, "aadr": None}
        if s in sites and all(t in sites for t in ref):
            m["aadr_calls"] = called[s][21]
            m["aadr"] = pdose(s, 21) / median(pdose(t, 21) for t in ref)
        out[s] = m
    return out


def main(path, aadr):
    cols = ["sample", "autosomal_q30", "chr21_q30", "R21_fixed", "R21_batch", "other_min_fixed",
            "other_max_fixed", "R13", "R14", "R15", "R22", "chr21q_intervals_fixed", "aadr_chr21_calls",
            "aadr_R21_fixed"]
    print("\t".join(cols))
    for s, m in measures(path, aadr).items():
        r = m["R"]
        others = [float(v) for c, v in r.items() if c != 21]
        arms = ",".join(f"{float(v):.3f}" for v in m["arms"])
        a = "NA" if m["aadr"] is None else f"{m['aadr']:.4f}"
        k = "NA" if m["aadr_calls"] is None else str(m["aadr_calls"])
        print(f"{s}\t{m['autosomal']}\t{m['chr21']}\t{float(r[21]):.4f}\t{float(m['R21_batch']):.4f}"
              f"\t{min(others):.4f}\t{max(others):.4f}\t{float(r[13]):.4f}\t{float(r[14]):.4f}"
              f"\t{float(r[15]):.4f}\t{float(r[22]):.4f}\t{arms}\t{k}\t{a}")


if __name__ == "__main__":
    main(*sys.argv[1:])
