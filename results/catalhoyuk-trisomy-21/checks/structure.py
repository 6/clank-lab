"""Is the chromosome 21 gain even along 21q, and are the other acrocentric chromosomes normal?

usage: python3 structure.py BATCH_WINDOWS REFERENCE CASE [CASE ...] > structure.tsv

For each case and each 1-Mb window of chromosome 21 from 14 Mb to the end, the
window's share of the case's other-autosome reads is divided by the median share
among the four comparison individuals of the fixed test. Windows where any of
them has fewer than 50 reads are skipped. A partial gain or loss would show as a
step. The script scans every split of the kept windows into a proximal and a distal
segment, with at least four windows in each. At each split it compares the pooled
ratios with a z statistic, from Poisson counts inflated by the between-control
spread of the window ratios. It reports the largest |z|. It also reports pooled
ratios for the proximal 5 Mb of the long arms of chromosomes 13, 14, 15 and 22,
where the breakpoints of Robertsonian translocations lie, and for each of those
chromosomes as a whole.

Both libraries read GC-rich sequence slightly low, and the distal end of 21q is
GC-rich. So each chromosome 21 window is also given after GC adjustment: its ratio
divided by the median ratio of windows on other autosomes with the same reference
GC content (1-point bins, from REFERENCE, the reference.tsv of reference_windows.py).
The split scan is run on both the raw and the adjusted profiles.
"""
import csv
import math
import sys
from statistics import median, pstdev

FIXED = ("cch135", "cch146", "cch176", "cch131")
# hg19 coordinates: start of the assessable long arm (first 1-Mb window with unique sequence).
QSTART = {13: 19_000_000, 14: 19_000_000, 15: 20_000_000, 21: 14_000_000, 22: 16_000_000}


def load(path):
    with open(path) as f:
        rows = csv.DictReader(f, delimiter="\t")
        names = rows.fieldnames[3:]
        out = {s: ({}, [0] * 23) for s in names}
        for r in rows:
            c, a = int(r["chrom"]), int(r["start"])
            if 1 <= c <= 22:
                for s in names:
                    v = int(r[s])
                    out[s][0][c, a] = v
                    out[s][1][c] += v
    return out


def gc_table(path):
    gc = {}
    with open(path) as f:
        for r in csv.DictReader(f, delimiter="\t"):
            if int(r["acgt"]) >= 900_000:
                gc[int(r["chrom"]), int(r["start"])] = round(100 * int(r["gc"]) / int(r["acgt"]))
    return gc


def window_ratio(data, case, key):
    w, chrom = data[case]
    ctl = [data[t][0].get(key, 0) for t in FIXED if t != case]
    if min(ctl) < 50:
        return None
    ctl_share = [n / (sum(data[t][1]) - data[t][1][21]) for n, t in zip(ctl, [t for t in FIXED if t != case])]
    m = median(ctl_share)
    others = sum(chrom) - chrom[21]
    return w.get(key, 0), m * others, w.get(key, 0) / (m * others), pstdev(s / m for s in ctl_share)


def split_scan(rows):
    extra = median(r[4] for r in rows)  # typical between-control relative spread per window
    best = (0.0, None, None)
    for k in range(4, len(rows) - 3):
        seg = []
        for part in (rows[:k], rows[k:]):
            obs, exp = sum(r[1] for r in part), sum(r[2] for r in part)
            var = obs + (extra * obs) ** 2 / len(part)
            seg.append((obs / exp, math.sqrt(var) / exp))
        z = (seg[0][0] - seg[1][0]) / math.hypot(seg[0][1], seg[1][1])
        if abs(z) > abs(best[0]):
            best = (z, rows[k][0], seg)
    return best


def profile(data, gc, case):
    """The case's 21q windows, raw and GC-adjusted: lists of (start, observed, expected, ratio, spread)."""
    bins = {}
    for key in gc:
        if key[0] != 21:
            r = window_ratio(data, case, key)
            if r:
                bins.setdefault(gc[key], []).append(r[2])
    factor = {b: median(v) for b, v in bins.items() if len(v) >= 5}
    raw, adj = [], []
    for key in sorted(k for k in gc if k[0] == 21 and k[1] >= QSTART[21]):
        r = window_ratio(data, case, key)
        if r is None or gc[key] not in factor:
            continue
        f = factor[gc[key]]
        raw.append((key[1], r[0], r[1], r[2], r[3], gc[key], f))
        adj.append((key[1], r[0], r[1] * f, r[2] / f, r[3], gc[key], f))
    return raw, adj


def partner(data, case, c, lo, hi):
    def share(s):
        ww, ch = data[s]
        n = sum(v for (cc, a), v in ww.items() if cc == c and lo <= a < hi)
        return n / (sum(ch) - n)
    return share(case) / median(share(t) for t in FIXED if t != case)


def main(directory, reference, cases):
    data = load(directory)
    gc = gc_table(reference)
    print("case\tquantity\tvalue")
    for case in cases:
        raw, adj = profile(data, gc, case)
        for r, a in zip(raw, adj):
            print(f"{case}\tchr21 window {r[0] // 1_000_000}-{r[0] // 1_000_000 + 1} Mb (GC {r[5]}%)"
                  f"\t{r[3]:.4f} raw, {a[3]:.4f} GC-adjusted")
        print(f"{case}\tchr21q windows kept\t{len(raw)}")
        for label, rows in (("raw", raw), ("GC-adjusted", adj)):
            z, at, seg = split_scan(rows)
            print(f"{case}\tlargest split |z|, {label}, at {at // 1_000_000} Mb\t{abs(z):.2f} "
                  f"(proximal {seg[0][0]:.3f}, distal {seg[1][0]:.3f})")
            obs, exp = sum(r[1] for r in rows), sum(r[2] for r in rows)
            print(f"{case}\tchr21q pooled, {label}\t{obs / exp:.4f}")
        for c in (13, 14, 15, 22):
            for label, lo, hi in (("proximal 5 Mb of the long arm", QSTART[c], QSTART[c] + 5_000_000),
                                  ("whole chromosome", 0, 10 ** 10)):
                print(f"{case}\tchr{c} {label}\t{partner(data, case, c, lo, hi):.4f}")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], sys.argv[3:])
