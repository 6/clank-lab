"""Apply the frozen criteria to the deposited counts or print the chromosome results."""
import argparse
import csv
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
from statistics import median

getcontext().prec = 50
SAMPLES = ("cch130", "cch135", "cch146", "cch176", "cch131")
CHROMS = range(1, 23)
Q = Fraction


def read_windows(path):
    counts = {s: {q: [0] * 23 for q in (30, 40)} for s in SAMPLES}
    arms = {s: [0] * 6 for s in SAMPLES}
    last = defaultdict(int)
    with path.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            c, a, b = (int(row[k]) for k in ("chrom", "start", "end"))
            if c not in CHROMS or a != last[c] or not a < b <= a + 1_000_000:
                raise ValueError("invalid or nonconsecutive window")
            last[c] = b
            for s in SAMPLES:
                v, w = (int(row[f"{s}_q{q}"]) for q in (30, 40))
                if not 0 <= w <= v:
                    raise ValueError("invalid nested MAPQ counts")
                counts[s][30][c] += v
                counts[s][40][c] += w
                if c == 21 and 15_000_000 <= a < 45_000_000:
                    arms[s][(a - 15_000_000) // 5_000_000] += v
    if set(last) != set(CHROMS):
        raise ValueError("missing autosome")
    return counts, arms


def read_panel(path):
    totals, calls = {s: {} for s in SAMPLES}, {s: {} for s in SAMPLES}
    with path.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            s, c = row["sample"], int(row["chrom"])
            n, k = int(row["sites"]), int(row["called"])
            if c in totals[s] or not 0 <= k < n or sum(int(row[f"code{i}"]) for i in range(3)) != k:
                raise ValueError("invalid or duplicate panel row")
            totals[s][c], calls[s][c] = n, k
    if any(set(totals[s]) != set(CHROMS) or totals[s] != totals[SAMPLES[0]] for s in SAMPLES):
        raise ValueError("inconsistent panel positions")
    return totals, calls


def depth(called, sites):
    return -(1 - Decimal(called) / Decimal(sites)).ln()


def panel_ratio(s, c, totals, calls):
    n, k = totals[s][c], calls[s][c]
    return depth(k, n) / depth(sum(calls[s].values()) - k, sum(totals[s].values()) - n)


def evaluate(results, subject, details=False):
    counts, arms = read_windows(results / "bam-windows.tsv")
    totals, calls = read_panel(results / "aadr.tsv")
    controls = [s for s in SAMPLES[1:] if s != subject]
    autos = {s: {q: sum(v) for q, v in counts[s].items()} for s in SAMPLES}

    def odds(s, q, c):
        n = counts[s][q][c]
        return Q(n, autos[s][q] - n)

    ratios = {}
    if details:
        print("sample\tchrom\tq30_reads\tq30_autosomal\tq30_share\tq30_ratio\tq40_ratio"
              "\taadr_calls\taadr_sites\taadr_ratio")
    for c in CHROMS:
        read_ratio = odds(subject, 30, c) / median(odds(s, 30, c) for s in controls)
        q40 = "NA"
        if all(autos[s][40] > counts[s][40][c] for s in [subject, *controls]):
            baseline = median(odds(s, 40, c) for s in controls)
            if baseline:
                q40 = f"{float(odds(subject, 40, c) / baseline):.6f}"
        dr = panel_ratio(subject, c, totals, calls) / median(panel_ratio(s, c, totals, calls) for s in controls)
        ratios[c] = (read_ratio, dr)
        if details:
            n = counts[subject][30][c]
            print(f"{subject}\t{c}\t{n}\t{autos[subject][30]}\t{n/autos[subject][30]:.8f}"
                  f"\t{float(read_ratio):.6f}\t{q40}\t{calls[subject][c]}"
                  f"\t{totals[subject][c]}\t{dr:.6f}")

    def arm_share(s, i):
        return Q(arms[s][i], autos[s][30] - counts[s][30][21])

    arm = [arm_share(subject, i) / median(arm_share(s, i) for s in controls) for i in range(6)]
    r, d = ratios[21]
    others = [ratios[c][0] for c in CHROMS if c != 21]
    bars = {
        "BAM minimum-count": min(counts[s][30][21] for s in SAMPLES) >= 5000,
        "BAM chr21 ratio": Q("1.30") <= r <= Q("1.70"),
        "BAM chr21 lead": r - max(others) >= Q("0.15"),
        "BAM other autosomes": min(others) >= Q("0.80") and max(others) <= Q("1.20"),
        "AADR minimum-count": min(calls[s][21] for s in SAMPLES) >= 500,
        "AADR chr21 ratio": d >= Decimal("1.25"),
        "chr21q localization": sum(x > Q("1.20") for x in arm) >= 5,
    }
    return r, d, arm, bars


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("results", type=Path)
    p.add_argument("subject", choices=SAMPLES)
    p.add_argument("--table", action="store_true")
    p.add_argument("--expect-sham", action="store_true")
    args = p.parse_args()
    r, d, arm, bars = evaluate(args.results, args.subject, args.table)
    if not args.table:
        failures = [k for k, passed in bars.items() if not passed]
        print(f"{args.subject} BAM={float(r):.6f} AADR={d:.6f} chr21q=" +
              ",".join(f"{float(x):.6f}" for x in arm))
        if args.expect_sham:
            valid = (args.subject == "cch135" and Q("0.85") <= r <= Q("1.15")
                     and Decimal("0.80") <= d <= Decimal("1.20")
                     and bars["BAM minimum-count"] and bars["AADR minimum-count"] and bool(failures))
            print("held-out negative control " + ("passed" if valid else "failed"))
            raise SystemExit(0 if valid else 1)
        print("trisomy call " + ("failed: " + ", ".join(failures) if failures else "passed"))
        raise SystemExit(1 if failures else 0)
