"""Enclose the normalized panel-depth statistic with rational arithmetic."""
import csv
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from statistics import median


def depth_bounds(called, sites):
    if not 0 < called < sites:
        raise ValueError("expected a nonzero, unsaturated call fraction")
    x = Fraction(called, sites)
    terms = 16
    lower = sum(x**k / k for k in range(1, terms + 1))
    # -ln(1-x) is a positive series. Bound the tail by a geometric series.
    upper = lower + x**(terms + 1) / ((terms + 1) * (1 - x))
    return lower, upper


def quotient(numerator, denominator):
    return numerator[0] / denominator[1], numerator[1] / denominator[0]


def main(path):
    sums = defaultdict(lambda: [[0, 0], [0, 0]])
    seen = defaultdict(set)
    with path.open() as src:
        for row in csv.DictReader(src, delimiter="\t"):
            sample, chrom = row["sample"], int(row["chrom"])
            if chrom in seen[sample] or not 1 <= chrom <= 22:
                raise ValueError("invalid panel chromosome")
            seen[sample].add(chrom)
            pair = sums[sample][0 if chrom == 21 else 1]
            pair[0] += int(row["called"])
            pair[1] += int(row["sites"])
    controls = ("cch135", "cch146", "cch176", "cch131")
    if set(sums) != {"cch130", *controls} or any(len(x) != 22 for x in seen.values()):
        raise ValueError("incomplete panel certificate")
    ratios = {s: quotient(depth_bounds(*c21), depth_bounds(*rest))
              for s, (c21, rest) in sums.items()}
    print("sample\tlower_bound\tupper_bound")
    for s in ("cch130", "cch135"):
        refs = [ratios[c] for c in controls if c != s]
        baseline = median(r[0] for r in refs), median(r[1] for r in refs)
        low, high = quotient(ratios[s], baseline)
        if s == "cch130" and low < Fraction("1.25"):
            raise ValueError("case panel gate not certified")
        if s == "cch135" and not Fraction("0.80") <= low <= high <= Fraction("1.20"):
            raise ValueError("sham panel gate not certified")
        # Round outward to eight decimal places for the printed enclosure.
        scale = 10**8
        lo = low * scale // 1
        hi = -(-high * scale // 1)
        def endpoint(k):
            return f"{k // scale}.{k % scale:08d}"
        print(s, endpoint(lo), endpoint(hi), sep="\t")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
