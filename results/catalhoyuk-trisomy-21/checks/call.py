"""Apply the fixed trisomy criteria to one individual of the batch, from exact counts.

usage: python3 call.py BATCH_WINDOWS AADR_TABLE SAMPLE [--expect-fail]
The criteria are those the independent analyst fixed for the cch130 confirmation:
at least 5,000 chromosome 21 reads; R21 between 1.30 and 1.70; R21 at least 0.15
above every other autosome; every other autosome within [0.80, 1.20]; at least five
of the six 5-Mb intervals of 21q above 1.20; at least 500 AADR chromosome 21 calls
and an AADR ratio of at least 1.25. Every gate is evaluated on unrounded ratios
(batch_table.measures). The output also says whether the read-count gates alone
pass and whether the AADR gates could be evaluated (at least 500 calls).
"""
import sys
from decimal import Decimal
from fractions import Fraction as Q

from batch_table import measures


def gates(m):
    r = m["R"]
    r21 = r[21]
    others = [v for c, v in r.items() if c != 21]
    bam = {
        "chr21 reads": m["chr21"] >= 5000,
        "R21 range": Q(130, 100) <= r21 <= Q(170, 100),
        "R21 lead": r21 - max(others) >= Q(15, 100),
        "other autosomes": min(others) >= Q(80, 100) and max(others) <= Q(120, 100),
        "21q intervals": sum(x > Q(120, 100) for x in m["arms"]) >= 5,
    }
    aadr = {
        "AADR calls": m["aadr_calls"] is not None and m["aadr_calls"] >= 500,
        "AADR ratio": m["aadr"] is not None and m["aadr"] >= Decimal("1.25"),
    }
    return bam, aadr


def main(windows, aadr, sample, expect_fail):
    bam, panel = gates(measures(windows, aadr)[sample])
    failed = [k for k, ok in {**bam, **panel}.items() if not ok]
    reads = "pass" if all(bam.values()) else "fail"
    evaluable = "yes" if panel["AADR calls"] else "no"
    print(f"{sample}: " + ("trisomy call passed" if not failed else "trisomy call failed: " + ", ".join(failed))
          + f" | read-count gates {reads} | AADR evaluable {evaluable}")
    raise SystemExit(0 if bool(failed) == expect_fail else 1)


if __name__ == "__main__":
    main(*sys.argv[1:4], "--expect-fail" in sys.argv)
