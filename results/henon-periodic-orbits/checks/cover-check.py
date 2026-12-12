#!/usr/bin/env python3
"""Do the parts searched at each period cover every leaf of the certificate?

Usage: cover-check.py OUTDIR LEAVES FIRST LAST
OUTDIR holds the result rows of the two programs for the periods FIRST..LAST:
  P2  p2e-P-W.out             rows "K N period zeros saddles sinks trace_only unproved ..."
  P1  p1e-P-W.out             rows "K N period found saddles sinks unproved ..."
      p1d-parts-P-of-64-*.out rows "K period found saddles sinks unproved ..." (N = 64)
LEAVES is the number L of leaf lines of the certificate. A row K N stands for
the leaf indices i with floor((K-1) L / N) <= i < floor(K L / N)
(README.md, "Rows in ../data").

For every period and each program the script checks, from the rows alone:
  1. no pair K N occurs twice;
  2. the index intervals of the rows, put in order, follow one another with
     no gap and no overlap, from 0 to L (so every leaf, hence every CORE
     leaf, is in exactly one part: the hypothesis of the corollary on parts);
  3. every row is clean: no sink, nothing unproved, no trace-only box, and
     as many saddles as zeros.
It then plants four faults in a copy of the rows of the last period (a row
taken out, a row twice, a part replaced by its first half, a row with one
unproved box) and requires each to be reported.

This script shares no code with the programs that made the rows; it reads no list.
Last line "COVER CHECK PASSED" and exit status 0, or "COVER CHECK FAILED"
and 1.
"""
import glob
import os
import re
import sys


def rows_p2(outdir, p):
    out = []
    for path in sorted(glob.glob(os.path.join(outdir, f"p2e-{p}-[0-9]*.out"))):
        for line in open(path):
            f = line.split()
            if len(f) >= 8 and f[0].isdigit() and f[1].isdigit() and int(f[2]) == p:
                out.append({"K": int(f[0]), "N": int(f[1]), "zeros": int(f[3]), "saddles": int(f[4]),
                            "sinks": int(f[5]), "trace_only": int(f[6]), "unproved": int(f[7])})
    return out


def rows_p1(outdir, p):
    out = []
    for path in sorted(glob.glob(os.path.join(outdir, f"p1e-{p}-[0-9]*.out"))):
        for line in open(path):
            f = line.split()
            if len(f) >= 7 and f[0].isdigit() and f[1].isdigit() and int(f[2]) == p:
                out.append({"K": int(f[0]), "N": int(f[1]), "zeros": int(f[3]), "saddles": int(f[4]),
                            "sinks": int(f[5]), "trace_only": 0, "unproved": int(f[6])})
    if out:
        return out
    for path in sorted(glob.glob(os.path.join(outdir, f"p1d-parts-{p}-of-64-*.out"))):
        for line in open(path):
            f = line.split()
            if len(f) >= 6 and f[0].isdigit() and f[1].isdigit() and int(f[1]) == p:
                out.append({"K": int(f[0]), "N": 64, "zeros": int(f[2]), "saddles": int(f[3]),
                            "sinks": int(f[4]), "trace_only": 0, "unproved": int(f[5])})
    return out


def faults(rows, L):
    """the list of what is wrong with these rows as a cover of 0..L-1 by clean parts (empty: nothing)"""
    bad = []
    seen = set()
    spans = []
    for r in rows:
        K, N = r["K"], r["N"]
        if not 1 <= K <= N:
            bad.append(f"row {K} {N}: K is not in 1..N")
            continue
        if (K, N) in seen:
            bad.append(f"row {K} {N} occurs twice")
        seen.add((K, N))
        lo, hi = (K - 1) * L // N, K * L // N
        if lo < hi:
            spans.append((lo, hi, K, N))
        if r["sinks"] or r["unproved"] or r["trace_only"] or r["saddles"] != r["zeros"]:
            bad.append(f"row {K} {N} is not clean: zeros {r['zeros']} saddles {r['saddles']} sinks {r['sinks']} "
                       f"trace_only {r['trace_only']} unproved {r['unproved']}")
    spans.sort()
    at = 0
    for lo, hi, K, N in spans:
        if lo > at:
            bad.append(f"leaves {at}..{lo - 1} are in no part")
        elif lo < at:
            bad.append(f"leaves {lo}..{min(hi, at) - 1} are in more than one part (row {K} {N})")
        at = max(at, hi)
    if at < L:
        bad.append(f"leaves {at}..{L - 1} are in no part")
    if at > L:
        bad.append(f"a part ends at leaf index {at}, beyond the {L} leaves")
    return bad


def main():
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    outdir, L, first, last = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    ok = True
    total = {"P1": 0, "P2": 0}
    items = {"P1": 0, "P2": 0}
    keep = {}
    print(f"cover of the {L} leaves by the parts searched, periods {first}..{last}")
    for p in range(first, last + 1):
        for name, reader in (("P1", rows_p1), ("P2", rows_p2)):
            rows = reader(outdir, p)
            keep[(name, p)] = rows
            bad = faults(rows, L) if rows else ["no rows"]
            z = sum(r["zeros"] for r in rows)
            total[name] += z
            items[name] += len(rows)
            if bad:
                ok = False
                print(f"  FAIL  period {p} {name}: {len(rows)} rows; " + "; ".join(bad[:5]) + (f"; and {len(bad) - 5} more" if len(bad) > 5 else ""))
            else:
                singles = sum(1 for r in rows if r["K"] * L // r["N"] - (r["K"] - 1) * L // r["N"] == 1)
                print(f"  ok    period {p} {name}: {len(rows)} parts cover every leaf exactly once ({singles} single leaves, "
                      f"largest N {max(r['N'] for r in rows)}); {z} zeros listed, every row clean")
    print(f"totals: P1 {items['P1']} parts {total['P1']} boxes listed; P2 {items['P2']} parts {total['P2']} zeros")

    # planted faults, on a copy of the last period's rows of P2 (the most parts)
    base = keep[("P2", last)]
    caught = 0
    if base:
        big = max(range(len(base)), key=lambda i: base[i]["K"] * L // base[i]["N"] - (base[i]["K"] - 1) * L // base[i]["N"])
        b = base[big]
        lo, hi = (b["K"] - 1) * L // b["N"], b["K"] * L // b["N"]
        mid = (2 * b["K"] - 1) * L // (2 * b["N"])
        plants = [
            ("a row taken out", base[:big] + base[big + 1:], rf"leaves {lo}\.\.{hi - 1} are in no part"),
            ("a row twice", base + [dict(b)], rf"row {b['K']} {b['N']} occurs twice"),
            ("a part replaced by its first half", base[:big] + [dict(b, K=2 * b["K"] - 1, N=2 * b["N"])] + base[big + 1:],
             rf"leaves {mid}\.\.{hi - 1} are in no part"),
            ("a row with one unproved box", base[:big] + [dict(b, unproved=1)] + base[big + 1:], rf"row {b['K']} {b['N']} is not clean"),
        ]
        for what, rows, want in plants:
            got = faults(rows, L)
            hit = len(got) >= 1 and any(re.search(want, g) for g in got)
            caught += hit
            print(f"  {'ok  ' if hit else 'FAIL'}  planted: {what} (part {b['K']} of {b['N']}, period {last}): " + (got[0] if got else "nothing reported"))
        if hi - lo < 2:
            print("  FAIL  planted: the largest part is a single leaf, so its half is no test")
            caught = -1
    print(f"planted faults reported: {caught} of 4")
    if caught != 4:
        ok = False
    print("COVER CHECK PASSED" if ok else "COVER CHECK FAILED")
    return 0 if ok else 1


sys.exit(main())
