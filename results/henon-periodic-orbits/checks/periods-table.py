#!/usr/bin/env python3
"""Per-period counts of the two programs' searches, from their output files.

Usage: periods-table.py FILE...                      write the table to standard output
       periods-table.py --check TABLE FIRST LAST FILE...
                                                     compare the counts with TABLE for periods FIRST..LAST

Each FILE holds rows of one of these kinds, told apart by the last header line
or the row's own marker; the rows of all files are added up per period:
  P1, one run          header "period found saddles sinks unproved ..."
  P1, one part         header "K N period found saddles sinks unproved ..."
  P1, one of 64 parts  header "part period found saddles sinks unproved ..."
  P2, one run          lines "S period zeros saddles sinks trace_only unproved min_abs_trace cpu"
  P2, one part         header "K N period zeros saddles sinks trace_only unproved min_abs_trace ..."
Give every period's rows once: the table adds the rows of all files it reads.

The table has a header line and one tab-separated line per period:
  period, then for P1 the number of zeros listed, saddles, sinks, unproved and
  the smallest |trace| over its saddles, then the same five for P2 and its
  number of trace-only boxes. "-" stands for no saddle. The smallest |trace|
  is the printed value, rounded down by the program, of the row that has it.
The check compares every column, the two smallest |trace| as decimal numbers
(so that "1.50" equals "1.5"), and exits 1 on the first difference.
"""
import sys
from decimal import Decimal

COLS = ["period", "p1_zeros", "p1_saddles", "p1_sinks", "p1_unproved", "p1_min_abs_trace",
        "p2_zeros", "p2_saddles", "p2_sinks", "p2_unproved", "p2_trace_only", "p2_min_abs_trace"]


def read(paths):
    """period -> {"p1": [zeros, saddles, sinks, unproved, min_text or None], "p2": [..., trace_only]}"""
    acc = {}

    def add(prog, p, zeros, saddles, sinks, unproved, trace_only, mintxt):
        e = acc.setdefault(p, {}).setdefault(prog, [0, 0, 0, 0, 0, None])
        e[0] += zeros
        e[1] += saddles
        e[2] += sinks
        e[3] += unproved
        e[4] += trace_only
        if saddles > 0 and mintxt is not None:
            if e[5] is None or float(mintxt) < float(e[5]):
                e[5] = mintxt

    for path in paths:
        kind = None
        with open(path) as fh:
            for line in fh:
                f = line.split()
                if not f:
                    continue
                if f[0] == "period" and f[1:3] == ["found", "saddles"]:
                    kind = "p1"
                elif f[:2] == ["K", "N"] and f[2:4] == ["period", "found"]:
                    kind = "p1part"
                elif f[:2] == ["part", "period"]:
                    kind = "p1d"
                elif f[:2] == ["K", "N"] and f[2:4] == ["period", "zeros"]:
                    kind = "p2part"
                elif f[0] == "S" and len(f) >= 8 and f[1].isdigit():
                    # p2 search: S period zeros saddles sinks trace_only unproved min_abs_trace cpu
                    add("p2", int(f[1]), int(f[2]), int(f[3]), int(f[4]), int(f[6]), int(f[5]), f[7])
                elif kind == "p1" and f[0].isdigit() and len(f) >= 17:
                    add("p1", int(f[0]), int(f[1]), int(f[2]), int(f[3]), int(f[4]), 0, f[8])
                elif kind == "p1part" and f[0].isdigit() and f[1].isdigit() and len(f) >= 19:
                    add("p1", int(f[2]), int(f[3]), int(f[4]), int(f[5]), int(f[6]), 0, f[10])
                elif kind == "p1d" and f[0].isdigit() and f[1].isdigit() and len(f) >= 17:
                    add("p1", int(f[1]), int(f[2]), int(f[3]), int(f[4]), int(f[5]), 0, f[9])
                elif kind == "p2part" and f[0].isdigit() and f[1].isdigit() and len(f) >= 9:
                    add("p2", int(f[2]), int(f[3]), int(f[4]), int(f[5]), int(f[7]), int(f[6]), f[8])
    return acc


def rows(acc):
    out = []
    for p in sorted(acc):
        a1 = acc[p].get("p1", [0, 0, 0, 0, 0, None])
        a2 = acc[p].get("p2", [0, 0, 0, 0, 0, None])
        out.append([str(p), str(a1[0]), str(a1[1]), str(a1[2]), str(a1[3]), a1[5] or "-",
                    str(a2[0]), str(a2[1]), str(a2[2]), str(a2[3]), str(a2[4]), a2[5] or "-"])
    return out


def main(argv):
    if argv and argv[0] == "--check":
        if len(argv) < 5:
            sys.exit(__doc__)
        table, first, last, files = argv[1], int(argv[2]), int(argv[3]), argv[4:]
        got = {int(r[0]): r for r in rows(read(files))}
        want = {}
        with open(table) as fh:
            head = fh.readline().split()
            if head != COLS:
                print("FAIL: the table has other columns than expected")
                return 1
            for line in fh:
                r = line.rstrip("\n").split("\t")
                want[int(r[0])] = r
        traces = {COLS.index("p1_min_abs_trace"), COLS.index("p2_min_abs_trace")}

        def same(i, x, y):
            if i in traces and x != "-" and y != "-":
                return Decimal(x) == Decimal(y)
            return x == y
        for p in range(first, last + 1):
            if p not in got:
                print(f"FAIL: no rows of both programs for period {p}")
                return 1
            if p not in want:
                print(f"FAIL: the table has no period {p}")
                return 1
            for i, name in enumerate(COLS):
                if not same(i, got[p][i], want[p][i]):
                    print(f"FAIL: period {p}, {name}: found {got[p][i]}, table has {want[p][i]}")
                    return 1
        z1 = sum(int(got[p][1]) for p in range(first, last + 1))
        z2 = sum(int(got[p][6]) for p in range(first, last + 1))
        print(f"periods {first}..{last}: the counts and smallest |trace| of both programs equal the table; zeros listed: P1 {z1}, P2 {z2}")
        return 0
    if not argv:
        sys.exit(__doc__)
    print("\t".join(COLS))
    for r in rows(read(argv)):
        print("\t".join(r))
    return 0


sys.exit(main(sys.argv[1:]))
