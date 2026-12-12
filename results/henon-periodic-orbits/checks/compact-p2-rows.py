#!/usr/bin/env python3
"""The compact form of P2's part rows.

Usage: compact-p2-rows.py RAWFILE            write the compact table of a file of rows to standard output
       compact-p2-rows.py --row K N PERIOD ZEROS SADDLES SINKS TRACE_ONLY UNPROVED MIN_ABS_TRACE ...
                                             write the compact row of one row (further fields are dropped)
A row of P2's long runs is "K N period zeros saddles sinks trace_only unproved min_abs_trace cpu_s nodes
maxdepth list_bytes list_sha256" (checks/README.md). The compact row keeps its first nine fields, with the
smallest |trace| (a lower bound) rounded down to eight significant digits in scientific notation, so
that it is still a lower bound. data/p2e-P-W.out are the compact tables of the rows of the runs.
"""
import sys
from decimal import Decimal, ROUND_DOWN, localcontext

HEADER = "K N period zeros saddles sinks trace_only unproved min_abs_trace"


def floor8(text):
    v = Decimal(text)
    if v == 0:
        return "0"
    with localcontext() as c:
        c.prec = 8
        c.rounding = ROUND_DOWN
        return format(+v, "e")


def compact(f):
    return " ".join(f[:8] + [floor8(f[8])])


def main(a):
    if a and a[0] == "--row":
        print(compact(a[1:]))
        return 0
    if len(a) != 1:
        sys.exit(__doc__)
    print(HEADER)
    for line in open(a[0]):
        f = line.split()
        if len(f) >= 9 and f[0].isdigit() and f[1].isdigit():
            print(compact(f))
    return 0


sys.exit(main(sys.argv[1:]))
