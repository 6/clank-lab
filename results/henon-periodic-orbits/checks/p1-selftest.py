#!/usr/bin/env python3
"""Exact check of p1's interval operations.

Reads the lines of `p1 selftest N` (operation, two operand intervals and the
result interval, as hexadecimal doubles) and verifies every enclosure in
exact rational arithmetic. Prints one line per kind of operation and exits
with status 1 at the first enclosure that fails.
"""
import sys
from fractions import Fraction as Fr

A, B = Fr(7, 5), Fr(3, 10)


def main():
    counts = {}
    for n, line in enumerate(sys.stdin, 1):
        f = line.split()
        op = f[0]
        al, ah, bl, bh, rl, rh = (Fr(float.fromhex(v)) for v in f[1:7])
        ok = rl <= rh
        if op == "add":
            ok = ok and rl <= al + bl and rh >= ah + bh
        elif op == "sub":
            ok = ok and rl <= al - bh and rh >= ah - bl
        elif op == "mul":
            c = [al * bl, al * bh, ah * bl, ah * bh]
            ok = ok and rl <= min(c) and rh >= max(c)
        elif op == "sqr":
            hi = max(al * al, ah * ah)
            low = 0 if al <= 0 <= ah else min(al * al, ah * ah)
            ok = ok and rl <= low and rh >= hi and rl >= 0
        elif op == "scale":
            c = [al * bl, ah * bl]
            ok = ok and bl == bh and rl <= min(c) and rh >= max(c)
        elif op == "divpos":
            c = [al / bl, al / bh, ah / bl, ah / bh]
            ok = ok and bl > 0 and rl <= min(c) and rh >= max(c)
        elif op == "inv":
            ok = ok and (al > 0 or ah < 0) and rl <= 1 / ah and rh >= 1 / al
        elif op == "sqrt":      # result [r_lo, r_hi]: r_lo^2 <= max(lo, 0), r_hi^2 >= hi
            ok = ok and rl >= 0 and rl * rl <= max(al, 0) and rh * rh >= ah
        elif op == "rad":       # operand 2 is the point m, the result the radius
            ok = ok and rl == rh and bl - rl <= al and bl + rl >= ah
        elif op == "a":
            ok = ok and rl <= A <= rh
        elif op == "b":
            ok = ok and rl <= B <= rh
        elif op == "detp":
            ok = ok and rl <= (-B) ** int(al) <= rh
        elif op == "detbound":
            ok = ok and rl <= 1 + (-B) ** int(al) <= rh
        else:
            ok = False
        if not ok:
            print(f"FAIL at line {n}: {line.strip()}")
            return 1
        counts[op] = counts.get(op, 0) + 1
    for op in sorted(counts):
        print(f"{op}: {counts[op]} enclosures correct")
    print(f"total {sum(counts.values())}: all correct")
    return 0


sys.exit(main())
