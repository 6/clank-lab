#!/usr/bin/env python3
"""Write the R bottom rows of the packing as exact decimals. A centre is (x, q*sqrt(3)); x and q are integers in units of 1e-12.
usage: make_layer.py M R EPS W C CORE.txt OUT.txt     (all decimals; floating point only places the points)
OUT.txt: first line M R EPS*1e12 SPLIT, then one centre per line. SPLIT = first of 8 flat columns where columns can be inserted."""
import math, sys
from fractions import Fraction as F
U = 10**12
M, R = int(sys.argv[1]), int(sys.argv[2]); EPS, W = F(sys.argv[3]), F(sys.argv[4]); C = int(sys.argv[5])
E, H, SL = float(EPS), math.sqrt(3) / 2, 1e-10
u = lambda a: int(a * U) if (F(a) * U).denominator == 1 else sys.exit("not a multiple of 1e-12")
v = lambda t: math.sqrt(1 - (0.5 - abs(t)) ** 2) - H
T = EPS / 2 - F(1, 2) + W / 2; tf = float(T); half = U // 2
left, X, k = [], 0, 0                                  # X in units
while X > u(T):
    a = 0.0
    for _ in range(100):
        e = E * H - v(X / U - a - E / 2) - SL; assert e > 0
        a = 1 - math.sqrt(1 - e * e)
    ai = min(round((a - SL) * U), (X - u(T) + 1) // 2); assert ai > 0
    e = E * H - v((X - ai) / U - E / 2) - SL; qi = round(e / math.sqrt(3) * U); b = k * (R + 1)
    for r in range(R):
        left += [((b + i) * U + r * half + X, r * half) for i in range(R - r)]
        left += [((b + i) * U + r * half + X - ai, r * half + qi) for i in range(R - r, R + 1)]
    X = max(X - 2 * ai, u(T)); k += 1
s = k * (R + 1); L = (M - 1) * U + u(EPS); J = s + 12
assert M - R - s + 1 > J + C + 4, f"M too small, need about {2*s + C + 24 + R}"
P = left + [(L - x, q) for x, q in left]
for r in range(R):
    P += [(i * U + r * half + u(T), r * half) for i in range(s, J)]
    P += [(i * U + r * half + u(T - W), r * half) for i in range(J + C, M - r - s + 1)]
for l in open(sys.argv[6]):
    x, y = map(float, l.split()); P.append((round((x - 1 + J) * U) + u(EPS / 2), round(y / math.sqrt(3) * U)))
with open(sys.argv[7], "w") as f:
    f.write(f"{M} {R} {u(EPS)} {s + 2}\n"); f.writelines(f"{x} {q}\n" for x, q in P)
print(f"M={M} R={R} pairs of teeth per end={k} layer centres={len(P)} teeth width={2*s}")
