#!/usr/bin/env python3
"""Exact check of a layer file, integers only. A centre is (x, q*sqrt(3)), so squared distance is dx^2 + 3 dq^2.
Checks, for side M-1+EPS with crystal rows r = R..M-1 at x = i + r/2 + EPS/2, q = (r+EPS)/2:
 walls (q >= 0, x >= q, L-x >= q); all distances >= 1 inside the layer and to rows R and R+1; no layer centre reaches row R;
 8 consecutive flat columns at SPLIT are an exact lattice patch and split the layer into a left and a right part.
Prints the gain over T(M). usage: check_layer.py FILE"""
import sys
U = 10**12; lines = open(sys.argv[1]).read().split("\n"); M, R, E, S = map(int, lines[0].split())
P = [tuple(map(int, l.split())) for l in lines[1:] if l]
L = (M - 1) * U + E; assert E % 2 == 0
bad = lambda s: sys.exit("FAIL " + s)
for x, q in P:
    if q < 0 or x < q or L - x < q: bad(f"wall at {x} {q}")
    if 2 * q >= R * U + E: bad("layer reaches crystal row R")
top = [(i * U + r * U // 2 + E // 2, (r * U + E) // 2) for r in (R, R + 1) for i in range(M - r)]
A = P + top; cell = {}
for k, (x, q) in enumerate(A): cell.setdefault((x // U, 2 * q // U), []).append(k)   # cells 1 wide, sqrt(3)/2 high
n = len(P); least = None; eq = pairs = 0
for (cx, cq), ks in cell.items():
    near = [j for a in (-1, 0, 1) for b in (-2, -1, 0, 1, 2) for j in cell.get((cx + a, cq + b), ())]
    for i in ks:
        if i >= n: continue
        for j in near:
            if j < n and j <= i: continue
            d = (A[i][0] - A[j][0])**2 + 3 * (A[i][1] - A[j][1])**2; pairs += 1
            if d < U * U: bad(f"distance between {A[i]} and {A[j]}")
            if d == U * U: eq += 1
            elif least is None or d < least: least = d
H = {}                                                 # flat columns S..S+7: x = c + i + r/2, q = r/2
pts = set(P); c = [x - S * U for x, q in P if q == 0 and S * U - U < x <= S * U]
if len(c) != 1: bad("flat patch: no unique start")
for r in range(R):
    for i in range(8):
        if (S * U + c[0] + i * U + r * U // 2, r * U // 2) not in pts: bad("flat patch")
# other centres must lie clearly left or right of the patch: compare x - q (constant along a column)
w0 = S * U + c[0]
patch = {(w0 + i * U + r * U // 2, r * U // 2) for r in range(R) for i in range(8)}
for x, q in pts - patch:
    if w0 - U < x - q < w0 + 8 * U: bad("a centre inside the flat patch")
gain = len(P) - sum(M - r for r in range(R))
print(f"PASS M={M} R={R} eps={E/U} layer centres={len(P)} pairs={pairs} exact contacts={eq} least other distance^2-1={(least-U*U)/U/U:.2e} gain={gain}")
