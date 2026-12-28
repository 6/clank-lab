#!/usr/bin/env python3
"""One packing of T(M)+1 disks: teeth from both corners, and a computer-found middle part.
usage: make_single.py M R EPS A B MIDDLE.txt LAYER.txt [FULL.bin]
A, B = pairs of teeth kept at the left and right end. MIDDLE.txt: "x y" per centre, x measured from column A0 given on its first line "# A0".
LAYER.txt: "M R EPS*1e12", then centres (x, q*sqrt(3)) as integers in units of 1e-12.
FULL.bin: all centres as int64 (x, y) in units of 1e-12, scaled up by 1+1e-9, for check_exact.cpp."""
import math, sys
from array import array
from fractions import Fraction as F
U = 10**12; H = math.sqrt(3)/2; SL = 1e-9
M, R = int(sys.argv[1]), int(sys.argv[2]); EPS = F(sys.argv[3]); A, B = map(int, sys.argv[4:6])
E = float(EPS); EU = int(EPS*U); assert EPS*U == EU and EU % 2 == 0
half = U//2; L = (M-1)*U + EU
v = lambda t: math.sqrt(1-(0.5-abs(t))**2)-H
def teeth(n):
    P, X = [], 0
    for k in range(n):
        a = 0.0
        for _ in range(200):
            e = E*H - v(X/U-a-E/2) - SL; assert e > 0
            a = 1-math.sqrt(1-e*e)
        ai = round((a-SL)*U); assert ai > 0
        e = E*H - v((X-ai)/U-E/2) - SL; qi = round(e/math.sqrt(3)*U); b = k*(R+1)
        for r in range(R):
            P += [((b+i)*U+r*half+X, r*half) for i in range(R-r)]
            P += [((b+i)*U+r*half+X-ai, r*half+qi) for i in range(R-r, R+1)]
        X -= 2*ai
    return P
P = teeth(A) + [(L-x, q) for x, q in teeth(B)]
lines = open(sys.argv[6]).read().split("\n"); A0 = int(lines[0].split()[1])
for l in lines[1:]:
    if l: x, y = map(float, l.split()); P.append((round(x*U)+A0*U, round(y/math.sqrt(3)*U)))
print(f"M={M} R={R} eps={E} layer centres={len(P)} gain={len(P)-sum(M-r for r in range(R))}")
with open(sys.argv[7], "w") as f: f.write(f"{M} {R} {EU}\n"); f.writelines(f"{x} {q}\n" for x, q in P)
if len(sys.argv) > 8:
    s3 = math.sqrt(3); out = array('q')
    full = P + [(i*U+r*half+EU//2, (r*U+EU)//2) for r in range(R, M) for i in range(M-r)]
    S = L + round(L*1e-9) + 40; out.extend([len(full), S])
    for x, q in full: out.extend((x + round(x*1e-9) + 20, max(0, round(q*s3*(1+1e-9)))))
    out.tofile(open(sys.argv[8], "wb")); print("full file n =", len(full), "T(M)+1 =", M*(M+1)//2+1, "S =", S)
