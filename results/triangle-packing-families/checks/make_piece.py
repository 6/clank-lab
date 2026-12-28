#!/usr/bin/env python3
"""One packing of T(M)+1 disks: teeth from both corners, G flat columns, the core, and at least one more flat column.
usage: make_piece.py M R EPS A B C CORE.txt LAYER.txt [FULL.bin [G]]    (A, B = pairs of teeth at the left and right end)
LAYER.txt: "M R EPS*1e12", with the first patch column added if G >= 10 (for check_layer.py), then centres (x, q*sqrt(3)) as integers in units of 1e-12.
FULL.bin: all centres as int64 (x, y) in units of 1e-12, scaled up by 1+1e-9, for check_exact.cpp."""
import math, sys
from array import array
from fractions import Fraction as F
U = 10**12; H = math.sqrt(3)/2; SL = 1e-10
M, R = int(sys.argv[1]), int(sys.argv[2]); EPS = F(sys.argv[3]); A, B, C = map(int, sys.argv[4:7])
E = float(EPS); EU = int(EPS*U); assert EPS*U == EU and EU % 2 == 0
half = U//2; L = (M-1)*U + EU
v = lambda t: math.sqrt(1-(0.5-abs(t))**2)-H
def teeth(n):
    P, X = [], 0
    for k in range(n):
        a = 0.0
        for _ in range(100):
            e = E*H - v(X/U-a-E/2) - SL; assert e > 0
            a = 1-math.sqrt(1-e*e)
        ai = round((a-SL)*U); assert ai > 0
        e = E*H - v((X-ai)/U-E/2) - SL; qi = round(e/math.sqrt(3)*U); b = k*(R+1)
        for r in range(R):
            P += [((b+i)*U+r*half+X, r*half) for i in range(R-r)]
            P += [((b+i)*U+r*half+X-ai, r*half+qi) for i in range(R-r, R+1)]
        X -= 2*ai
    return P, X
pl, xl = teeth(A); pr, xr = teeth(B); s = B*(R+1); G = int(sys.argv[10]) if len(sys.argv) > 10 else 1
J0 = A*(R+1); J = J0+G                      # G flat columns between the left teeth and the core; one is needed on each side
assert M-R+1-J-s >= C, "too few columns"
# the core file has flats at i+r/2+1/2+w/2+f on the left, -w/2+f on the right, crystal row R at integers + R/2
P = pl + [(L-x, q) for x, q in pr] + [(i*U+r*half+xl, r*half) for r in range(R) for i in range(J0, J)]
for r in range(R): P += [(L-(i*U+r*half+xr), r*half) for i in range(s, M+1-r-J-C)]     # right flats, counted from the right corner
for l in open(sys.argv[7]):
    t = l.split()
    if len(t) > 2 and t[2] == '1': continue
    P.append((round((float(t[0])-1)*U)+J*U+EU//2, round(float(t[1])/math.sqrt(3)*U)))
print(f"M={M} R={R} eps={E} layer centres={len(P)} gain={len(P)-sum(M-r for r in range(R))} core must skip w={(xl+xr+U-EU)/U:.6f} f={(xl-xr)/2/U:.6f} spare columns={M-R+1-J-s-C}")
with open(sys.argv[8], "w") as f: f.write(f"{M} {R} {EU}" + (f" {J0+1}" if G >= 10 else "") + "\n"); f.writelines(f"{x} {q}\n" for x, q in P)
if len(sys.argv) > 9 and sys.argv[9] != "-":
    g = 1+1e-9; out = array('q'); s3 = math.sqrt(3); N = 0
    full = P + [(i*U+r*half+EU//2, (r*U+EU)//2) for r in range(R, M) for i in range(M-r)]
    S = round(L*(1+F(1, 10**9))) + 40; out.extend([len(full), S])
    for x, q in full: out.extend((x + round(x*1e-9) + 20, max(0, round(q*s3*g))))
    out.tofile(open(sys.argv[9], "wb")); print("full file n =", len(full), "T(M)+1 =", M*(M+1)//2+1, "S =", S)
