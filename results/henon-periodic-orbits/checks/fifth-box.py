#!/usr/bin/env python3
"""The fifth box of the paper's Appendix D, checked in exact rational arithmetic.

Usage: fifth-box.py BOX CERT [P1LIST P2LIST]

BOX is data/fifth-box.txt: a line "part K N" and one line of a search list
(README.md, "Searches and lists"), the box that the first program (P1) lists
at period 67 in its part 245 of 256 and the second program (P2) does not.
CERT is the depth-48 certificate that `sh checks/run.sh --period 67 245 256
WORK` (or `--replay WORK`) writes as WORK/cert-frozen.txt; its SHA-256 must
be the one run.sh pins. With P1LIST and P2LIST, the lists that --period
writes as WORK/p1-part.lst and WORK/p2-part.lst, the script first requires
that the box of BOX be the one Z box of P1LIST that meets no Z or T box of
P2LIST, so that BOX is what the programs print.

The script
  1. reads the box X exactly (its ends are hexadecimal doubles, so dyadic
     rationals);
  2. applies the Krawczyk test of the paper's Appendix B (the lemma there) to
     F(x)_k = x_{k+1} + a x_k^2 - b x_{k-1} - 1, indices mod p, in exact
     rational arithmetic: part (a) narrows X to boxes that hold every zero of
     F in X, and once part (b) holds on one of them, that box holds exactly
     one zero, which is then the only zero in X. The ends of each box K are
     rounded outward to multiples of 2^-256, which keeps the numbers short
     and every enclosure true; floating point only picks the matrix Y of the
     lemma, which may be any matrix;
  3. walks the leaf lines of CERT in order with exact integer corners (the
     tree of README.md, "The certificate"), checks that they tile the root
     square, and keeps the leaves that meet a square of side about 2^-39
     around the zero's pair (x_{p-1}, x_0);
  4. requires that the pair lie in the interior of one leaf, that its nearest
     side be shared with a C leaf, and that the statements of Appendix D
     below hold, and prints the leaves, the side and bounds of the distance.
It shares no code with the programs. Last line "FIFTH BOX CHECK PASSED" and
exit status 0, or a line "FAIL: ..." and exit status 1.
"""
import bisect
import hashlib
import math
import os
import re
import sys
from array import array
from fractions import Fraction

# What Appendix D states, which the check must find.
A, B = Fraction(7, 5), Fraction(3, 10)
PERIOD = 67
LEAF_B = (13412430, "B", 7)       # the leaf B_7 that holds the pair (index counted from 0)
LEAF_C = 13412429                 # the C leaf that shares the nearest side
DIST = (Fraction(735, 10 ** 17), Fraction(745, 10 ** 17))   # "about 7.4e-15", above that side
ROUNDED = ((PERIOD - 1, "0.4412461515302"), (0, "0.927530586719520"))   # x_{p-1}, x_0 as printed

GRID = 256          # K is rounded outward to multiples of 2^-GRID
GOAL = 200          # narrow until every side is at most 2^-GOAL wide
NEAR = Fraction(1, 2 ** 40)       # the leaves within NEAR of the pair are kept


def fail(msg):
    print(f"FAIL: {msg}")
    sys.exit(1)


class Refused(Exception):
    """the Krawczyk test refuses a box"""


HEX = re.compile(r"([+-]?)0x([0-9a-f]+)(?:\.([0-9a-f]*))?p([+-]?[0-9]+)$")


def exact(s):
    """the exact value of a C99 hexadecimal float"""
    m = HEX.match(s)
    if not m:
        fail(f"not a hexadecimal float: {s}")
    sign, whole, frac, e = m.group(1), m.group(2), m.group(3) or "", int(m.group(4))
    q = int(whole + frac, 16) * Fraction(2) ** (e - 4 * len(frac))
    return -q if sign == "-" else q


def dyadic(q):
    """q = n/2^k as text"""
    k = q.denominator.bit_length() - 1
    if q.denominator != 1 << k:
        fail(f"{q} is not dyadic")
    return f"{q.numerator}/2^{k}" if k else f"{q.numerator}"


def sci(q, up, digits=6):
    """q > 0 in scientific notation with `digits` digits, rounded up or down"""
    e = math.floor(math.log10(q))
    while q >= Fraction(10) ** (e + 1):
        e += 1
    while q < Fraction(10) ** e:
        e -= 1
    m = q / Fraction(10) ** (e - digits + 1)
    n = math.ceil(m) if up else math.floor(m)
    t = str(n)
    if len(t) > digits:       # rounding up reached the next power of ten
        t, e = t[:digits], e + 1
    return f"{t[0]}.{t[1:]}e{e}"


def dec(q, places, up):
    """q to `places` decimals, rounded up or down"""
    n = math.ceil(q * 10 ** places) if up else math.floor(q * 10 ** places)
    s = f"{abs(n):0{places + 1}d}"
    return ("-" if n < 0 else "") + s[:-places] + "." + s[-places:]


# ---- the box -----------------------------------------------------------------------------

def read_box(path):
    part, line = None, None
    for raw in open(path):
        f = raw.split()
        if not f or f[0].startswith("#"):
            continue
        if f[0] == "part" and len(f) == 3 and part is None:
            part = (int(f[1]), int(f[2]))
        elif f[0] == "Z" and line is None:
            line = raw.rstrip("\n")
        else:
            fail(f"{os.path.basename(path)}: unexpected line {raw[:40]!r}")
    if part is None or line is None:
        fail(f"{os.path.basename(path)}: needs a line 'part K N' and one Z line")
    f = line.split()
    p = int(f[1])
    if p != PERIOD or len(f) != 5 + 2 * p:
        fail(f"the Z line is not a box of period {PERIOD}")
    v = [exact(s) for s in f[5:]]
    lo, hi = v[0::2], v[1::2]
    if any(l >= h for l, h in zip(lo, hi)):
        fail("a side of the box is empty or a point")
    return part, line, lo, hi


def boxes(path, p):
    """(line number, letter, lows, highs) of the Z and T lines of period p, bounds as doubles"""
    for n, line in enumerate(open(path), 1):
        if line[:1] not in ("Z", "T"):
            continue
        f = line.split()
        if int(f[1]) != p:
            continue
        v = array("d", (float.fromhex(s) for s in (f[5:] if f[0] == "Z" else f[4:])))
        yield n, f[0], v[0::2], v[1::2]


def unmatched(p1list, p2list, p):
    """the numbers of P1's Z lines that meet no Z or T box of P2's list (doubles compared exactly)"""
    ys = sorted((b[2:] for b in boxes(p2list, p)), key=lambda y: y[0][0])
    lows = [y[0][0] for y in ys]
    wmax = max((y[1][0] - y[0][0] for y in ys), default=0.0)
    out, nz = [], 0
    for n, letter, lo, hi in boxes(p1list, p):
        if letter != "Z":
            continue
        nz += 1
        k = bisect.bisect_left(lows, lo[0] - wmax)
        while k < len(ys) and lows[k] <= hi[0]:
            ylo, yhi = ys[k]
            if all(a <= d and c <= b for a, b, c, d in zip(lo, hi, ylo, yhi)):
                break
            k += 1
        else:
            out.append(n)
    return nz, len(ys), out


# ---- the Krawczyk test of Appendix B ------------------------------------------------------

def approximate_inverse(c):
    """a floating-point inverse of J(c), by Gauss-Jordan elimination with partial pivoting"""
    p = len(c)
    a, b = float(A), float(B)
    m = [[0.0] * (2 * p) for _ in range(p)]
    for k in range(p):
        m[k][(k + 1) % p] += 1.0
        m[k][k] += 2.0 * a * float(c[k])
        m[k][(k - 1) % p] -= b
        m[k][p + k] = 1.0
    for col in range(p):
        r = max(range(col, p), key=lambda i: abs(m[i][col]))
        if m[r][col] == 0.0:
            fail("J(c) is singular in floating point")
        m[col], m[r] = m[r], m[col]
        piv = m[col][col]
        m[col] = [v / piv for v in m[col]]
        for i in range(p):
            if i != col and m[i][col] != 0.0:
                f = m[i][col]
                m[i] = [v - f * w for v, w in zip(m[i], m[col])]
    return [[Fraction(v) for v in row[p:]] for row in m]


def krawczyk(lo, hi, Y):
    """the box K of the lemma for the box [lo, hi] (centre c, radii r), and whether (b) holds"""
    p = len(lo)
    c = [(l + h) / 2 for l, h in zip(lo, hi)]
    r = [(h - l) / 2 for l, h in zip(lo, hi)]
    Fc = [c[(k + 1) % p] + A * c[k] * c[k] - B * c[k - 1] - 1 for k in range(p)]
    klo, khi, contracts = [], [], True
    for i in range(p):
        y = Y[i]
        n = c[i]
        for k in range(p):
            n -= y[k] * Fc[k]
        er = sq_lo = sq_hi = cond = 0
        for j in range(p):
            # E = I - Y J(c); column j of J(c) has 1 in row j-1, 2 a c_j in row j, -b in row j+1
            e = (1 if i == j else 0) - y[(j - 1) % p] - 2 * A * c[j] * y[j] + B * y[(j + 1) % p]
            er += abs(e) * r[j]
            if y[j] > 0:
                sq_lo += y[j] * r[j] * r[j]
            else:
                sq_hi -= y[j] * r[j] * r[j]
            cond += (abs(e) + 2 * A * abs(y[j]) * r[j]) * r[j]
        # K_i = c_i - (Y F(c))_i + sum_j E_ij [-r_j, r_j] - a sum_j Y_ij [0, r_j^2]
        klo.append(n - er - A * sq_lo)
        khi.append(n + er + A * sq_hi)
        contracts = contracts and cond < r[i]
    inside = all(lo[i] <= klo[i] and khi[i] <= hi[i] for i in range(p))
    return klo, khi, contracts and inside


def narrow(lo, hi):
    """(step at which (b) held, final box)"""
    scale = 1 << GRID
    Y = approximate_inverse([(l + h) / 2 for l, h in zip(lo, hi)])
    proved = None
    for step in range(1, 21):
        klo, khi, ok = krawczyk(lo, hi, Y)
        if ok and proved is None:
            proved = step
        klo = [Fraction(math.floor(v * scale), scale) for v in klo]
        khi = [Fraction(math.ceil(v * scale), scale) for v in khi]
        lo = [max(u, v) for u, v in zip(lo, klo)]
        hi = [min(u, v) for u, v in zip(hi, khi)]
        if any(l > h for l, h in zip(lo, hi)):
            raise Refused(f"at step {step} K misses the box, so the box holds no zero")
        if any(l == h for l, h in zip(lo, hi)):
            raise Refused(f"at step {step} a side shrank to a point; the lemma needs radii > 0")
        if proved and max(h - l for l, h in zip(lo, hi)) <= Fraction(1, 2 ** GOAL):
            return proved, step, lo, hi
    raise Refused(f"the box was not narrowed to width 2^-{GOAL} in 20 steps ((b) held at step {proved})")


# ---- the certificate ----------------------------------------------------------------------

def run_sh_pin():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "run.sh")
    m = re.search(r"^CERT=([0-9a-f]{64})$", open(path).read(), re.M)
    if not m:
        fail("run.sh pins no certificate")
    return m.group(1)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def leaves_near(path, mlo, mhi, zlo, zhi):
    """the number of leaves and those whose closed box meets [mlo, mhi] x [zlo, zhi] (pairs (x_{-1}, x_0))"""
    with open(path) as f:
        head = [f.readline().split() for _ in range(8)]
        keys = ["henon-tree", "a", "b", "root", "m", "g", "sigma", "leaves"]
        if [w[0] if w else "" for w in head] != keys:
            fail("the certificate's header is not that of README.md")
        hdr = {w[0]: w[1:] for w in head}
        if Fraction(int(hdr["a"][0]), int(hdr["a"][1])) != A or Fraction(int(hdr["b"][0]), int(hdr["b"][1])) != B:
            fail("the certificate is not for a = 7/5, b = 3/10")
        rn, rk, nleaves = int(hdr["root"][0]), int(hdr["root"][1]), int(hdr["leaves"][0])
        u = rk + 32                                   # corners are integers over 2^u: up to 32 halvings a side
        rho = rn << 32
        unit = 1 << u
        qm = (math.floor(mlo * unit), math.ceil(mhi * unit))
        qz = (math.floor(zlo * unit), math.ceil(zhi * unit))
        stack = [(0, -rho, rho, -rho, rho)]          # depth, x_{-1} range, x_0 range
        near, idx = [], 0
        for line in f:
            w = line.split()
            if w == ["end"]:
                break
            if not stack:
                fail(f"leaf {idx}: the leaves before it already tile the root square")
            d = int(w[1])
            t, ml, mh, zl, zh = stack.pop()
            if d < t or d > 64:
                fail(f"leaf {idx} has depth {d}, not one its place in the tree allows")
            while t < d:                              # even depths halve x_0, odd depths x_{-1}; lower half first
                if t % 2 == 0:
                    s = zl + zh
                    if s % 2:
                        fail("a corner is not on the grid")
                    stack.append((t + 1, ml, mh, s // 2, zh))
                    zh = s // 2
                else:
                    s = ml + mh
                    if s % 2:
                        fail("a corner is not on the grid")
                    stack.append((t + 1, s // 2, mh, zl, zh))
                    mh = s // 2
                t += 1
            if ml <= qm[1] and qm[0] <= mh and zl <= qz[1] and qz[0] <= zh:
                near.append((idx, " ".join(w), tuple(Fraction(v, unit) for v in (ml, mh, zl, zh))))
            idx += 1
        else:
            fail("the certificate has no line 'end'")
    if stack or idx != nleaves:
        fail(f"the {idx} leaf lines do not tile the root square as {nleaves} leaves")
    return nleaves, near


# ---- main ---------------------------------------------------------------------------------

def main():
    if len(sys.argv) not in (3, 5):
        print(__doc__.split("\n\n")[1])
        sys.exit(2)
    (pk, pn), line, lo, hi = read_box(sys.argv[1])
    p = len(lo)
    print(f"the box: P1's Z box at period {p} in its part {pk} of {pn}, as P1 printed it ({len(line.split())} fields)")
    if len(sys.argv) == 5:
        nz, n2, only = unmatched(sys.argv[3], sys.argv[4], p)
        print(f"  P1's list: {nz} Z boxes; P2's list: {n2} Z and T boxes; Z boxes of P1 meeting no box of P2: {len(only)}")
        mine = [l for n, l in enumerate(open(sys.argv[3]), 1) if n in only]
        if len(mine) != 1 or mine[0].split() != line.split():
            fail("the box is not the one Z box of P1's list that meets no box of P2's list")
        print("  that box is the line of the file")
    print(f"  x_{{p-1}} in [{dyadic(lo[p - 1])}, {dyadic(hi[p - 1])}]")
    print(f"  x_0     in [{dyadic(lo[0])}, {dyadic(hi[0])}]")
    print(f"  widest side {sci(max(h - l for l, h in zip(lo, hi)), True, 3)}")

    try:
        proved, steps, elo, ehi = narrow(lo, hi)
    except Refused as e:
        fail(f"Krawczyk test: {e}")
    print(f"Krawczyk test (Appendix B), exact rational arithmetic: (b) holds at step {proved},"
          f" so the box holds exactly one zero of F; after {steps} steps every side of its enclosure is at most 2^-{GOAL} wide")
    m, z = (elo[p - 1], ehi[p - 1]), (elo[0], ehi[0])
    print(f"  the zero: x_{{p-1}} in [{dec(m[0], 22, False)}, {dec(m[1], 22, True)}]")
    print(f"            x_0     in [{dec(z[0], 22, False)}, {dec(z[1], 22, True)}]")
    for k, text in ROUNDED:
        half = Fraction(1, 2 * 10 ** (len(text) - 2))
        if not (abs(elo[k] - Fraction(text)) < half and abs(ehi[k] - Fraction(text)) < half):
            fail(f"x_{k} is not {text} rounded to {len(text) - 2} decimals")
    print(f"  rounded as in Appendix D: x_{{p-1}} = {ROUNDED[0][1]}, x_0 = {ROUNDED[1][1]}")
    w0 = hi[0] - lo[0]
    try:
        narrow([lo[0] + 3 * w0] + lo[1:], [hi[0] + 3 * w0] + hi[1:])
        fail("control: the box moved off its zero passes the Krawczyk test")
    except Refused as e:
        print(f"  control: the box moved by three of its widths in x_0 is refused: {e}")

    sha, pin = sha256(sys.argv[2]), run_sh_pin()
    if sha != pin:
        fail(f"the certificate has SHA-256 {sha}, not the {pin} that run.sh pins")
    nleaves, near = leaves_near(sys.argv[2], m[0] - NEAR, m[1] + NEAR, z[0] - NEAR, z[1] + NEAR)
    print(f"the certificate: SHA-256 {sha}, the one run.sh pins; its {nleaves} leaves tile the root square")
    print(f"  leaves within 2^-40 of the zero's pair: {len(near)}")
    for idx, text, (ml, mh, zl, zh) in near:
        print(f"    index {idx} (line {idx + 9}), '{text}': x_{{-1}} in [{dyadic(ml)}, {dyadic(mh)}], x_0 in [{dyadic(zl)}, {dyadic(zh)}]")

    home = [n for n in near if n[2][0] < m[0] and m[1] < n[2][1] and n[2][2] < z[0] and z[1] < n[2][3]]
    if len(home) != 1:
        fail("the pair does not lie in the interior of one leaf")
    idx, text, (ml, mh, zl, zh) = home[0]
    w = text.split()
    if (idx, w[0], int(w[2]) if w[0] == "B" else None) != LEAF_B:
        fail(f"the pair lies in the leaf {idx} '{text}', not in the leaf B_{LEAF_B[2]} of index {LEAF_B[0]}")
    print(f"the pair lies in the interior of the leaf of index {idx}, '{text}': a leaf B with l = {w[2]}")
    low = "the lower side in x_0"
    gaps = {low: (z[0] - zl, z[1] - zl), "the upper side in x_0": (zh - z[1], zh - z[0]),
            "the lower side in x_{-1}": (m[0] - ml, m[1] - ml), "the upper side in x_{-1}": (mh - m[1], mh - m[0])}
    if any(gaps[g][0] <= gaps[low][1] for g in gaps if g != low):
        fail("the side of the leaf nearest to the pair is not its lower side in x_0")
    for g in gaps:
        print(f"  distance from {g}: in [{sci(gaps[g][0], False)}, {sci(gaps[g][1], True)}]")
    across = [n for n in near if n[2][3] == zl and n[2][0] <= m[0] and m[1] <= n[2][1] and n[0] != idx]
    if len(across) != 1 or across[0][1].split()[0] != "C" or across[0][0] != LEAF_C:
        fail(f"the leaf across that side at the pair is not the C leaf of index {LEAF_C}")
    cidx, ctext, cbox = across[0]
    lo_d, hi_d = gaps[low]
    print(f"the side x_0 = {dyadic(zl)} is shared with the C leaf of index {cidx}, '{ctext}', whose x_{{-1}} range holds"
          f" the pair's: the pair is {sci(lo_d, False)} to {sci(hi_d, True)} above it, and so as far from that leaf")
    print("  every other leaf lies outside the interior of the leaf B, so at least as far: it is the nearest C leaf")
    if not (DIST[0] <= lo_d and hi_d < DIST[1]):
        fail("the distance is not about 7.4e-15")
    print("  as Appendix D states: about 7.4e-15 above the side shared with that C leaf, so the pair is not in a C leaf")

    first, last = (pk - 1) * nleaves // pn, pk * nleaves // pn
    if not (first <= cidx < last and first <= idx < last):
        fail(f"the two leaves are not in part {pk} of {pn}")
    reach = lo[0] <= cbox[3] and cbox[2] <= hi[0] and lo[p - 1] <= cbox[1] and cbox[0] <= hi[p - 1]
    if not reach:
        fail("P1's box does not meet the C leaf")
    print(f"P1's part {pk} of {pn} holds the leaves of index {first} to {last - 1}, both of these among them;"
          f" P1's box reaches {sci(cbox[3] - lo[0], False, 3)} below the side, into the C leaf, which is why P1 lists it")
    print("FIFTH BOX CHECK PASSED")


if __name__ == "__main__":
    main()
