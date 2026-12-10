"""Plus modular symbol of 11a1 from Manin symbols, written independently of PARI.

Derives the Gamma_0(11) Manin-symbol functional phi of the plus period of
11a1 (y^2+y=x^3-x^2-10x-20) from the Manin relations, the involution and the
T_2 eigenvalue a_2=-2, normalizes it to coprime integer values, and checks the
Hecke relations a_l*lambda(r) = sum_b lambda((r+b)/l) + lambda(l*r) for l in
{3,5,7,13,17,19,23,29} and U_11 at random r, with a_l from point counting.
Writes phi to msym11_table.txt for msym11.c.  Usage: python3 -I msym11.py
"""
from fractions import Fraction
from math import gcd
import random, sys

N = 11
NS = N + 1  # P^1(Z/11): (c:1), c=0..10, and (1:0)


def idx(c, d):
    c %= N; d %= N
    if d:
        return c * pow(d, -1, N) % N
    assert c
    return N


def cf_form(a, m):
    """lambda(a/m) as a 12-vector of coefficients on phi (a/m reduced mod 1)."""
    a %= m
    g = gcd(a, m); a //= g; m //= g
    v = [0] * NS
    if a == 0:          # lambda(0) = phi({inf,0}) = -phi([0:1])
        v[idx(0, 1)] -= 1
        return v
    # {inf, a/m} = {inf,0} + {0,a/m}; {0,a/m} = sum_{k=-1}^{n} [q_k : (-1)^(k-1) q_{k-1}]
    # the k=-1 term [0:1] cancels {inf,0}.
    num, den = a, m
    q2, q1 = 1, 0       # q_{-2}, q_{-1}
    k = 0
    while den:
        ak = num // den
        num, den = den, num - ak * den
        q0 = ak * q1 + q2
        s = -1 if k % 2 == 0 else 1   # (-1)^(k-1)
        v[idx(q0, s * q1)] += 1
        q2, q1 = q1, q0
        k += 1
    return v


def nullspace(rows, n):
    rows = [[Fraction(x) for x in r] for r in rows]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for fc in free:
        v = [Fraction(0)] * n; v[fc] = Fraction(1)
        for i, pc in enumerate(piv):
            v[pc] = -rows[i][fc]
        basis.append(v)
    return basis


def ap(l):
    """a_l of 11a1 by point counting (l != 11)."""
    cnt = 1
    for x in range(l):
        rhs = (x**3 - x**2 - 10 * x - 20) % l
        for y in range(l):
            if (y * y + y - rhs) % l == 0:
                cnt += 1
    return l + 1 - cnt


def lam_form(r):
    return cf_form(r.numerator, r.denominator)


def main():
    rows = []
    for c in range(N):
        for d in range(N):
            if c == 0 and d == 0:
                continue
            e = [0] * NS; e[idx(c, d)] += 1; e[idx(d, -c)] += 1; rows.append(e)
            e = [0] * NS; e[idx(c, d)] += 1; e[idx(d, -c - d)] += 1; e[idx(-c - d, c)] += 1; rows.append(e)
            e = [0] * NS; e[idx(c, d)] += 1; e[idx(-c, d)] -= 1; rows.append(e)
    base = nullspace([r[:] for r in rows], NS)
    print('dim of plus Manin functionals:', len(base))
    a2 = ap(2)
    rnd = random.Random(20261202)
    for _ in range(20):
        m = rnd.randrange(2, 400); a = rnd.randrange(0, m)
        r = Fraction(a, m)
        L = [a2 * x for x in lam_form(r)]
        for b in range(2):
            L = [x - y for x, y in zip(L, lam_form((r + b) / 2))]
        L = [x - y for x, y in zip(L, lam_form(2 * r))]
        rows.append(L)
    sol = nullspace([r[:] for r in rows], NS)
    assert len(sol) == 1, len(sol)
    phi = sol[0]
    # normalize: coprime integer values of lambda at many cusps
    vals = []
    for m in range(1, 60):
        for a in range(m):
            if gcd(a, m) == 1:
                vals.append(sum(c * x for c, x in zip(lam_form(Fraction(a, m)), phi)))
    den = 1
    for x in vals + phi:
        den = den * x.denominator // gcd(den, x.denominator)
    ivals = [int(x * den) for x in vals]
    g = 0
    for x in ivals:
        g = gcd(g, x)
    scale = Fraction(den, g)
    phi = [x * scale for x in phi]
    assert all(x.denominator == 1 for x in phi)
    lam0 = sum(c * x for c, x in zip(lam_form(Fraction(0)), phi))
    if lam0 < 0:
        phi = [-x for x in phi]; lam0 = -lam0
    phi = [int(x) for x in phi]
    print('phi on (0:1),...,(10:1),(1:0):', phi)
    print('lambda(0) =', lam0, '(L(E,1)/Omega = 1/5, so lambda = 10*Re<r>/Omega^+ if lambda(0)=2)')
    # Hecke checks
    bad = 0; tests = 0
    for l in (2, 3, 5, 7, 13, 17, 19, 23, 29, 11):
        al = 1 if l == 11 else ap(l)
        for _ in range(300):
            m = rnd.randrange(1, 5000); a = rnd.randrange(0, m)
            r = Fraction(a, m)
            lam = lambda s: sum(c * x for c, x in zip(lam_form(s), phi))
            rhs = sum(lam((r + b) / l) for b in range(l)) + (0 if l == 11 else lam(l * r))
            tests += 1
            if al * lam(r) != rhs:
                bad += 1
        print(f'T_{l}: a_{l}={al}, 300 random r checked')
    print(f'Hecke relation failures: {bad} of {tests}')
    # integrality / gcd at larger levels
    with open('msym11_table.txt', 'w') as f:
        f.write(' '.join(map(str, phi)) + '\n')
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
