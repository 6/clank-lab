"""Independent exact checker for the d=10 critical-triangle comparison.

Every number reaching the final comparison is computed here: return
probabilities, simple and nonbacktracking path counts, cycle distance
tallies, walk moments, distance caps, displacement sum, the defect
coefficients of (14), the higher-term price and the allowance of (9).
The only data file read is the weight table weights.txt.

Arithmetic: exact Fractions, closed intervals of Fractions, and
Decimal with directed rounding (ROUND_CEILING for upper, ROUND_FLOOR
for lower bounds) applied only to sums and products of nonnegative
numbers, where directed rounding gives rigorous one-sided bounds.

Usage: python3 -B independent.py [--corrupt NAME]
NAME in {window, certificate, rate}: negative controls.  Each must exit 1
and fail exactly the named comparison: the time window, the polynomial
certificate (7a), or the joint comparison (9).
"""
import sys
import time
from collections import Counter
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as Fr
from math import comb, factorial, floor, gcd, perm
from operator import mul
from pathlib import Path

if not __debug__:
    raise RuntimeError("checks require assertions (omit -O)")

T0 = time.process_time()
CORRUPT = sys.argv[2] if len(sys.argv) > 2 and sys.argv[1] == '--corrupt' else None
FAILED = []


def check(name, ok, detail=''):
    print(('ok   ' if ok else 'FAIL ') + name + (': ' + detail if detail else ''))
    if not ok:
        FAILED.append(name)


def bil(x):
    """Upper rounding to billionths, for display only."""
    return -((-Fr(x) * 10**9).__floor__())


def bil_dn(x):
    return (Fr(x) * 10**9).__floor__()


UP = Context(prec=50, rounding=ROUND_CEILING, Emin=-10**9, Emax=10**9)
DN = Context(prec=50, rounding=ROUND_FLOOR, Emin=-10**9, Emax=10**9)


def dec(x, ctx):
    """Directed Decimal rounding of a Fraction."""
    x = Fr(x)
    with localcontext(ctx):
        return Decimal(x.numerator) / Decimal(x.denominator)


class Iv:
    """Closed interval [lo, hi] of Fractions."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        self.lo = Fr(lo)
        self.hi = self.lo if hi is None else Fr(hi)
        assert self.lo <= self.hi

    @staticmethod
    def of(x):
        return x if isinstance(x, Iv) else Iv(x)

    def __add__(self, o):
        o = Iv.of(o)
        return Iv(self.lo + o.lo, self.hi + o.hi)
    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + (-Iv.of(o))

    def __rsub__(self, o):
        return Iv.of(o) - self

    def __mul__(self, o):
        o = Iv.of(o)
        v = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return Iv(min(v), max(v))
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Iv.of(o)
        assert o.lo > 0 or o.hi < 0
        return self * Iv(1 / o.hi, 1 / o.lo)

    def __repr__(self):
        return f'[{float(self.lo):.12g}, {float(self.hi):.12g}]'


# ---------------------------------------------------------------- inputs
p = Fr(1, 19)                     # p_0
p1 = Fr(27, 500)                  # p_1
r = Fr(47, 50)
kappa = 990000
if CORRUPT == 'window':
    p1 = Fr(531, 10000)           # p_1 just above p_0: the window must fail
if CORRUPT == 'rate':
    r = Fr(9401, 10000)           # r raised by 1/94 percent: (9) must fail

wpath = Path(__file__).resolve().parent / 'weights.txt'
rows = [tuple(map(int, s.split())) for s in wpath.read_text().split('\n') if s.strip()]
c = {j: w for t, j, w in rows if t == 0}
a_w = {j: w for t, j, w in rows if t == 1}
check('weights: types 0/1, nonnegative, no duplicate j',
      all(t in (0, 1) and w >= 0 for t, j, w in rows)
      and len(c) + len(a_w) == len(rows))
if CORRUPT == 'certificate':
    c[59] = c[59] * 21 // 20       # 5 % more weight on the top moment
c4 = c[4]
higher = {j: w for j, w in c.items() if j > 4}
print('weights: c4 =', c4, ' sum of c_j (j>4) =', sum(higher.values()),
      ' type-one j =', sorted(a_w))

# ------------------------------------------------- elementary identities
check('20p = 1 + 19p^2', 20 * p == 1 + 19 * p * p)
check('p/(1+p) = 1/20 and 20p/(1+p) = 1', p / (1 + p) == Fr(1, 20) and 20 * p / (1 + p) == 1)
check('10p(1-p)/(1+p) = 9/19 (radius identity)', 10 * p * (1 - p) / (1 + p) == Fr(9, 19))
Cst = p * p * (1 - p) ** 2
ok = True
for s in range(21):
    g = 1 - (1 - p) ** s
    astar = p * s - g - p * p * (s - 1) * g
    ok &= 0 <= Cst * comb(s, 2) - astar <= Cst * comb(s, 3) / 20
check('0 <= C* binom(s,2) - a*(s) <= C* binom(s,3)/20 for 0<=s<=20', ok)
check('pair coefficient s(g(s)-p)p/binom(s,2) in [0, 2p^2(1-p)], 2<=s<=20',
      all(0 <= p * s * (1 - (1 - p) ** s - p) / comb(s, 2) <= 2 * p * p * (1 - p)
          and 1 - (1 - p) ** s - p <= (s - 1) * p * (1 - p) for s in range(2, 21)))
check('binom(s,2) <= 1 + (21/2)(s-2) for 2<=s<=20',
      all(comb(s, 2) <= 1 + Fr(21, 2) * (s - 2) for s in range(2, 21)))
# q_i <= 7/i^5 for i > 64 (Appendix B): the arithmetic of its proof.
# bracket <= sqrt(5 pi)/(4 sqrt i) + e^{-i/5}/2 <= (1 + 1/8)/sqrt i needs
# 5 pi <= 16 and sqrt(i) e^{-i/5} <= 1/4 for i >= 64 (decreasing there).
e_lo = Fr(2718281, 10**6)
check('5*pi < 16 (pi < 22/7)', 5 * Fr(22, 7) < 16)
check('sqrt(64) e^{-64/5} < 1/4 and t^(1/2) e^{-t/5} decreasing for t > 5/2',
      8 / e_lo ** Fr(64, 5).__floor__() < Fr(1, 4))
check('2 (9/8)^10 < 7', 2 * Fr(9, 8) ** 10 < 7)

# --------------------------------------- return probabilities q_i = int lambda^{2i}
NQ = 10000


def returns(N, ctx):
    """e_d(n) = [x^{2n}] I_0(2x)^d; q_n = e_10(n) (2n)!/400^n.
    Dimension doubling 2 -> 4 -> 8 -> 10 by plain convolution of
    positive terms with directed rounding."""
    with localcontext(ctx):
        e2, f = [], Decimal(1)
        for n in range(N + 1):
            e2.append(f)                      # (2n)!/(n!)^4
            f = f * ((2 * n + 1) * (2 * n + 2)) / ((n + 1) ** 4)

        def conv(u, v):
            vr = v[::-1]
            return [sum(map(mul, u[:n + 1], vr[N - n:])) for n in range(N + 1)]
        e4 = conv(e2, e2)
        e8 = conv(e4, e4)
        e10 = conv(e8, e2)
        out, g = [], Decimal(1)
        for n in range(N + 1):
            out.append(e10[n] * g)
            g = g * ((2 * n + 1) * (2 * n + 2)) / 400
        return out


t = time.process_time()
qU = returns(NQ, UP)
qD = returns(NQ, DN)
qhi = [Fr(x) for x in qU]
qlo = [Fr(x) for x in qD]
check('return enclosures ordered, q_0 = 1, q_1 = 1/20',
      all(lo <= hi for lo, hi in zip(qlo, qhi)) and qlo[0] <= 1 <= qhi[0]
      and qlo[1] <= Fr(1, 20) <= qhi[1], f'{time.process_time() - t:.1f} CPU s')


def closed_exact(n):
    """Closed walks of length 2n in Z^10 by the multinomial sum over partitions."""
    total = 0

    def parts(m, maxp, acc):
        nonlocal total
        if m == 0:
            if len(acc) <= 10:
                mult = Counter(acc)
                ways = perm(10, len(acc))
                for v in mult.values():
                    ways //= factorial(v)
                den = 1
                for x in acc:
                    den *= factorial(x) ** 2
                total += ways * factorial(2 * n) // den
            return
        if len(acc) == 10:
            return
        for x in range(min(m, maxp), 0, -1):
            parts(m - x, x, acc + [x])
    parts(n, n, [])
    return total


qex = [Fr(closed_exact(n), 400 ** n) for n in range(41)]
check('exact returns (partition sum) inside the enclosures for n <= 40',
      all(qlo[n] <= qex[n] <= qhi[n] for n in range(41)),
      f'a_2..a_5 = {[closed_exact(n) for n in range(2, 6)]}')
check('q_i <= 7/i^5 on the computed range 64 < i <= 10000 (stated for all i > 64)',
      all(qhi[i] * i ** 5 <= 7 for i in range(65, NQ + 1)),
      f'max i^5 q_i = {float(max(qhi[i] * i**5 for i in range(65, NQ + 1))):.4f}')
check('q_i nonincreasing on the computed range (lambda^2 <= 1 gives it in general)',
      all(qlo[i] >= qhi[i + 1] for i in range(NQ)))

# ------------------------------------------------ lattice path enumerations
ORIGIN = (0,) * 10


def canonical_walks(n, simple, endpoint_one, visit):
    """Walks of length n from 0, up to signed axis permutations.
    Axes are numbered by first use and first used in + direction;
    a canonical walk on k axes stands for perm(10,k) 2^k walks.
    simple: forbid revisits; otherwise forbid immediate reversal only.
    endpoint_one: keep walks ending at distance 1 (prune by distance)."""
    path = [ORIGIN]
    seen = {ORIGIN}

    def go(x, k, left, last):
        d = sum(map(abs, x))
        if left == 0:
            if not endpoint_one or d == 1:
                visit(path, perm(10, k) * 2 ** k)
            return
        if endpoint_one and d - 1 > left:
            return
        for ax in range(min(k + 1, 10)):
            for s in ((1, -1) if ax < k else (1,)):
                if last == (ax, -s):
                    continue
                y = x[:ax] + (x[ax] + s,) + x[ax + 1:]
                if simple and y in seen:
                    continue
                path.append(y)
                if simple:
                    seen.add(y)
                go(y, max(k, ax + 1), left - 1, (ax, s))
                path.pop()
                if simple:
                    seen.discard(y)
    go(ORIGIN, 0, n, None)


SH = [3, 5, 7, 9]
S, NB, tally = {}, {}, {}
for n in [1] + SH:
    tl = Counter()

    def vs(path, m, tl=tl):
        tl['N'] += m
        for z in path[1:]:
            tl[min(sum(map(abs, z)), 4)] += m
            tl['sq'] += m * sum(v * v for v in z)
    canonical_walks(n, True, True, vs)
    cnt = Counter()
    canonical_walks(n, False, True, lambda path, m: cnt.update({'N': m}))
    assert all(v % 20 == 0 for v in tl.values()) and cnt['N'] % 20 == 0
    S[n] = tl['N'] // 20
    NB[n] = cnt['N'] // 20
    tally[n] = {k: v // 20 for k, v in tl.items()}
for n in SH:
    tl = tally[n]
    print(f'paths n={n}: nonbacktracking {NB[n]} simple {S[n]} by distance 1,2,3,>=4:',
          tl.get(1, 0), tl.get(2, 0), tl.get(3, 0), tl.get(4, 0))
check('each detour has n non-root sites', all(sum(tally[n].get(k, 0) for k in (1, 2, 3, 4)) == n * S[n]
                                              for n in SH))

# Nonbacktracking series to a neighbor: F_i(x) = (1-x^2) y^{2i} q_i/(20x),
# y = 20x/(1+19x^2).  Check its power series against the direct counts.


def series_mul(u, v, D):
    w = [Fr(0)] * (D + 1)
    for i, x in enumerate(u):
        if x:
            for j, y in enumerate(v[:D + 1 - i]):
                w[i + j] += x * y
    return w


D = 13
inv = [Fr(0)] * (D + 1)                          # 1/(1+19x^2)
for k in range(0, D + 1, 2):
    inv[k] = Fr((-19) ** (k // 2))
yser = [Fr(0)] + [20 * v for v in inv[:D]]       # 20x/(1+19x^2)
B_ser = [Fr(0)] * (D + 1)
ypow = [Fr(1)] + [Fr(0)] * D
for i in range(1, D // 2 + 2):
    ypow = series_mul(series_mul(ypow, yser, D), yser, D)
    term = series_mul([Fr(1), 0, Fr(-1)], ypow[1:] + [Fr(0)], D)   # (1-x^2) y^{2i}/x
    for k in range(D + 1):
        B_ser[k] += term[k] * qex[i] / 20
check('generating function: x^n coefficients equal recounted NB walks to e, n <= 9',
      all(B_ser[n] == NB.get(n, 0) for n in range(1, 10)), str([B_ser[n] for n in (1, 3, 5, 7, 9)]))
NB11 = B_ser[11]

# Logarithmic derivatives at x = p, from the factor structure of F_i.


def logder(poly, x):
    """For b(x)=sum poly[k] x^k return (L log b, L^2 log b) at x, L = x d/dx."""
    b = sum(cf * x ** k for k, cf in enumerate(poly))
    b1 = sum(k * cf * x ** k for k, cf in enumerate(poly))      # L b
    b2 = sum(k * k * cf * x ** k for k, cf in enumerate(poly))  # L^2 b
    return b1 / b, b2 / b - (b1 / b) ** 2


l_a, L_a = logder([1, 0, -1], p)          # 1 - x^2
l_x, L_x = Fr(1), Fr(0)                   # x
l_c, L_c = logder([1, 0, 19], p)          # 1 + 19x^2
# F_i = (1-x^2) x^{2i-1} (1+19x^2)^{-2i} 20^{2i-1} q_i
ell0, ell1 = l_a - l_x, 2 * l_x - 2 * l_c          # ell_i = ell0 + ell1 i
Lell0, Lell1 = L_a, -2 * L_c                        # L ell_i = Lell0 + Lell1 i
F_over_q = (1 - p * p) / (20 * p)                   # y(p) = 1
check('y(p) = 1 and F_i(p) = (18/19) q_i', 20 * p / (1 + 19 * p * p) == 1 and F_over_q == Fr(18, 19))
check('ell_i = (324i-181)/180 and L ell_i = -361/32400 - 19i/50 (stated)',
      (ell0, ell1, Lell0, Lell1) == (Fr(-181, 180), Fr(324, 180), Fr(-361, 32400), Fr(-19, 50)))
# ordinary-walk expansion a/(1-y lambda): length multiplier (L log y) k + L log a
lam_k = 1 - l_c                         # L log y = 1 - L log(1+19x^2)
lam_0 = l_a - l_c                       # L log a
check('ordinary-walk length multiplier 9k/10 - 19/180 (stated)',
      (lam_k, lam_0) == (Fr(9, 10), Fr(-19, 180)))

NS = 4096


def tail_sum(g0, g1, g2, N):
    """Upper bound of sum_{i>N} 7 |g0 + g1 i + g2 i^2| / i^5."""
    return 7 * (abs(g0) / (4 * N ** 4) + abs(g1) / (3 * N ** 3) + abs(g2) / (2 * N ** 2))


def nonneg_beyond(g0, g1, g2, N):
    m = N + 1
    return (g2 > 0 or (g2 == 0 and g1 >= 0)) and g0 + g1 * m + g2 * m * m >= 0 and 2 * g2 * m + g1 >= 0


def nb_total(f, N=NS):
    """Enclosure of sum_n NB_n p^n f(n) over all n >= 1, f = (f0, f1, f2) for
    f0 + f1 n + f2 n^2, via sum_i F_i [f0 + f1 ell_i + f2 (ell_i^2 + L ell_i)]."""
    f0, f1, f2 = map(Fr, f)
    # multiplier as a quadratic in i
    g0 = f0 + f1 * ell0 + f2 * (ell0 ** 2 + Lell0)
    g1 = f1 * ell1 + f2 * (2 * ell0 * ell1 + Lell1)
    g2 = f2 * ell1 ** 2
    lo = hi = Fr(0)
    for i in range(1, N + 1):
        m = g0 + g1 * i + g2 * i * i
        if m >= 0:
            lo += m * qlo[i]
            hi += m * qhi[i]
        else:
            lo += m * qhi[i]
            hi += m * qlo[i]
    tl = tail_sum(g0, g1, g2, N)
    lo, hi = F_over_q * lo, F_over_q * (hi + tl)
    if not nonneg_beyond(g0, g1, g2, N):
        lo -= F_over_q * tl
    return Iv(lo, hi)


def short_sum(counts, f, ns):
    f0, f1, f2 = f
    return sum(counts[n] * p ** n * (f0 + f1 * n + f2 * n * n) for n in ns)


def majorant(f):
    """Enclosure of the dominating detour measure moment: simple counts for
    n <= 9 and nonbacktracking counts for odd n >= 11."""
    f0, f1, f2 = f
    assert all(f0 + f1 * n + f2 * n * n >= 0 for n in range(11, 200)) and f2 >= 0
    tail = nb_total(f) - short_sum(NB, f, [1] + SH)
    return short_sum(S, f, SH) + tail, tail


Bm, W0 = majorant((1, 0, 0))
Lm, W1 = majorant((0, 1, 0))
Zm, _ = majorant((0, Fr(-1, 2), Fr(1, 2)))
N2m, W2 = majorant((0, 0, 1))
cnt11 = Counter()
canonical_walks(11, False, True, lambda path, m: cnt11.update({'N': m}))
check('direct NB count n=11 equals the series coefficient', cnt11['N'] == 20 * NB11, f'NB_11 = {NB11}')
a_ex = [closed_exact(n) for n in range(8)]


def Dstar(n):
    return sum((-19) ** k * comb(n - k, k) * a_ex[n // 2 - k] for k in range(n // 2 + 1))


Cst_ = {n: Dstar(n) - Dstar(n - 2) for n in range(2, 13, 2)}
check('closed-NB formula (C*_{n+1} + 19 C*_{n-1})/20 gives the NB counts, n = 3..11',
      all((Cst_[n + 1] + 19 * Cst_[n - 1]) == 20 * (NB11 if n == 11 else NB[n]) for n in (3, 5, 7, 9, 11)))
Gam = Fr(18, 19) ** 4 * (sum(comb(2 * i + 1, 3) * qhi[i] for i in range(1, NS + 1)) + Fr(28, 3 * NS))
print(f'walk moments: B <= {bil(Bm.hi)}  L <= {bil(Lm.hi)}  Z <= {bil(Zm.hi)}  Gamma <= {bil(Gam)} (billionths)')
print(f'   lower ends: B >= {bil_dn(Bm.lo)}  L >= {bil_dn(Lm.lo)}  Z >= {bil_dn(Zm.lo)}')

# -------------------------------------- starting parameter: m, v, w, rho, chi, R, b
T = Bm.hi + Lm.hi
check('2pT < 1 + p', 2 * p * T < 1 + p)
m = (1 - p) * T / (1 + p - 2 * p * T)
v = (1 + p * m) / (1 + p)
w = 2 * v - 1
rho = (1 - p) * m + p * m * m + (1 + p) ** 2 * w * (w * Zm.hi + v * Lm.hi)
chi_lo = 19 / (9 * m + 10 * w * Bm.hi)
alpha = (1 - p) / (1 + p) ** 2
R_lo = alpha * (1 - rho)
s0 = 1 - (1 - p ** 3) ** 18
om = 2 * s0 / (1 + p1 + (1 - p1) * s0)
b = r * alpha * (1 - (1 - p1) * om - p1 * om * om)
print(f'start: T <= {bil(T)} v <= {bil(v)} rho <= {bil(rho)} chi >= {bil_dn(chi_lo)}'
      f' R >= {bil_dn(R_lo)} b = {float(b):.12f}')


# Three-state count of walks without reversal or square closure, chi <= 1273/3.
def no_square_count(n):
    tot = 0

    def go(steps, k, left):
        nonlocal tot
        if left == 0:
            tot += perm(10, k) * 2 ** k
            return
        for ax in range(min(k + 1, 10)):
            for s in ((1, -1) if ax < k else (1,)):
                st = (ax, s)
                if steps and steps[-1] == (ax, -s):
                    continue
                if len(steps) >= 3:
                    x, y, z = steps[-3:]
                    if z == (x[0], -x[1]) and y[0] != x[0] and st == (y[0], -y[1]):
                        continue
                go(steps + [st], max(k, ax + 1), left - 1)
    go([], 0, n)
    return tot


U = [[1, 18, 0], [1, 17, 1], [1, 17, 0]]
vec = [20, 360, 0]
ok = True
for n in range(2, 8):
    ok &= no_square_count(n) == sum(vec)
    vec = [sum(vec[a] * U[a][bb] for a in range(3)) for bb in range(3)]
check('transfer matrix (1 18 0; 1 17 1; 1 17 0) reproduces direct counts, lengths 2..7', ok)
# solve w = 1 + p U w exactly (3x3 Cramer)
Mx = [[(1 if i == j else 0) - p * U[i][j] for j in range(3)] for i in range(3)]


def det3(A):
    return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))


dM = det3(Mx)
ws = [det3([[1 if jj == col else Mx[ii][jj] for jj in range(3)] for ii in range(3)]) / dM for col in range(3)]
check('positive solution of w = 1 + pUw (so pU contracts)', all(x > 0 for x in ws), str([str(x) for x in ws]))
chi_hi = 1 + 20 * p + p * p * (20 * ws[0] + 360 * ws[1])
check('chi <= 1273/3', chi_hi == Fr(1273, 3), str(chi_hi))
check('subcritical slightly above p0: U(10026,10000,9500) < (4000/211)(...)',
      all(sum(U[i][j] * cv for j, cv in enumerate((10026, 10000, 9500))) * 211 < 4000 * cv0
          for i, cv0 in enumerate((10026, 10000, 9500))) and Fr(211, 4000) > p)
check('window 20(p1-p0) b chi0 > 1', 20 * (p1 - p) * b * chi_lo > 1,
      f'> {bil_dn(20 * (p1 - p) * b * chi_lo)} billionths')
check('chi lower bound below the upper bound', chi_lo < chi_hi)

# ---------------------------------------------------------- distance caps
NL = 512
mlen = lambda k: lam_k * k + lam_0          # noqa: E731
m2 = l2 = m3 = l3 = Fr(0)
vprime_ok = True
for i in range(1, NL + 1):
    # v'_i = (10/9)((1+1/(2i+1)) q_{i+1} - q_i/10)   (2i steps to e1+e2)
    av, bv = Fr(10, 9) * (1 + Fr(1, 2 * i + 1)), Fr(10, 9) / 10
    # w'_i = (5/4)((1+1/i) v'_i - q_i/5)             (2i-1 steps to e1+e2+e3)
    aw, bw = Fr(5, 4) * (1 + Fr(1, i)) * av, Fr(5, 4) * ((1 + Fr(1, i)) * bv + Fr(1, 5))
    vi = av * qhi[i + 1] - bv * qlo[i]
    wi = aw * qhi[i + 1] - bw * qlo[i]
    vprime_ok &= vi <= qlo[i] and wi <= qlo[i]
    m2 += vi
    l2 += mlen(2 * i) * vi
    m3 += wi
    l3 += mlen(2 * i - 1) * wi
check("v'_i, w'_i <= q_i for i <= 512 (stated for all i)", vprime_ok)
m2 = F_over_q * (m2 + tail_sum(1, 0, 0, NL))
m3 = F_over_q * (m3 + tail_sum(1, 0, 0, NL))
l2 = F_over_q * (l2 + tail_sum(0, 2 * lam_k, 0, NL))
l3 = F_over_q * (l3 + tail_sum(0, 2 * lam_k, 0, NL))
l4 = l3 + lam_k * m3
G2 = (Fr(18, 19) ** 2 * sum(Fr(2 * i * (2 * i + 1), 6) * qhi[i] for i in range(1, NL + 1))
      + Fr(7, 2 * NL ** 2))

# Small-time checks of the walk formulas and of the maximality claims.
KW = 20


def bconv(u, w_, K=KW):
    return [sum(comb(k, j) * u[j] * w_[k - j] for j in range(k + 1)) for k in range(K + 1)]


def one_axis(m_, K=KW):
    return [comb(k, (k + m_) // 2) if k >= m_ and (k - m_) % 2 == 0 else 0 for k in range(K + 1)]


ZP = [[1] + [0] * KW]
for _ in range(10):
    ZP.append(bconv(ZP[-1], one_axis(0)))


def walks_to(y, K=KW):
    """Number of k-step walks 0 -> y in Z^10, k <= K (binomial convolution)."""
    nz = [abs(x) for x in y if x]
    seq = ZP[10 - len(nz)]
    for m_ in nz:
        seq = bconv(seq, one_axis(m_))
    return seq


def classes(K):
    out = []

    def rec(left, maxp, acc):
        out.append(tuple(acc) + (0,) * (10 - len(acc)))
        if len(acc) == 10:
            return
        for x in range(min(left, maxp), 0, -1):
            rec(left - x, x, acc + [x])
    rec(K, K, [])
    return out


e12 = walks_to((1, 1))
e123 = walks_to((1, 1, 1))
e0 = walks_to(())
e1 = walks_to((1,))
formula_ok = True
for i in range(1, KW // 2):
    vi = Fr(10, 9) * ((1 + Fr(1, 2 * i + 1)) * qex[i + 1] - qex[i] / 10)
    wi = Fr(5, 4) * ((1 + Fr(1, i)) * vi - qex[i] / 5)
    formula_ok &= vi == Fr(e12[2 * i], 20 ** (2 * i)) and wi == Fr(e123[2 * i - 1], 20 ** (2 * i - 1))
check("v'_i, w'_i formulas equal direct walk counts, i < 10", formula_ok)
maxok = True
for y in classes(KW):
    d1 = sum(y)
    if d1 == 0:
        continue
    cnt = walks_to(y)
    for k in range(KW + 1):
        if (k - d1) % 2:
            continue
        maxok &= cnt[k] <= (e0[k] if k % 2 == 0 else e1[k])
        if d1 >= 2 and k % 2 == 0:
            maxok &= cnt[k] <= e12[k]
        if d1 >= 3 and k % 2 == 1:
            maxok &= cnt[k] <= e123[k]
check(f'maximality at (1,1), (1,1,1), 0 and e1 over all displacements, k <= {KW}', maxok,
      f'{len(classes(KW))} classes')

# Displacement sum: subtract degenerate arm pairs of total length 2 and 4.
nbw = {}                    # NB walks from 0 by endpoint, lengths 0..4
frontier = {(ORIGIN, None): 1}
nbw[0] = Counter({ORIGIN: 1})
for L_ in range(1, 5):
    nxt = Counter()
    for (x, last), mlt in frontier.items():
        for ax in range(10):
            for s in (1, -1):
                if last == (ax, -s):
                    continue
                y = x[:ax] + (x[ax] + s,) + x[ax + 1:]
                nxt[(y, (ax, s))] += mlt
    frontier = nxt
    nbw[L_] = Counter()
    for (x, _), mlt in nxt.items():
        nbw[L_][x] += mlt


def pair_sum(sz):
    return sum(nbw[a_][z] * nbw[sz - a_][z] * sum(t * t for t in z)
               for a_ in range(sz + 1) for z in nbw[a_] if z in nbw[sz - a_])


sq_cycles = 20 * tally[3]['sq']      # rooted directed squares, marked squared distances
check('degenerate pair corrections are 20 (length 2) and 800 (length 4)',
      pair_sum(2) == 20 and pair_sum(4) - sq_cycles == 800,
      f'{pair_sum(2)}, {pair_sum(4)} - {sq_cycles}')
G2 = (G2 - pair_sum(2) * p ** 2 - (pair_sum(4) - sq_cycles) * p ** 4) / (20 * p)
print(f'distance caps: m2 <= {bil(m2)} l2 <= {bil(l2)} m3 <= {bil(m3)} l3 <= {bil(l3)}'
      f' l4 <= {bil(l4)} G2 <= {bil(G2)}')

# ----------------------------------------------------- marked cycle sums
cap = {1: (Bm.hi, Lm.hi), 2: (m2, l2), 3: (m3, l3), 4: (m3, l4)}
pp = p * p
check('L > 2B on the enclosure (chord products increase in both moments)', Lm.lo > 2 * Bm.hi)
check('t1 >= t3 in both columns', Bm.hi >= m3 and Lm.hi >= l3)


def cycle_sum(col, wt):
    """<wt(n) x per-mark cost> with column col (0: i_o, 1: h*_o), wt=(c0,d0)."""
    c0, d0 = wt
    kk = col + 1
    short = Fr(0)
    for n in SH:
        tl = tally[n]
        per = sum(tl.get(k, 0) * cap[k][col] for k in (1, 2, 3, 4)) - 2 * kk * pp * S[n]
        short += (c0 + d0 * n) * p ** n * per
    t1, t2, t3 = cap[1][col], cap[2][col], cap[3][col]
    a1 = 2 * (t1 - t3) - 2 * kk * pp + (t3 - t2) / 2
    b1 = (t2 + t3) / 2
    assert all((c0 + d0 * n) * (a1 + b1 * n) >= 0 for n in range(11, 300, 2)) and b1 > 0 and d0 >= 0
    tail = c0 * a1 * W0 + (d0 * a1 + c0 * b1) * W1 + d0 * b1 * W2
    return short + tail.hi + (t1 - t3) * chord_tail(wt)


def chord_short(wt):
    c0, d0 = wt
    return sum((c0 + d0 * n) * p ** n * (tally[n].get(1, 0) - 2 * S[n]) for n in SH)


def chord_tail(wt):
    """Chords on cycles n >= 11 by splitting into two detours, lengths a+b = n+1."""
    c0, d0 = wt
    B_, L_ = Bm.hi, Lm.hi            # increasing in both on the enclosure
    full = (c0 - d0) * B_ * B_ + d0 * 2 * L_ * B_
    sh = sum((c0 + d0 * (x + y - 1)) * S[x] * S[y] * p ** (x + y) for x in SH for y in SH if x + y <= 10)
    return (full - sh) / p


I1, In, Inm1 = (cycle_sum(0, wt) for wt in ((1, 0), (0, 1), (-1, 1)))
H1, Hnm1 = (cycle_sum(1, wt) for wt in ((1, 0), (-1, 1)))
C1, Cn = (chord_short(wt) + chord_tail(wt) for wt in ((1, 0), (0, 1)))

As = 10 * p * (1 - p) ** 2
Bs = 20 * p * (1 - p)
Fs = As * Lm.hi + Bs * Bm.hi
Es = 2 * Fs + As * (In / p + Cn) + Bs * (I1 / p + C1)
Ps = Fs + Fr(21, 2) * (Es - 2 * Fs)
first = v * (As * (Hnm1 + I1) + Bs * H1)
triple = As * (H1 + Inm1 + p * Cn) / (60 * p)
multi = Ps * pp * (m2 + l2)
detour = Es * (Lm.hi + Bm.hi) / 20
eps = first + triple + multi + detour
dst = As * G2 * (1 + 20 * pp / (1 - pp)) + (40 * As * G2 * (Lm.hi + Bm.hi) + 2 * G2 * Es) / 20
Ks = Bs * (1 + Bm.hi)
print(f'defect: first {bil(first)} triple {bil(triple)} multi {bil(multi)} detour {bil(detour)}'
      f'  eps <= {bil(eps)} d <= {bil(dst)} K <= {bil(Ks)}')
check('20p - d* > 0', 20 * p - dst > 0)

# --------------------------------------------- weight certificate by Sturm


def padd(u, v_):
    n = max(len(u), len(v_))
    return [(u[i] if i < len(u) else 0) + (v_[i] if i < len(v_) else 0) for i in range(n)]


def pscale(u, s):
    return [s * x for x in u]


def ppow_comp(coefs, inner):
    """sum_j coefs[j] inner(z)^j for a polynomial inner."""
    out, pw = [Fr(0)], [Fr(1)]
    for j in range(max(coefs) + 1):
        if j in coefs:
            out = padd(out, pscale(pw, coefs[j]))
        nw = [Fr(0)] * (len(pw) + len(inner) - 1)
        for a_, x in enumerate(pw):
            for b_, y in enumerate(inner):
                nw[a_ + b_] += x * y
        pw = nw
    return out


def trim(u):
    u = list(u)
    while u and u[-1] == 0:
        u.pop()
    return u


def Pz(sv):
    out = [Fr(0)] * 62
    for j, cj in c.items():
        out[j] += cj * (j - 3)
        out[j + 1] -= cj * j * sv / r
    out[4] -= kappa
    return out


Qz = [Fr(0)] * 32
for j, aj in a_w.items():
    Qz[j] = Fr(aj)
fz = [Fr(1), Fr(-4), Fr(4)]                       # (2z-1)^2
Qf = ppow_comp({j: Fr(aj) for j, aj in a_w.items()}, fz)
Ez = [Fr(0)] * 62
for j, cj in c.items():
    Ez[j + 1] += j * cj / r


def peval(u, x):
    s = Fr(0)
    for cf in reversed(u):
        s = s * x + cf
    return s


def sturm_roots(f, lo, hi):
    """Number of distinct real roots of f in (lo, hi]."""
    f = trim(f)
    seq = [f, trim([k * f[k] for k in range(1, len(f))])]
    while len(seq[-1]) > 1:
        a_, b_ = seq[-2][:], seq[-1]
        while len(a_) >= len(b_):
            q_ = a_[-1] / b_[-1]
            sh = len(a_) - len(b_)
            for k in range(len(b_)):
                a_[sh + k] -= q_ * b_[k]
            a_ = trim(a_)
            if not a_:
                break
        if not a_:
            break
        den = 1
        for x in a_:
            den = den * x.denominator // gcd(den, x.denominator)
        ints = [int(-x * den) for x in a_]
        g = 0
        for x in ints:
            g = gcd(g, x)
        seq.append([Fr(x // g) for x in ints])

    def var(x):
        vals = [peval(u, x) for u in seq]
        vals = [t_ for t_ in vals if t_ != 0]
        return sum(1 for a_, b_ in zip(vals, vals[1:]) if (a_ > 0) != (b_ > 0))
    return var(lo) - var(hi)


def positive_on(f, lo, hi, low_order=0):
    f = trim(f)
    assert all(x == 0 for x in f[:low_order])
    g = f[low_order:]
    return peval(g, lo) > 0 and peval(g, hi) > 0 and sturm_roots(g, lo, hi) == 0


Q1024 = pscale(Qz, Fr(-1, 1024))
check('(7a) P(z,1) - Q(z)/1024 > 0 on (0,1/2] (after z^4), Q(f(z)) = 0 there',
      Qz[0] == 0 and positive_on(padd(Pz(1), Q1024), Fr(0), Fr(1, 2), 4))
check('(7a) P(z,1) + Q((2z-1)^2) - Q(z)/1024 > 0 on [1/2,1]',
      positive_on(padd(padd(Pz(1), Qf), Q1024), Fr(1, 2), Fr(1)))
check('(7b) P(z,9/10) - Q(z)/1024 > 0 on (0,19/20] (after z^4)',
      positive_on(padd(Pz(Fr(9, 10)), Q1024), Fr(0), Fr(19, 20), 4))
check('(7c) E(z) - 6Q((2z-1)^2) > 0 on [1/2,1] (and E >= 0 = 6Q(0) below)',
      positive_on(padd(Ez, pscale(Qf, -6)), Fr(1, 2), Fr(1)))
check('mu^2 >= lambda^2(1-6(1-lambda)) identity (4l-3)^2 - l^2(6l-5) = 3(1-l)^2(3-2l)',
      all((4 * x - 3) ** 2 - x * x * (6 * x - 5) == 3 * (1 - x) ** 2 * (3 - 2 * x)
          for x in (Fr(k, 7) for k in range(8))))

# ------------------------------------------------- higher terms and (9)
allow = lambda X: Fr(kappa, 3 * c4) * X * b * (R_lo - b)  # noqa: E731
QTOP = qU[NQ]


def price(X, Xp, K_, e_, d_):
    """Upper bound of chi^4 sum_{j>4} (c_j/c4) int lambda^2 h^j on X <= chi <= Xp."""
    z = (K_ + e_ * X) / (K_ + (e_ + 20 * p - d_) * X)
    assert 0 < z < 1
    with localcontext(UP):
        y2 = dec(1 - z, UP) ** 2
        zd = dec(z, UP)
        total = Decimal(0)
        for j, cj in higher.items():
            s_, tj = Decimal(0), Decimal(1)
            for i in range(1, NQ + 1):
                s_ += qU[i] * tj
                tj = tj * ((2 * i + j - 1) * (2 * i + j - 2)) / ((2 * i) * (2 * i - 1)) * y2
            total += Decimal(cj) / c4 * (zd ** j * s_ + QTOP)
        return Fr(total * dec(Xp, UP) ** 4)


def grid(start, top):
    X = start
    cells = []
    while X < top:
        if X < 125:
            Xn = X + Fr(1, 5)
        elif X < 150:
            Xn = X + Fr(3, 2)
        else:
            Xn = X + Fr(floor(10 * X / 30), 10)
        cells.append((X, Xn))
        X = Xn
    return cells


t = time.process_time()
start = Fr(floor(10 * chi_lo), 10)
cells = grid(start, chi_hi)
worst, worst_cell, cell_ok, min_gap = Fr(0), None, True, None
for X, Xp in cells:
    pr = price(X, Xp, Ks, eps, dst)
    gap = allow(max(X, chi_lo)) - (Gam + pr)
    cell_ok &= gap > 0
    min_gap = gap if min_gap is None else min(min_gap, gap)
    if pr > worst:
        worst, worst_cell = pr, (X, Xp)
full = Gam + worst
check(f'(9) on every one of {len(cells)} cells: Gamma + higher(cell) < allowance(cell lower end)',
      cell_ok, f'smallest cell gap {bil_dn(min_gap)} billionths, {time.process_time() - t:.1f} CPU s')
check('(9) in the paper form: Gamma + max higher < allowance at chi_0', full < allow(chi_lo),
      f'{bil(Gam)} + {bil(worst)} = {bil(full)} < {bil_dn(allow(chi_lo))} billionths, '
      f'worst cell [{float(worst_cell[0])}, {float(worst_cell[1])}]')
print(f'margin certified (allowance at chi_0 minus full left side): >= {bil_dn(allow(chi_lo) - full)} billionths')

print(f'total CPU {time.process_time() - T0:.1f} s')
if FAILED:
    print('REJECT:', ', '.join(FAILED))
    sys.exit(1)
print('PASS')
