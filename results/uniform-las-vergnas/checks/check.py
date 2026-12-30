"""Verify the finite data for the recursive rank-53 flag construction.

No solver or external packages. Bits of a mask follow increasing labels.
A bit set in profile[k] is permission, not evidence of existence.
"""
from itertools import combinations
from pathlib import Path
import sys


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def seed(path):
    a = [0]*4096
    with open(path) as src:
        require(next(src).split() == ['4', '13'], 'expected rank 4 on 13')
        for line in src:
            x, y, z, t, sign = line.split()
            x, y, z, t = map(int, [x, y, z, t])
            require(0 <= x < y < z < t <= 12 and sign in ('+', '-'), 'bad record')
            s = (1 << x) | (1 << y) | (1 << z)
            if t != 12:
                s |= 1 << t
            require(a[s] == 0, 'duplicate')
            a[s] = 1 if sign == '+' else -1
    for s in range(4096):
        if 3 <= s.bit_count() <= 4:
            require(a[s] != 0, 'missing basis')
        elif s.bit_count() > 4:
            a[s] = a[s & (s-1)]
    for s in reversed(range(4096)):
        if s.bit_count() < 3:
            e = (s+1) & ~s
            a[s] = (-1)**((s//e).bit_count()) * a[s | e]
    return a


def gp(a):
    """Every GP cross involving infinity (pairs of adjacent rows), and every
    ordinary GP cross (a single row). Repeated T-sort signs cancel."""
    n = len(a).bit_length()-1
    count = 0
    for s in range(1 << n):
        available = [1 << i for i in range(n) if not s >> i & 1]
        for i, j, k, l in combinations(available+[0], 4):
            p = a[s|i|j]*a[s|k|l]
            q = -a[s|i|k]*a[s|j|l]
            r = a[s|i|l]*a[s|j|k]
            require(abs(p+q+r) == 1, f'GP at {s} with {i},{j},{k},{l}')
            count += 1
    return count


def entries(a, s):
    bits = [1 << i for i in range(len(a).bit_length()-1)]
    return {(x,y): (-1 if x > y else 1)*a[s]*a[s^x^y]*a[s^x]*a[s^y]
            for x in bits if x & s for y in bits if not y & s}


BOTH = frozenset([-1, 1])


def direct(a):
    profile = [set() for _ in range(len(a).bit_length())]
    for s in range(len(a)):
        vals = set(entries(a, s).values())
        if len(vals) <= 1:
            profile[s.bit_count()].update(vals or BOTH)
    return profile


def weights(n, level):
    def c(i, j):
        if level == 1:
            negative = i <= 3
        elif level == 2:
            negative = ((i <= 3) != (j >= 3)) if i+j <= 15 else (i <= 3 or (i <= 12 and j == 23))
        else:
            negative = False
        return -1 if negative else 1
    w = [[1]*(n+1) for _ in range(n+1)]
    for i in range(1, n+1):
        if level == 2:
            w[i][0] = (-1)**(i//2)
        for j in range(1, n+1):
            w[i][j] = c(i, j-1)*w[i-1][j]*w[i][j-1]*w[i-1][j-1]
    if level == 2:
        for i in range(n+1):
            for j in range(n+1):
                w[i][j] *= (-1)**(max(0, i+j-35)//2)
    return w


def merge(a, b, w):
    n, m = len(a)-1, len(b)-1
    out = [set() for _ in range(n+m+1)]
    for i in range(n+1):
        for j in range(m+1):
            for d in BOTH:
                if i and j < m and w[i][j]*w[i-1][j+1]*w[i-1][j]*w[i][j+1] != d:
                    continue
                if j and i < n and -w[i][j]*w[i+1][j-1]*w[i][j-1]*w[i+1][j] != d:
                    continue
                if 0 < i < n and d*w[i-1][j]*w[i+1][j] not in a[i]:
                    continue
                if 0 < j < m and d*w[i][j-1]*w[i][j+1] not in b[j]:
                    continue
                out[i+j].add(d)
    return out


def endpoint(f, w):
    """If all rows at size 5 of G are individually constant, the cross
    blocks force common row values x on the left and y on the right.
    Both sides have outside elements. A missing row group is vacuous."""
    for i in range(6):
        j = 5-i
        x = w[i][j]*w[i-1][j+1]*w[i-1][j]*w[i][j+1] if i else None
        y = -w[i][j]*w[i+1][j-1]*w[i][j-1]*w[i+1][j] if j else None
        if i and x*w[i-1][j]*w[i+1][j] not in f[i]:
            continue
        if j and y*w[i][j-1]*w[i][j+1] not in f[j]:
            continue
        raise ValueError(f'row-constant split at size 5: {i}, {j}')


def sign(a, s, grids):
    """The actual sign oracle. Call with the three grids to evaluate row 53."""
    if not grids:
        return a[s]
    n = len(grids[-1])-1
    u, v = s % (1 << n), s >> n
    return (grids[-1][u.bit_count()][v.bit_count()]
            * sign(a, u, grids[:-1]) * sign(a, v, grids[:-1]))


def show(profile):
    return ''.join('*' if len(v) == 2 else '+' if 1 in v else '-' if v else 'x'
                   for v in profile)


def check(path):
    a = seed(path)
    print('seed GP checks', gp(a))
    h = direct(a)
    print('seed profile', show(h))
    require(not h[3], 'constant D at size 3')
    # Use only the gap, even if more information is available.
    h = [set() if i == 3 else BOTH for i in range(13)]
    f = merge(h, h, weights(12, 1))
    g = merge(f, f, weights(24, 2))
    print('F bound', show(f))
    print('G bound', show(g))
    require(not f[3] and all(-1 not in f[i] for i in range(4, 16)), 'F bound')
    require(all(not g[i] for i in range(3, 16))
            and all(-1 not in g[i] for i in range(16, 38)), 'G bound')
    endpoint(f, weights(24, 2))
    for i in range(6, 48):
        require(all(x == y for x in g[i] for y in g[53-i]), f'open split {i}')
    print('rank 53 on 96, 42 interior and 2 endpoint splits excluded by the block test')


if __name__ == '__main__':
    check(Path(sys.argv[1]))
