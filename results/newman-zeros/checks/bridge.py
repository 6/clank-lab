"""Development check of the local insertion rule and constrained departures.

The linear maps here depend only on the table. No eigenvalue calculation,
floating-point test or matrix-polynomial interpolation is used.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("requires assertions")


def numerator(a, x):
    s = list(map(int, a+x))
    return [u-(s[i-len(x)] if i >= len(x) else 0) for i, u in enumerate(s)]


def basis(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def combine(coeff, vectors):
    assert len(coeff) == len(vectors)
    return [sum(c*x for c, x in zip(coeff, col)) for col in zip(*vectors)]


# On template 15 we require x[24] - x[25] + x[27] - x[28] = 0.
# Every vector satisfying this has a unique representation by the other entries.
def constrained(n, cut):
    x = basis(n-1)
    x.insert(cut, combine([1, 0, -1, 1], x[cut:cut+4]))
    return x


def insertion(q, m):
    """Integer matrix sending x[24:32] to the m newly inserted entries."""
    g = len(q)-1
    u = basis(8)[:g]
    assert abs(q[-1]) == 1 and g <= 8
    for i in range(m):
        u.append(combine([-q[-1]*c for c in q[:-1]], u[i:i+g]) if g else [0]*8)
    return u[:m]


def local_matrix(x, a, b):
    n = len(x[0])
    result = [[0]*n for _ in range(n)]
    for i in range(len(x)-8):
        for sign, coeff in ((1, a), (-1, b)):
            u = combine(coeff, x[i:i+len(coeff)])
            for j, t in enumerate(u):
                if t:
                    for l, s in enumerate(u):
                        result[j][l] += sign*t*s
    return result


def local_test(r, row):
    a, x, b, y, L, q = row.split()
    A, B = numerator(a, x), numerator(b, y)
    assert max(len(A), len(B)) <= 9
    # Free coordinates are the old entries 16..31 (except 24 on row 15).
    v = constrained(16, 8) if r == 15 else basis(16)
    W = insertion(list(map(int, q.split(','))), int(L))
    z = v[:8]+[combine(w, v[8:]) for w in W]+v[8:]
    if r == 15:
        assert not any(combine([1, -1, 0, 1, -1], z[8:13]))
    assert local_matrix(z, A, B) == local_matrix(v, A, B), r


def determinant(a):
    old = sign = 1
    n = len(a)
    for i in range(n-1):
        if not a[i][i]:
            k = next((k for k in range(i+1, n) if a[k][i]), None)
            if k is None:
                return 0
            a[i], a[k] = a[k], a[i]
            sign = -sign
        pivot = a[i][i]
        for row in a[i+1:]:
            t = row[i]
            for j in range(i+1, n):
                row[j], rem = divmod(pivot*row[j]-t*a[i][j], old)
                assert not rem
        old = pivot
    return sign*a[-1][-1]


def restricted(a, b):
    """Compute the normalized form on the guard hyperplane directly."""
    n = len(a)
    a = [u-(a[i-2] if i >= 2 else 0) for i, u in enumerate(a)]
    b = [u-(b[i-2] if i >= 2 else 0) for i, u in enumerate(b)]
    H = [[0]*n for _ in range(n)]
    for i, u in enumerate(a):
        for j, v in enumerate(a):
            H[i][j] = (H[i-1][j-1] if i*j else 0)+u*v-b[i]*b[j]
    # Apply the two sides of the substitution without dense products.
    for d, c in enumerate((1, 0, -1, 1), 25):
        H[d] = [v+c*u for u, v in zip(H[24], H[d])]
    for row in H:
        for d, c in enumerate((1, 0, -1, 1), 25):
            row[d] += c*row[24]
        del row[24]
    del H[24]
    return H


def departures(k, a, b, counts):
    c = len(a)-k
    if c and determinant(restricted(a, b)) <= 0:
        counts[c] += 1
        return
    assert c < 16
    for u, v in product(range(2), repeat=2):
        if c or (u, v) != (1-k%2,)*2:
            departures(k, a+[u], b+[v], counts)


if __name__ == "__main__":
    rows = Path(sys.argv[1]).read_text().splitlines()
    assert len(rows) == 22
    for r, row in enumerate(rows):
        local_test(r, row)
    print("22 local identities")
    assert rows[15].split()[:5] == ["1101", "10", "1010", "10", "6"]
    for k in range(56, 62):
        a = [1, 1, 0, 1]+[1-i%2 for i in range(4, k)]
        b = [1-i%2 for i in range(k)]
        h = restricted(a, b)
        assert determinant([row[:2] for row in h[:2]]) == -1
        assert determinant([row[:6] for row in h[:6]]) == 11
        counts = Counter()
        departures(k, a, b, counts)
        print(k, counts)
