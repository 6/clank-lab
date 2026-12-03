"""Exact cross-check of the two minors of Section 3 of the paper.

Unlike verify_rank.py, which works modulo 101 throughout, this program
computes the tangent matrix D over the integers by multilinearity of the
determinant (no cofactors), the minor Delta(f0) = det D_B exactly, and the
normals n_q and the constraint matrix M over the rationals. It checks that
M annihilates the cofactor vector of f0 exactly, then reduces M modulo 101
and evaluates det M_{I,J}. Index sets are the intervals printed in the paper.
Standard library only.
"""

from fractions import Fraction

P = 101
F0 = [69, 5, 28, 45, 49, 3, 24, 70, 54, 47, 7, 24, 94, 95, 33, 71, 38, 1, 28,
      80, 2]
PAIRS = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]


def interval(*parts):
    out = []
    for part in parts:
        out.extend(range(part[0], part[-1] + 1))
    return out


B = interval((0, 17), (19,), (20,), (27,))
I = interval((0, 26), (34, 60), (68, 94), (102, 103), (204, 230), (238, 264),
             (272, 273), (374, 400), (408,))
J = interval((0, 166))


def monomials(e):
    return [(a, b, e - a - b) for a in range(e + 1) for b in range(e - a + 1)]


def mul(p, q):
    out = {}
    for (a, b, c), x in p.items():
        for (d, e, f), y in q.items():
            key = (a + d, b + e, c + f)
            out[key] = out.get(key, 0) + x * y
    return out


def add(p, q, sign=1):
    out = dict(p)
    for key, value in q.items():
        out[key] = out.get(key, 0) + sign * value
    return out


def second_partial(poly, i, j):
    out = {}
    for mono, value in poly.items():
        m = list(mono)
        value *= m[i]
        m[i] -= 1
        value *= m[j]
        m[j] -= 1
        if value:
            out[tuple(m)] = out.get(tuple(m), 0) + value
    return out


def hessian(poly):
    return [[second_partial(poly, i, j) for j in range(3)] for i in range(3)]


def det3(m):
    out = {}
    for (a, b, c), s in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1),
                         ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)):
        out = add(out, mul(mul(m[0][a], m[1][b]), m[2][c]), s)
    return out


def coefficient_vector(poly, basis):
    return [poly.get(m, 0) for m in basis]


def bareiss(rows):
    m = [r[:] for r in rows]
    n, sign, prev = len(m), 1, 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap = next(r for r in range(k + 1, n) if m[r][k])
            m[k], m[swap] = m[swap], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return sign * m[n - 1][n - 1]


def det_mod(rows, p):
    m = [[x % p for x in r] for r in rows]
    n, det = len(m), 1
    for k in range(n):
        pivot = next((r for r in range(k, n) if m[r][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            m[k], m[pivot] = m[pivot], m[k]
            det = -det
        det = det * m[k][k] % p
        inv = pow(m[k][k], -1, p)
        for r in range(k + 1, n):
            if m[r][k]:
                t = m[r][k] * inv % p
                m[r] = [(a - t * b) % p for a, b in zip(m[r], m[k])]
    return det % p


def solve(square, rhs):
    n = len(square)
    m = [[Fraction(x) for x in square[i]] + [Fraction(x) for x in rhs[i]]
         for i in range(n)]
    for c in range(n):
        pivot = next(r for r in range(c, n) if m[r][c])
        m[c], m[pivot] = m[pivot], m[c]
        m[c] = [x / m[c][c] for x in m[c]]
        for r in range(n):
            if r != c and m[r][c]:
                t = m[r][c]
                m[r] = [a - t * b for a, b in zip(m[r], m[c])]
    return [row[n:] for row in m]


def checked_hessian(f):
    h = hessian(f)
    assert any(det3(h).values()), 'F(f0) is zero'
    return h


def zero_hessian_control():
    # (x+y+z)^5 has Hessian determinant zero; the guard above must reject it.
    linear = {(1, 0, 0): 1, (0, 1, 0): 1, (0, 0, 1): 1}
    power = {(0, 0, 0): 1}
    for _ in range(5):
        power = mul(power, linear)
    checked_hessian(power)
    print('control (x+y+z)^5 passed the zero-Hessian guard')


def main():
    quintics, sextics, nonics = monomials(5), monomials(6), monomials(9)
    f0 = {m: c for m, c in zip(quintics, F0)}
    h = checked_hessian(f0)

    # dF_f(u) = sum over k of det(H_f with column k replaced by that of H_u).
    hu = [hessian({u: 1}) for u in quintics]
    D = []
    for g in hu:
        row = {}
        for k in range(3):
            row = add(row, det3([[g[i][j] if j == k else h[i][j]
                                  for j in range(3)] for i in range(3)]))
        D.append(coefficient_vector(row, nonics))

    delta = bareiss([[r[c] for c in B] for r in D])
    print(f'Delta(f0) = det D_B: {abs(delta).bit_length()} bits, '
          f'residue mod {P} = {delta % P}')
    assert delta % P == 75

    free = [q for q in range(len(nonics)) if q not in B]
    x = solve([[r[c] for c in B] for r in D], [[r[q] for q in free] for r in D])
    normals = []
    for t, q in enumerate(free):
        n = [Fraction(0)] * len(nonics)
        n[q] = Fraction(1)
        for s, c in enumerate(B):
            n[c] = -x[s][t]
        assert all(sum(a * b for a, b in zip(r, n)) == 0 for r in D)
        normals.append(n)

    index = {m: k for k, m in enumerate(nonics)}
    M = []
    for g in hu:
        for n in normals:
            row = []
            for i, j in PAIRS:
                for z in sextics:
                    s = sum(c * n[index[m]]
                            for m, c in mul({z: 1}, g[i][j]).items())
                    row.append((2 - (i == j)) * s)
            M.append(row)

    cof = []
    for i, j in PAIRS:
        r, s = [a for a in range(3) if a != i]
        t, u = [a for a in range(3) if a != j]
        entry = add(mul(h[r][t], h[s][u]), mul(h[r][u], h[s][t]), -1)
        cof += [(-1) ** (i + j) * v for v in coefficient_vector(entry, sextics)]
    assert any(cof)
    assert all(sum(a * b for a, b in zip(r, cof)) == 0 for r in M)
    print(f'M: {len(M)}x{len(M[0])} over Q; M C_f0 = 0 exactly')

    def reduce(v):
        assert v.denominator % P
        return v.numerator * pow(v.denominator, -1, P) % P

    minor = det_mod([[reduce(M[r][c]) for c in J] for r in I], P)
    print(f'det M_IJ ({len(I)} rows) mod {P} = {minor}')
    assert minor == 61
    print('Both minors agree with the paper.')


if __name__ == '__main__':
    import sys
    if sys.argv[1:] == ['--zero-hessian-control']:
        zero_hessian_control()
    else:
        main()
