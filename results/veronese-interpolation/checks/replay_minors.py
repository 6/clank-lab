#!/usr/bin/env python3
"""Replay the full-size positive minors from certificates.json, using columns and powers of linear forms."""
import itertools
import json
import math
from pathlib import Path


def vector(roots):
    """Ascending coefficients of a monic polynomial, from its elementary symmetric functions."""
    deg = len(roots)
    return [sum(math.prod(-r for r in part) for part in itertools.combinations(roots, deg - j))
            for j in range(deg + 1)]


def powers(x, d, prime):
    zero = (0,) * len(x)
    ans = {zero: 1}
    for _ in range(d):
        temp = {}
        for alpha, weight in ans.items():
            for j, value in enumerate(x):
                lifted = alpha[:j] + (alpha[j] + 1,) + alpha[j+1:]
                temp[lifted] = (temp.get(lifted, 0) + value * weight) % prime
        ans = temp
    return ans


def determinant_by_columns(columns, height, prime):
    echelon, pivot_rows, result = {}, [], 1
    for col in columns:
        while col:
            k = min(col)
            v = col[k]
            if k not in echelon:
                inverse = pow(v, -1, prime)
                echelon[k] = {i: (a * inverse) % prime for i, a in col.items()}
                pivot_rows.append(k)
                result = result * v % prime
                break
            for i, a in echelon[k].items():
                reduced = (col.get(i, 0) - a * v) % prime
                if reduced:
                    col[i] = reduced
                else:
                    col.pop(i, None)
        else:
            return 0
    assert len(pivot_rows) == height
    inversions = sum(a > b for a, b in itertools.combinations(pivot_rows, 2))
    return (-result if inversions % 2 else result) % prime


def check(cert):
    n, d, p = cert["n"], cert["d"], cert["p"]
    ell = n + 1
    t, a = list(range(1, n + d + 1)), list(range(-1, -ell - 1, -1))
    points = [vector(r) for r in itertools.combinations(t, n)] + [
        vector([c for c in a if c != b]) for b in a]
    monomials = sorted(powers([1]*ell, d, p))
    dim, size = len(monomials), len(points)
    # Coefficients of L^d and d*(Y_j)*L^(d-1) convert to the dual
    # monomial-evaluation basis by dividing by the corresponding multinomial.
    inv_mult = []
    for alpha in monomials:
        bi = math.factorial(d) // math.prod(math.factorial(z) for z in alpha)
        inv_mult.append(pow(bi, -1, p))
    power = [powers(x, d, p) for x in points]
    previous = [powers(x, d - 1, p) for x in points]

    def column(c):
        if c < dim**2:
            output, basis = divmod(c, dim)
            beta = monomials[basis]
            result = {k * dim + output: table[beta] * inv_mult[basis] % p
                      for k, table in enumerate(power)}
        else:
            k, j = divmod(c - dim**2, ell)
            table = previous[k]
            result = {}
            for r, alpha in enumerate(monomials):
                if alpha[j]:
                    beta = alpha[:j] + (alpha[j]-1,) + alpha[j+1:]
                    result[k * dim + r] = d * table[beta] * inv_mult[r] % p
        return {i: x for i, x in result.items() if x}

    selected = cert["pivot_columns"]
    assert len(set(selected)) == len(selected) == dim * size
    assert all(0 <= j < dim**2 + size * ell for j in selected)
    value = determinant_by_columns((column(j) for j in selected), dim * size, p)
    assert value and value == cert["column_minor_det_mod_p"]
    return value


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificates.json").read_text())
    for cert in data:
        if cert["mode"] == "valid":
            print(cert["n"], cert["d"], check(cert))
