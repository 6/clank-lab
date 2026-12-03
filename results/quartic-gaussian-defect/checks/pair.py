"""Verify fixed b=8 pair minors by row division and modular Bareiss elimination."""
import hashlib
import itertools
import math
from collections import defaultdict
from functools import cache

import numpy as np

P = 65521
N = 11
B = 8


def require(valid, reason):
    if not valid:
        raise SystemExit(reason)


@cache
def entry(tag, *coordinates):
    name = "gauss4-pair-v1/" + tag + "/" + "/".join(str(i) for i in coordinates)
    raw = hashlib.sha256(name.encode("ascii")).digest()[:4]
    return sum(byte * 256 ** i for i, byte in enumerate(raw)) % P


@cache
def basis(x, y):
    return tuple(m for m in itertools.combinations_with_replacement(range(2 * B), x + y)
                 if sum(i < B for i in m) == x)


@cache
def expand_cube(e):
    poly = {(): 1}
    for _ in range(3):
        product = defaultdict(int)
        for m, c in poly.items():
            for v in range(2 * B):
                product[tuple(sorted((*m, v)))] += c * entry("l", e, v)
        poly = {m: c % P for m, c in product.items()}
    return poly


def without(m, *variables):
    quotient = list(m)
    for v in variables:
        quotient.remove(v)
    return tuple(quotient)


def indices(mask, limit):
    bits = int(mask, 16)
    require(bits >= 0 and bits.bit_length() <= limit, "index mask outside its space")
    return [i for i in range(limit) if bits & (1 << i)]


def fraction_free(a, r):
    """Return determinant of the leading r-square and the trailing Schur complement."""
    sign, previous = 1, 1
    for k in range(r):
        if not a[k, k]:
            options = np.flatnonzero(a[k + 1:r, k])
            if not len(options):
                return 0, None
            j = k + 1 + int(options[0])
            a[[k, j]] = a[[j, k]]
            sign = -sign
        pivot = int(a[k, k])
        rest = a[k + 1:, k + 1:]
        numerator = pivot * rest - np.outer(a[k + 1:, k], a[k, k + 1:])
        rest[:] = (numerator * pow(previous, -1, P)) % P
        previous = pivot
    return sign * previous % P, a[r:, r:] * pow(previous, -1, P) % P


def block(s, x, y, duplicate):
    rows = basis(x, y)
    residual = basis(x - 1, y - 1)
    ideal_count = N * len(residual)
    rank = ideal_count - (math.comb(N, 2) if (x, y) == (2, 2) else 0)
    require((s["type"], s["rows"], s["columns"], s["rank"]) ==
            (f"{x}{y}", len(rows), ideal_count, rank), "invalid block dimensions")
    first = indices(s["pivot_rows"], len(rows))
    extra = indices(s["extra_rows"], len(rows))
    cols = indices(s["pivot_columns"], ideal_count)
    require(len(first) == len(cols) == rank and not set(first).intersection(extra),
            "invalid ideal or extra masks")
    degree = x + y
    h_count = 1 if degree == 3 else 2 * B
    a = np.zeros((len(first) + len(extra), rank + N * h_count), dtype=np.int64)
    ideal = [(e, m) for e in range(N) for m in residual]
    locations = {ideal[c]: j for j, c in enumerate(cols)}
    for r, i in enumerate(first + extra):
        m = rows[i]
        for u in set(v for v in m if v < B):
            for v in set(w for w in m if w >= B):
                h = without(m, u, v)
                for e in range(N):
                    c = locations.get((e, h))
                    if c is not None:
                        a[r, c] = entry("q", e, u, v - B)
        for e in range(N):
            cube = expand_cube(0 if duplicate and e == 1 else e)
            if degree == 3:
                a[r, rank + e] = cube[m]
            else:
                for h in set(m):
                    a[r, rank + e * h_count + h] = cube[without(m, h)]
    det, schur = fraction_free(a, rank)
    require(det == s["pivot_det"] and det != 0, f"{x}{y}: ideal determinant {det}")
    return det, schur


def verify(cert, degree, duplicate):
    expected = N * (2 * B if degree == 4 else 1)
    require((cert["degree"], cert["prime"], cert["mean_rank"], len(cert["blocks"])) ==
            (degree, P, expected, degree - 1), "wrong degree, prime, or number of columns")
    det_product, pieces = 1, []
    for x, s in zip(range(degree - 1, 0, -1), cert["blocks"], strict=True):
        ideal_det, schur = block(s, x, degree - x, duplicate)
        pieces.append(schur)
        det_product = det_product * ideal_det % P
    m = np.vstack(pieces)
    require(m.shape == (expected, expected), "incorrect quotient dimension")
    det, _ = fraction_free(m, expected)
    joint = det * det_product % P
    require(det == cert["quotient_det"] and joint == cert["joint_det"] and joint != 0,
            f"degree {degree}: quotient determinant {det}, joint {joint}, "
            f"expected {cert['quotient_det']}, {cert['joint_det']}")
    print(f"degree {degree}: {expected} independent in the quotient, joint determinant {joint}")
