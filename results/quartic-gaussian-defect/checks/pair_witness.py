"""Find odd-prime minor witnesses for one pair of eight-variable blocks."""
import hashlib
import itertools
import math
import sys
from functools import cache

import numpy as np

P = 65521
B = 8
COUNT = 11


@cache
def coefficient(kind, *indices):
    text = "/".join(map(str, ("gauss4-pair-v1", kind, *indices)))
    return int.from_bytes(hashlib.sha256(text.encode("ascii")).digest()[:4], "little") % P


@cache
def monomials(a, b):
    left = itertools.combinations_with_replacement(range(B), a)
    right = tuple(itertools.combinations_with_replacement(range(B, 2 * B), b))
    return tuple(x + y for x in left for y in right)


@cache
def cube(e):
    out = []
    for m in itertools.combinations_with_replacement(range(2 * B), 3):
        factor = 1 if m[0] == m[2] else (6 if len(set(m)) == 3 else 3)
        value = factor * math.prod(coefficient("l", e, v) for v in m) % P
        out.append((m, value))
    return out


def matrix(a, b, duplicate):
    basis = monomials(a, b)
    rows = {m: i for i, m in enumerate(basis)}
    residual = monomials(a - 1, b - 1)
    ideal_cols = COUNT * len(residual)
    multipliers = [()] if a + b == 3 else [(i,) for i in range(2 * B)]
    m = np.zeros((len(rows), ideal_cols + COUNT * len(multipliers)), dtype=np.int64)
    for e in range(COUNT):
        terms = [(i, B + j) for i in range(B) for j in range(B)]
        values = [coefficient("q", e, i, j - B) for i, j in terms]
        for c, h in enumerate(residual):
            m[[rows[tuple(sorted(h + term))] for term in terms], e * len(residual) + c] = values
        for i, h in enumerate(multipliers):
            c = ideal_cols + e * len(multipliers) + i
            for mon, value in cube(0 if duplicate and e == 1 else e):
                row = rows.get(tuple(sorted(mon + h)))
                if row is not None:
                    m[row, c] = value
    return m, ideal_cols


def eliminate(m, columns):
    """Eliminate the requested leading columns and preserve quotient coordinates below."""
    order = list(range(len(m)))
    pivots = []
    product = 1
    for c in range(columns):
        r = len(pivots)
        live = np.flatnonzero(m[r:, c])
        if not len(live):
            continue
        j = r + int(live[0])
        if j != r:
            m[[r, j]] = m[[j, r]]
            order[r], order[j] = order[j], order[r]
        value = int(m[r, c])
        product = product * value % P
        pivots.append(c)
        lower = r + 1 + np.flatnonzero(m[r + 1:, c])
        if len(lower):
            factors = m[lower, c] * pow(value, -1, P) % P
            m[lower, c:] = (m[lower, c:] - factors[:, None] * m[r, c:]) % P
        if len(pivots) == len(m):
            break
    return order, pivots, product


def sorted_det(indices, product):
    inversions = sum(i > j for i, j in itertools.combinations(indices, 2))
    return product * (-1 if inversions % 2 else 1) % P


def mask(indices):
    return format(sum(1 << i for i in indices), "x")


def certificate(degree):
    matrices = [(a, *matrix(a, degree - a, False)) for a in range(degree - 1, 0, -1)]
    print(f"degree {degree} matrices ready", file=sys.stderr, flush=True)
    blocks, quotients, residual_ids = [], [], []
    total_rows = 0
    for a, m, ncols in matrices:
        order, pivots, product = eliminate(m, ncols)
        r = len(pivots)
        expected = ncols - (55 if (a, degree - a) == (2, 2) else 0)
        if r != expected:
            raise SystemExit(f"ideal rank {r}, expected {expected}")
        blocks.append(dict(type=f"{a}{degree-a}", rows=len(m), columns=ncols, rank=r,
                           pivot_rows=mask(order[:r]), pivot_columns=mask(pivots),
                           pivot_det=sorted_det(order[:r], product)))
        quotients.append(m[r:, ncols:])
        residual_ids.extend(total_rows + i for i in order[r:])
        total_rows += len(m)
    residual = np.vstack(quotients)
    order, pivots, product = eliminate(residual, residual.shape[1])
    rank = len(pivots)
    expected = COUNT * (16 if degree == 4 else 1)
    print(f"ideal ranks {[b['rank'] for b in blocks]}, quotient rank {rank}/{expected}",
          file=sys.stderr, flush=True)
    if rank != expected:
        raise SystemExit("mean columns dependent modulo the ideal")
    ids = [residual_ids[i] for i in order[:rank]]
    start = 0
    for block in blocks:
        stop = start + block["rows"]
        block["extra_rows"] = mask(i - start for i in ids if start <= i < stop)
        start = stop
    quotient_det = sorted_det(ids, product)
    witness = dict(degree=degree, prime=P, blocks=blocks, mean_rank=rank,
                   quotient_det=quotient_det,
                   joint_det=math.prod(b["pivot_det"] for b in blocks) * quotient_det % P)
    return witness
