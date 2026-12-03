#!/usr/bin/env python3
"""Direct marked Veronese differential and two corruptions. Standard library only."""

import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction


PRIME = 65521


def exponents(variables, degree):
    if variables == 1:
        yield (degree,)
        return
    for first in range(degree + 1):
        for tail in exponents(variables - 1, degree - first):
            yield (first,) + tail


def determinant(entries):
    """Exact Bareiss determinant on small integer matrices."""
    n = len(entries)
    if n == 0:
        return 1
    mat = [list(row) for row in entries]
    sign = previous = 1
    for col in range(n - 1):
        pivot = next((i for i in range(col, n) if mat[i][col]), None)
        if pivot is None:
            return 0
        if pivot != col:
            mat[pivot], mat[col] = mat[col], mat[pivot]
            sign = -sign
        lead = mat[col][col]
        for i in range(col + 1, n):
            for j in range(col + 1, n):
                v = lead * mat[i][j] - mat[i][col] * mat[col][j]
                quotient, rem = divmod(v, previous)
                assert rem == 0
                mat[i][j] = quotient
            mat[i][col] = 0
        previous = lead
    return sign * mat[-1][-1]


def primitive(values):
    values = tuple(values)
    g = math.gcd(*values)
    assert g
    if next(x for x in values if x) < 0:
        g = -g
    return tuple(x // g for x in values)


def by_cofactors(matrix):
    """Right kernel vector when a matrix has one more column than rows."""
    columns = len(matrix[0])
    assert columns == len(matrix) + 1
    return primitive(
        (-1)**j * determinant([row[:j] + row[j + 1:] for row in matrix])
        for j in range(columns)
    )


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def form_eval(x, exponent):
    return math.prod(value**power for value, power in zip(x, exponent, strict=True))


def form_derivative(x, exponent, axis):
    power = exponent[axis]
    if power == 0:
        return 0
    lower = exponent[:axis] + (power - 1,) + exponent[axis + 1:]
    return power * form_eval(x, lower)


def monic_with_roots(roots):
    coeffs = [1]
    for root in roots:
        new = [0] * (len(coeffs) + 1)
        for j, v in enumerate(coeffs):
            new[j] -= root * v
            new[j + 1] += v
        coeffs = new
    return tuple(coeffs)


def star_setup(ell, d):
    # Coordinates of polynomials are their ordinary coefficients, constant first.
    t = list(range(1, d + ell))
    a = list(range(-1, -ell - 1, -1))
    hyperplanes = [tuple(v**j for j in range(ell)) for v in t]
    subsets = list(itertools.combinations(range(len(t)), ell - 1))
    nodes = []
    for subset in subsets:
        x = monic_with_roots(t[i] for i in subset)
        assert primitive(x) == by_cofactors([hyperplanes[i] for i in subset])
        for i, h in enumerate(hyperplanes):
            assert (dot(x, h) == 0) == (i in subset)
        nodes.append(x)
    extras = [monic_with_roots(v for v in a if v != b) for b in a]
    assert len(set(nodes + extras)) == len(nodes) + ell
    # Rational Gale relation checked coefficient by coefficient, independently
    # of the differential and the cofactor construction of the star nodes.
    evaluate = lambda x, z: sum(v * z**j for j, v in enumerate(x))
    weights = []
    for x, I in zip(nodes, subsets, strict=True):
        complement = [v for i, v in enumerate(t) if i not in I]
        numerator = -(-1)**d * math.prod(v - b for v in complement for b in a)
        denominator = math.prod(evaluate(x, v) for v in complement)
        weights.append(Fraction(numerator, denominator))
    weights.extend(Fraction(math.prod(b - v for v in t), math.prod(b - c for c in a if c != b))
                   for b in a)
    assert all(weights)
    for alpha in exponents(ell, d + 1):
        assert sum(w * form_eval(x, alpha) for w, x in zip(weights, nodes + extras, strict=True)) == 0
    return hyperplanes, subsets, nodes, extras


def differential(nodes, alphas):
    """A and all independent input vectors give sD affine equations."""
    ell, dimension, s = len(nodes[0]), len(alphas), len(nodes)
    width = dimension**2 + s * ell
    all_rows = []
    for k, x in enumerate(nodes):
        values = [form_eval(x, beta) % PRIME for beta in alphas]
        mark = dimension**2 + k * ell
        for a, alpha in enumerate(alphas):
            row = [0] * width
            row[a * dimension:(a + 1) * dimension] = values
            row[mark:mark + ell] = [form_derivative(x, alpha, j) % PRIME for j in range(ell)]
            all_rows.append(row)
    return all_rows


def eliminate(rows):
    """Produce deterministic pivot columns and their determinant at full row rank."""
    mat = [list(row) for row in rows]
    height, width = len(mat), len(mat[0])
    pivots = []
    det = 1
    for j in range(width):
        k = len(pivots)
        i = next((i for i in range(k, height) if mat[i][j] % PRIME), None)
        if i is None:
            continue
        if i != k:
            mat[i], mat[k] = mat[k], mat[i]
            det = -det
        pivot = mat[k][j] % PRIME
        det = (det * pivot) % PRIME
        inv = pow(pivot, -1, PRIME)
        # Pivot support simplifies the sparse ambient-End matrix.
        nonzero = [(t, v % PRIME) for t, v in enumerate(mat[k]) if t > j and v % PRIME]
        for i in range(k + 1, height):
            factor = (mat[i][j] * inv) % PRIME
            if factor:
                mat[i][j] = 0
                for t, v in nonzero:
                    mat[i][t] = (mat[i][t] - factor * v) % PRIME
        pivots.append(j)
        if len(pivots) == height:
            break
    return pivots, det % PRIME


def fresh_collinear(stars, extras, subsets, hyperplanes, d):
    ell = len(extras)
    common = set(range(ell - 2))
    indices = [i for i, subset in enumerate(subsets) if common.issubset(subset)]
    assert len(indices) == d + 1 and common
    old = {primitive(x) for x in stars + extras}
    x, y = (stars[i] for i in indices[:2])
    for k in range(1, len(old) + 2):
        new = primitive([a + k * b for a, b in zip(x, y, strict=True)])
        if new not in old:
            break
    else:
        raise ValueError("could not separate the new point on the line")
    points = stars + extras[:-1] + [new]
    indices.append(len(points) - 1)
    r, s = next((r, s) for r, s in itertools.combinations(range(ell), 2)
                if x[r] * y[s] != x[s] * y[r])
    moment = [[points[i][r]**j * points[i][s]**(d - j) for i in indices]
              for j in range(d + 1)]
    relation = by_cofactors(moment)
    assert all(relation)
    return points, indices, relation, hyperplanes[min(common)]


def verify_collinear_annihilator(points, indices, weights, h, alphas, d):
    # Exact left kernel, before any reduction modulo PRIME. For End(W) its
    # two tensor factors are sum(weights*v(x)) and the coefficient vector q.
    assert all(sum(w * form_eval(points[i], a)
                   for i, w in zip(indices, weights, strict=True)) == 0 for a in alphas)
    q = [math.factorial(d) // math.prod(math.factorial(z) for z in a) * form_eval(h, a)
         for a in alphas]
    assert any(q)
    for i in indices:
        assert dot(points[i], h) == 0
        for j in range(len(h)):
            assert sum(v * form_derivative(points[i], a, j)
                       for v, a in zip(q, alphas, strict=True)) == 0
    return q


def run(n, d, mode):
    assert n >= 1 and d >= 1
    if mode != "valid" and d < 2:
        raise ValueError("negative configurations require d at least two")
    assert not any(PRIME % x == 0 for x in range(2, math.isqrt(PRIME) + 1))
    ell = n + 1
    alphas = list(exponents(ell, d))
    dim = math.comb(d + n, n)
    assert len(alphas) == dim
    hyperplanes, subsets, stars, extras = star_setup(ell, d)
    assert len(stars) == dim
    evaluation = [[form_eval(x, a) % PRIME for a in alphas] for x in stars]
    pivots, star_det = eliminate(evaluation)
    assert len(pivots) == dim and star_det
    points = stars + extras
    s = len(points)
    result = {"n": n, "d": d, "mode": mode, "p": PRIME, "star_det_mod_p": star_det,
              "rank_goal": s * dim, "rows": s * dim, "cols": dim**2 + s * ell}
    if mode == "duplicate":
        points = stars + extras[:-1] + [extras[0]]
    if mode == "line":
        if ell < 3:
            raise ValueError("the line corruption requires projective dimension at least two")
        points, indices, weights, h = fresh_collinear(stars, extras, subsets, hyperplanes, d)
        verify_collinear_annihilator(points, indices, weights, h, alphas, d)
        normal_nullity = dim - ((d + 1) + (ell - 2) * d)
        assert normal_nullity > 0
        result.update(circuit_sites=indices, circuit_coefficients=weights, hyperplane=h,
                      moved_node=points[-1], char0_defect_lower_bound=normal_nullity)
    rows = differential(points, alphas)
    pivots, det = eliminate(rows)
    result["rank_mod_p"] = len(pivots)
    if mode == "valid":
        assert len(pivots) == s * dim and det
        result.update(pivot_columns=pivots, column_minor_det_mod_p=det)
    elif mode == "duplicate":
        # This exact modular rank is an implementation control. The rational
        # equality additionally uses full rank for the uncorrupted tuple.
        assert len(pivots) == s * dim - (dim - ell)
    else:
        # A nonzero exact nullvector above certifies characteristic-zero failure.
        # Its reduction is also nonzero since the weights and h are primitive.
        assert len(pivots) <= s * dim - result["char0_defect_lower_bound"]
        result["exact_char0_rank_certified"] = len(pivots) == s * dim - result["char0_defect_lower_bound"]
    result["nodes_sha256"] = hashlib.sha256(json.dumps(points, separators=(",", ":")).encode()).hexdigest()
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int, help="dimension of the source projective space")
    parser.add_argument("d", type=int, help="Veronese degree")
    parser.add_argument("mode", choices=("valid", "duplicate", "line"))
    args = parser.parse_args()
    print(json.dumps(run(args.n, args.d, args.mode), separators=(",", ":")))
