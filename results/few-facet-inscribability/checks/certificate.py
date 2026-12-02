"""Verify a projective inscribing ellipsoid for a rational H-polytope.

Read an object with A, b, interior, balance, chart and quadric from JSON
on standard input. Every scalar is an integer or a rational string.
Rows of A give the inequalities A*x <= b. Use homogeneous coordinates
(1, x); chart is a row vector and the symmetric matrix quadric is positive
inside the ellipsoid in the chart=1 section.
"""

import json
import sys
from itertools import combinations

from sympy import Matrix, Rational


def require(condition, message):
    if not condition:
        raise ValueError(message)


def scalar(value):
    require(type(value) in (str, int), "use integer or rational-string coefficients")
    number = Rational(value)
    require(number.is_finite is True, "all coefficients must be finite rationals")
    return number


def vector(obj, name, length):
    values = obj[name]
    require(isinstance(values, list) and len(values) == length, f"invalid {name} length")
    return Matrix([scalar(x) for x in values])


def matrix(obj, name, rows, cols):
    values = obj[name]
    require(isinstance(values, list) and len(values) == rows, f"invalid {name} rows")
    require(all(isinstance(row, list) and len(row) == cols for row in values),
            f"invalid {name} columns")
    return Matrix([[scalar(x) for x in row] for row in values])


def check(obj):
    raw = obj["A"]
    require(isinstance(raw, list) and raw and isinstance(raw[0], list), "invalid A")
    n, d = len(raw), len(raw[0])
    require(d >= 1 and d + 1 <= n <= d + 3, "facet count outside the screen")
    a = matrix(obj, "A", n, d)
    b = vector(obj, "b", n)
    interior = vector(obj, "interior", d)
    balance = vector(obj, "balance", n)
    chart = vector(obj, "chart", d + 1)
    quadric = matrix(obj, "quadric", d + 1, d + 1)
    require(a.rank() == d and min(b - a * interior) > 0, "invalid full-dimensional interior")
    require(min(balance) > 0 and (a.T * balance).is_zero_matrix, "invalid boundedness witness")
    require(not chart.is_zero_matrix and quadric == quadric.T, "invalid chart or quadric")

    vertices = set()
    for chosen in combinations(range(n), d):
        rows = list(chosen)
        normals = a[rows, :]
        if normals.det() == 0:
            continue
        x = normals.inv() * b[rows, :]
        if min(b - a * x) < 0:
            continue
        vertices.add(tuple(x))
    require(len(vertices) >= d + 1, "too few vertices for a full-dimensional polytope")

    for coordinates in vertices:
        ray = Matrix([1, *coordinates])
        require(chart.dot(ray) > 0, "the positive chart misses a vertex")
        require(ray.dot(quadric * ray) == 0, "a vertex is off the quadric")
    basis = Matrix.hstack(*chart.T.nullspace())
    negative_tangent = -basis.T * quadric * basis
    for size in range(1, d + 1):
        require(negative_tangent[:size, :size].det() > 0,
                "the quadric is not strictly concave in the stated chart")
    return d, n, len(vertices)


if __name__ == "__main__":
    try:
        dimension, inequalities, vertex_count = check(json.load(sys.stdin))
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        sys.exit(f"invalid certificate: {error}")
    print(f"verified dimension {dimension}, {inequalities} inequalities, {vertex_count} vertices")
