"""Realizable arrangements over Q or Q(zeta_3), via explicit line equations."""
from itertools import combinations

ZERO = (0, 0)
ONE = (1, 0)
ZETA = (0, 1)
ZETA2 = (-1, -1)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[0], -x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - b * d


def projective_cross(x, y):
    return tuple(add(mul(x[i], y[j]), neg(mul(x[j], y[i])))
                 for i, j in [(1, 2), (2, 0), (0, 1)])


def dot(x, y):
    return add(add(mul(x[0], y[0]), mul(x[1], y[1])), mul(x[2], y[2]))


def rational(rows):
    return [tuple((x, 0) for x in row) for row in rows]


def intersection_points(lines):
    points = set()
    for l, r in combinations(lines, 2):
        point = projective_cross(l, r)
        if point == (ZERO, ZERO, ZERO):
            raise ValueError("duplicate projective line")
        incident = tuple(i for i, line in enumerate(lines) if dot(line, point) == ZERO)
        points.add(incident)
    return tuple(sorted(points))


def validate(n, points):
    if any(len(point) < 2 or tuple(sorted(set(point))) != point for point in points):
        raise ValueError("invalid point incidence")
    pairs = sorted(pair for point in points for pair in combinations(point, 2))
    if pairs != list(combinations(range(n), 2)):
        raise ValueError("each pair of lines must meet at exactly one point")


def dual_hesse():
    return [(ONE, neg(root), ZERO) for root in (ONE, ZETA, ZETA2)] + [
        (ZERO, ONE, neg(root)) for root in (ONE, ZETA, ZETA2)
    ] + [(neg(root), ZERO, ONE) for root in (ONE, ZETA, ZETA2)]


def generic(n):
    return rational([(1, t, t * t) for t in range(n)])


def pencil(n):
    return rational([(1, t, 0) for t in range(n)])


def cases():
    # Polynomials x*y*z*(x-y)*(y-z)*(z-x) and its B3 extension.
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    a3 = axes + [(1, -1, 0), (0, 1, -1), (-1, 0, 1)]
    b3 = a3 + [(1, 1, 0), (0, 1, 1), (1, 0, 1)]
    families = {
        "A3": rational(a3),
        "B3": rational(b3),
        "deleted-B3": rational(b3[:-1]),
        "dual-Hesse": dual_hesse(),
        "MacLane": dual_hesse()[:-1],
        "Hesse-12": rational(axes) + [
            (ONE, y, z) for y in (ONE, ZETA, ZETA2) for z in (ONE, ZETA, ZETA2)
        ],
    }
    for n in range(2, 13):
        families[f"generic-{n}"] = generic(n)
        families[f"pencil-{n}"] = pencil(n)
        families[f"near-pencil-{n}"] = pencil(n - 1) + [(ZERO, ZERO, ONE)]
    # Four dual points at infinity and four affine corners of the unit square.
    families["n8-six-triples-one-quadruple"] = rational([
        (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, -1, 0),
        (0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1),
    ])
    families["n8-sixfold-ordinary"] = pencil(6) + rational([(0, 0, 1), (1, 6, 1)])
    families["n8-sixfold-triple"] = pencil(6) + rational([(0, 0, 1), (1, 1, 1)])
    families["n8-fivefold-ordinary"] = pencil(5) + rational([
        (0, 0, 1), (1, 7, 1), (2, 15, 5)
    ])
    return families
