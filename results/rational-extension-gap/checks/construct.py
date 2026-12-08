"""Bind the enumerated rational host to the hypotheses of FieldGap.instance_rank.

The input points are homogeneous affine coordinates. D uses the normalization
of the oriented cover (height coefficient -1 before eliminating sum(x)=1).
The columns are bottom pairs, then the stabilizer, then the eleven seed columns.
"""
from fractions import Fraction as Q
from itertools import combinations, product

import check_hull
import seed_facets as basis


def reduce_affine(d, a):
    """Substitute x_last = 1 - sum(x_i for i < last)."""
    return check_hull.primitive([d[-1], *(x - d[-1] for x in d[:-1]), a])


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def construct(seed, binary):
    matrix = [[Q(x) for x in row.split()] for row in seed.strip().splitlines()]
    basis.require(len(matrix) == 6 and all(len(row) == 11 for row in matrix), "seed shape")
    p, pts = check_hull.host_points(seed)
    points = [*pts[:p], pts[-1], *pts[p:-1]]
    coords = [reduce_affine([int(i == j) for j in range(p)], 0) for i in range(p)]
    bottom = reduce_affine([0] * p, 1)
    n_tested, vertices = basis.cover_vertices(matrix)
    normals = {*coords, bottom}
    top = {}
    signs = list(product((0, 1), repeat=7))
    for v, all_tight in vertices.items():
        u = tuple(Q(x, v[-1]) for x in v[:-1]) + (1,)
        for flip in signs:
            oriented = basis.oriented_normal(u, flip)
            d = oriented[:-1]
            normal = reduce_affine(d, -1)
            normals.add(normal)
            if all_tight:
                top[normal] = d
    basis.require(len(normals) == 943, "algebraic facet count")
    if binary:
        geometric = set(check_hull.enumerate_facets(binary, points))
        basis.require(normals == geometric, "complete facet lists differ")
        print("cddlib forward conversion agrees on every primitive facet")
    ordered_top = sorted(top)
    D = [top[row] for row in ordered_top]
    lookup = {tuple(row): i for i, row in enumerate(D)}
    omitted = sorted(normals - set(coords) - set(top))
    basis.require(len(D) == 96 and len(omitted) == 833, "partition dimensions")
    # Integer multiples of homogeneous points speed up all scalar products.
    pts_int = [check_hull.primitive(v) for v in points]
    basis.require(check_hull.rank_mod(pts_int) == p + 1, "host dimension")
    def values(face):
        vals = [dot(face, v) for v in pts_int]
        tight = [v for v, s in zip(pts_int, vals, strict=True) if s == 0]
        basis.require(min(vals) >= 0 and check_hull.rank_mod(tight) == p, "invalid facet")
        return tuple(Q(x, v[0]) for x, v in zip(vals, pts_int, strict=True))
    retained = []
    for rowno, face in enumerate(coords):
        actual = values(face)
        i = rowno // 2
        upper = [int(i == 6), *(matrix[i] if i < 6 else [0] * 11)]
        expected = tuple(int(j == rowno) for j in range(p)) + tuple(Q(x, 2) for x in upper)
        basis.require(actual == expected, "coordinate block differs from retained")
        retained.append(actual)
    for face, d in zip(ordered_top, D, strict=True):
        actual = tuple(x / (-face[-1]) for x in values(face))
        basis.require(actual == (*d, *([0] * 12)), "top block differs from retained")
        retained.append(actual)
    w = [values(face) for face in omitted]
    def mask(indices):
        return sum(1 << i for i in indices)
    zero = [mask(i for i, x in enumerate(a) if x == 0) for a in retained]
    for row in w:
        support = mask(i for i, x in enumerate(row) if x > 0)
        basis.require(min(row) >= 0 and support and all(z & support for z in zero),
                      "missing strict incidence witness for wedge")
    weights = basis.convex_weights(sorted(v for v, flag in vertices.items() if flag), 6)
    H = {}
    for flip in signs:
        coefficients = {}
        for alpha, v in weights:
            u = tuple(Q(x, v[-1]) for x in v[:-1]) + (1,)
            row = lookup[basis.oriented_normal(u, flip)[:-1]]
            coefficients[row] = coefficients.get(row, 0) + alpha
        desired = basis.oriented_normal((1,) * 7, flip)[:-1]
        combined = tuple(sum(alpha * D[row][j] for row, alpha in coefficients.items())
                         for j in range(p))
        basis.require(combined == desired and min(coefficients.values()) >= 0, "L = H D")
        H[flip] = coefficients
    marked = [tuple(s if l <= i else 1 - s for l in range(7))
              for i in range(7) for s in (0, 1)]
    L = [[sum(alpha * D[r][q] for r, alpha in H[m].items()) for q in range(p)] for m in marked]
    basis.require(all(L[j][j] > 0 for j in range(p)), "marked diagonal")
    basis.require(all(L[i][j] * L[j][i] == 0 for i, j in combinations(range(p), 2)),
                  "marked cross")
    payload = dict(matrix=matrix, points=points, coordinate=coords, top=ordered_top,
                   D=D, H=[sorted(H[m].items()) for m in marked], omitted=omitted, w=w)
    print(f"{n_tested} bases; 943 primitive facets; 128 exact H D identities")
    print("96 x 14 D; 14 positive diagonal and 91 crossed pairs; 833 x 110 strict incidences")
    return payload
