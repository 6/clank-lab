"""Construct a rational inscribing quadric for a six-dimensional example."""

import argparse
import json
from itertools import combinations
from sympy import Matrix, Rational, factor, symbols, zeros


def mean_identity():
    left_gap, right_gap = symbols("L R", positive=True)
    span = left_gap + right_gap
    left_mass, right_mass = right_gap / span, left_gap / span
    self_distance = 2 * left_mass * right_mass * span
    mixed_distance = left_mass * left_gap + right_mass * right_gap
    assert factor(self_distance - mixed_distance) == 0
    a, b = symbols("a b")
    assert (2 * (a*a + b*b - a*b) - (a-b)**2 - a*a - b*b).expand() == 0
    print("mean distance =", factor(self_distance), "; tangent square identity holds")


def vertices(constraints):
    target = Matrix([1, 1, 0])
    size = constraints.cols
    result = []
    for count in range(1, constraints.rows + 1):
        for support in combinations(range(size), count):
            cols = constraints[:, list(support)]
            if cols.rank() != count:
                continue
            augmented = cols.row_join(target)
            if augmented.rank() != count:
                continue
            weights, _ = cols.gauss_jordan_solve(target)
            if min(weights) <= 0:
                continue
            vertex = zeros(size, 1)
            for index, weight in zip(support, weights):
                vertex[index] = weight
            result.append(vertex)
    return result


def distance_probe(control, emit_certificate=False):
    positives = [-3, 0, 0, 2, 5]
    negatives = [-2, 0, 3, 6]
    coords = positives + negatives
    signs = [1] * len(positives) + [-1] * len(negatives)
    count = len(signs)
    constraints = Matrix([
        [int(s == 1) for s in signs],
        [int(s == -1) for s in signs],
        [s * t for s, t in zip(signs, coords)],
    ])
    points = vertices(constraints)
    assert points
    assert all(any(v[i] > 0 for v in points) for i in range(count))
    assert all(any(v[i] == 0 for v in points) for i in range(count))
    tangent = Matrix.hstack(*constraints.nullspace())
    uncertified = Matrix(count, count, lambda i, j: abs(coords[i] - coords[j]) *
                         (1 if signs[i] == signs[j] else
                          (-1 if control == "cross" else -Rational(1, 2))))
    repeated_pairs = [(i, j) for i, j in combinations(range(count), 2)
                      if (signs[i], coords[i]) == (signs[j], coords[j])]
    correction = zeros(count)
    eps = Rational(1, 4)
    for i, j in repeated_pairs:
        correction[i, j] = correction[j, i] = eps / 2
    form = uncertified if control == "repeat" else uncertified + correction
    for point in points:
        value = (point.T * form * point)[0]
        if value:
            raise SystemExit(f"vertex isotropy fails: value {value}")
    gram = -tangent.T * form * tangent
    minors = [gram[:i, :i].det() for i in range(1, gram.rows + 1)]
    if min(minors) <= 0:
        raise SystemExit(f"strict tangent definiteness fails: minors {minors}")
    assert len((tangent.T * uncertified * tangent).nullspace()) == 1

    support_sizes = [len([x for x in v if x > 0]) for v in points]
    facet_dims = []
    for i in range(count):
        face = [v for v in points if v[i] == 0]
        facet_dims.append(Matrix.hstack(*(v-face[0] for v in face)).rank())
    assert facet_dims == [tangent.cols-1] * count
    if emit_certificate:
        origin = sum(points, zeros(count, 1)) / len(points)
        embedding = origin.row_join(tangent)
        quadric = embedding.T * form * embedding
        print(json.dumps({
            "A": [[str(c) for c in row] for row in (-tangent).tolist()],
            "b": [str(c) for c in origin],
            "interior": [0] * tangent.cols,
            "balance": [1] * count,
            "chart": [1] + [0] * tangent.cols,
            "quadric": [[str(c) for c in row] for row in quadric.tolist()],
        }))
        return
    print(f"dimension={tangent.cols}; facets={len(facet_dims)}; vertices={len(points)}")
    print(f"support counts: pairs={support_sizes.count(2)}, triples={support_sizes.count(3)}")
    print(f"uncorrected nullity=1; corrected negative-form leading minors={minors}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("test", choices=["identity", "geometry", "certificate"])
    parser.add_argument("--control", choices=["cross", "repeat"])
    args = parser.parse_args()
    if args.test == "identity":
        mean_identity()
    else:
        distance_probe(args.control, emit_certificate=args.test == "certificate")
