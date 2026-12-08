"""Choose lex-first realizable n=8 inputs from a finite rational dual grid."""
import argparse
from collections import Counter
from itertools import combinations
from math import gcd
import json

from arrangements import cases, intersection_points, rational


def normalize(triple):
    d = gcd(*triple)
    if next(x for x in triple if x) < 0:
        d = -d
    return tuple(x // d for x in triple)


def large_dual_lines(points):
    masks = {}
    for i, j in combinations(range(len(points)), 2):
        x, y = points[i]
        u, v = points[j]
        coefficients = normalize((y - v, u - x, x * v - y * u))
        masks[coefficients] = masks.get(coefficients, 0) | (1 << i) | (1 << j)
    return [m for m in masks.values() if m.bit_count() >= 3]


def run_grid(width, height):
    coordinates = [(x, y) for x in range(width) for y in range(height)]
    lines = large_dual_lines(coordinates)
    by_tuple = {}
    for indices in combinations(range(len(coordinates)), 8):
        selection = sum(1 << i for i in indices)
        multiplicities = tuple(sorted([m for line in lines if (m := (line & selection).bit_count()) >= 3]))
        if multiplicities not in by_tuple:
            by_tuple[multiplicities] = [[*coordinates[i], 1] for i in indices]
    return by_tuple


def fixture(width, height):
    result = {}
    for multiplicities, coordinates in run_grid(width, height).items():
        lines = rational(coordinates)
        pts = intersection_points(lines)
        assert tuple(sorted(len(p) for p in pts if len(p) >= 3)) == multiplicities
        result["grid-n8-" + ("".join(map(str, multiplicities)) or "generic")] = lines
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("width", type=int)
    parser.add_argument("height", type=int)
    args = parser.parse_args()
    print(json.dumps(fixture(args.width, args.height), sort_keys=True))
