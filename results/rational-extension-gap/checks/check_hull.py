"""Enumerate the host's facets independently with cddlib in GMP rational mode.

Usage: python check_hull.py [path/to/cddexec_gmp]
Only the published seed entries are shared with the support/basis enumerator.
Eliminating the last spatial coordinate gives a full-dimensional input to cdd.
"""
import argparse
import subprocess
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path

from seed_facets import SEED


def primitive(row):
    scale = lcm(*(x.denominator for x in row))
    integers = tuple(int(x * scale) for x in row)
    common = gcd(*integers)
    if common == 0:
        raise ValueError("zero row")
    return tuple(x // common for x in integers)


def rank_mod(rows, prime=1_000_000_007):
    """A nonzero minor modulo prime certifies the same rank lower bound over Q."""
    pivots = {}
    for input_row in rows:
        row = [entry % prime for entry in input_row]
        for col in range(len(row)):
            if row[col] == 0:
                continue
            if col not in pivots:
                inv = pow(row[col], -1, prime)
                pivots[col] = [entry * inv % prime for entry in row]
                break
            mul = row[col]
            row = [(x - mul * y) % prime for x, y in zip(row, pivots[col], strict=True)]
    return len(pivots)


def host_points(seed=SEED):
    matrix = [[Fraction(x) for x in line.split()] for line in seed.strip().splitlines()]
    n = len(matrix)
    p = 2 * (n + 1)
    points = []
    for i in range(p):
        coords = [int(j == i) for j in range(p)]
        points.append([1, *coords[:-1], 0])
    cols = [(*column, 0) for column in zip(*matrix, strict=True)]
    cols.append((*([0] * n), 1))
    for col in cols:
        coords = [Fraction(value, 2) for value in col for _ in range(2)]
        if sum(coords) != 1:
            raise ValueError("upper point outside spatial affine hull")
        points.append([1, *coords[:-1], 1])
    return p, points


def enumerate_facets(binary, points):
    rows = [" ".join(map(str, point)) for point in points]
    data = "\n".join(["V-representation", "begin", f"{len(rows)} {len(points[0])} rational",
                       *rows, "end", ""])
    run = subprocess.run([binary, "--rep"], input=data, capture_output=True, text=True,
                         check=True)
    lines = [line.strip() for line in run.stdout.splitlines()]
    header = lines.index("begin", lines.index("H-representation"))
    count, width, field = lines[header + 1].split()
    if field != "rational" or int(width) != len(points[0]):
        raise ValueError("invalid H-representation")
    facets = [primitive([Fraction(x) for x in line.split()])
              for line in lines[header + 2:lines.index("end", header + 2)]]
    if len(facets) != int(count) or len(set(facets)) != len(facets):
        raise ValueError("invalid or repeated facet normals")
    return facets
