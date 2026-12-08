"""Exact comparison of incidence and signed plumbing with corruption controls."""
from collections import Counter
import argparse
import hashlib
import json
from pathlib import Path
from fractions import Fraction
from math import gcd, prod

from arrangements import cases, intersection_points, validate
from exact import p_layers, prime_powers, smith
from presentations import incidence, plumbing


def canonical_hash(data):
    source = json.dumps(data, separators=(",", ":"), sort_keys=True).encode()
    return hashlib.sha256(source).hexdigest()


def local_check(matrix, factors, n):
    for prime, exponent in prime_powers(n):
        observed = p_layers(matrix, prime, exponent + 1)
        nullity = min(len(matrix), len(matrix[0])) - len(factors)
        expected = [nullity + sum(d % prime ** k == 0 for d in factors)
                    for k in range(1, exponent + 2)]
        if observed != expected:
            raise ValueError(f"local elimination disagrees at p={prime}: {observed} vs {expected}")


def compute(name, lines, corruption):
    n = len(lines)
    points = intersection_points(lines)
    if corruption == "incidence":
        index = next(i for i, point in enumerate(points) if len(point) >= 3)
        points = points[:index] + (points[index][:-1],) + points[index + 1:]
    validate(n, points)
    intersection, geometric_free_rank, weighted_edges = plumbing(n, points)
    if corruption == "sign":
        # Change one incidence string sign without changing any Euler number.
        u, v, _ = weighted_edges[0]
        intersection[u][v] *= -1
        intersection[v][u] *= -1
    plumbing_factors = smith(intersection)
    plumbing_free_rank = geometric_free_rank + len(intersection) - len(plumbing_factors)
    plumbing_torsion = [d for d in plumbing_factors if d > 1]
    if any(n % d for d in plumbing_torsion):
        raise ValueError(f"plumbing torsion has factor outside n={n}: {plumbing_torsion}")
    local_check(intersection, plumbing_factors, n)
    omit_point = None
    if corruption == "defect":
        omit_point = next(i for i, p in enumerate(points) if len(p) > 2 and gcd(n, len(p)) > 1)
    presentation = incidence(n, points, omit_point=omit_point, omit_powers=corruption == "radical")
    lattice_factors = smith(presentation)
    if len(lattice_factors) != len(presentation):
        raise ValueError("incidence presentation has a free summand")
    lattice_torsion = [d for d in lattice_factors if d > 1]
    if presentation:
        local_check(presentation, lattice_factors, n)
    if lattice_torsion != plumbing_torsion:
        raise ValueError(f"torsion disagreement: incidence {lattice_torsion}, plumbing {plumbing_torsion}")
    counts = Counter(map(len, points))
    chi = 3 - 2 * n + sum(len(point) - 1 for point in points)
    phi = [[
        int(i in point) - int(n - 1 in point)
        - len(point) * (int(i == line) - int(n - 1 == line))
        for i in range(n - 1)
    ] for point in points for line in point]
    phi_smith = smith(phi)
    b_order = Fraction(n) ** (n - 2 - len(phi_smith)) * prod(gcd(n, d) for d in phi_smith)
    assert b_order.denominator == 1
    defects = prod(gcd(n, len(point)) ** (len(point) - 2) for point in points)
    torsion_order = Fraction(n) ** chi * b_order ** 2 / defects
    if torsion_order != prod(plumbing_torsion):
        raise ValueError(f"order formula gives {torsion_order}, plumbing gives {prod(plumbing_torsion)}")
    return {
        "name": name,
        "n": n,
        "multiplicities": dict(sorted(counts.items())),
        "torsion": dict(sorted(Counter(lattice_torsion).items())),
        "free_rank": plumbing_free_rank,
        "kernel_mod_constants_order": int(b_order),
        "product_point_defects": defects,
        "euler_characteristic": chi,
        "incidence_size": len(presentation),
        "plumbing_size": len(intersection),
        "lines_sha256": canonical_hash(lines),
        "points_sha256": canonical_hash(points),
        "incidence_matrix_sha256": canonical_hash(presentation),
        "plumbing_matrix_sha256": canonical_hash(intersection),
    }


def main():
    options = argparse.ArgumentParser()
    options.add_argument("names", nargs="+")
    options.add_argument("--fixtures", type=Path)
    options.add_argument("--corrupt", choices=("incidence", "defect", "radical", "sign"))
    argv = options.parse_args()
    family = cases()
    if argv.fixtures:
        family.update(json.loads(argv.fixtures.read_text()))
    if argv.names == ["fixtures"]:
        argv.names = sorted(json.loads(argv.fixtures.read_text()))
    for name in argv.names:
        try:
            print(json.dumps(compute(name, family[name], argv.corrupt), sort_keys=True), flush=True)
        except (ValueError, AssertionError) as error:
            options.exit(1, f"{name}: {type(error).__name__}: {error}\n")


if __name__ == "__main__":
    main()
