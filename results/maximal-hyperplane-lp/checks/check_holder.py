#!/usr/bin/env python3
"""Audit all ordered multiplicities by Hölder and integer cube-root enclosures."""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys


def demand(valid, reason):
    if not valid:
        raise ValueError(reason)


def cube_root_upper(value):
    scale = 10**6
    target = value * scale**3
    left, right = 0, value * scale
    while right - left > 1:
        mid = (left + right) // 2
        if mid**3 < target:
            left = mid
        else:
            right = mid
    demand((right - 1)**3 < target <= right**3, "root enclosure")
    return Q(right, scale)


def audit(packet):
    n = 14
    cutoff = Q(1077, 500)
    demand(packet["dimension"] == n and Q(packet["fourth_power_bound"]) == cutoff, "parameters")
    demand(packet["normal"] == [1]*13 + [0], "normal")
    x = [Q(t) for t in packet["lower_vector"]]
    demand(len(x) == 13 and cutoff * 13**4 * sum(t**4 for t in x)
           < sum((13*t - sum(x))**4 for t in x), "lower witness")
    witness = Q(sum((13*t - sum(x))**4 for t in x), 13**4 * sum(t**4 for t in x))
    demand(witness == Q(111656559, 51820639), "lower witness ratio differs from L")

    forms = packet["gram_forms"]
    demand(sorted(int(s) for s in forms) == list(range(1, 8)), "multiplicity cover")
    for j in range(1, n):
        k = n - j
        upper = (j**3 + k**3) * (cube_root_upper(j) + cube_root_upper(k))**3 / n**4
        demand(upper < cutoff, f"two-value inequality at ordered multiplicity {j}")

    for key, array in forms.items():
        j = int(key)
        k = n - j
        matrix = [list(map(Q, row)) for row in array]
        demand(len(matrix) == 3 and all(len(row) == 3 for row in matrix), "Gram size")
        demand(all(matrix[i][h] == matrix[h][i] for i in range(3) for h in range(3)), "symmetry")
        # Five evaluations determine a homogeneous binary quartic.
        for b in (-2, -1, 0, 1, 2):
            v = [b*b, b, 1]
            gram = sum(v[i] * matrix[i][h] * v[h] for i in range(3) for h in range(3))
            inputs = [b+1]*j + [b]*k
            direct = sum((Q(t) - Q(sum(inputs), n))**4 for t in inputs)
            demand(cutoff * (sum(t**4 for t in inputs) - gram) == direct, f"Gram evaluation at {key}")
        # Positive Schur pivots independently certify positive definiteness.
        rest = matrix
        while rest:
            pivot = rest[0][0]
            demand(pivot > 0, f"Gram pivot at {key}")
            rest = [[rest[i][h] - rest[i][0] * rest[0][h] / pivot
                     for h in range(1, len(rest))] for i in range(1, len(rest))]
    print("13 ordered Hölder bounds; lower witness ratio equals L; Gram evaluations and pivots verified")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificate.json")
    try:
        audit(json.loads(path.read_text()))
    except (ValueError, TypeError, KeyError, IndexError, ZeroDivisionError) as error:
        sys.exit(f"REJECT: {error}")
