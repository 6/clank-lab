#!/usr/bin/env python3
"""Check the rational Gram certificate for the specified pair of hyperplanes."""
from fractions import Fraction
import json
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(certificate):
    n = certificate["dimension"]
    bound = Fraction(certificate["fourth_power_bound"])
    require(n == 14 and bound == Fraction(1077, 500), "wrong theorem parameters")
    require(certificate["normal"] == [1] * 13 + [0], "wrong hyperplane")
    x = list(map(Fraction, certificate["lower_vector"]))
    require(len(x) == n - 1, "wrong lower dimension")
    mean = sum(x) / len(x)
    denominator = sum(value**4 for value in x)
    require(denominator > 0, "zero lower vector")
    lower = sum((value - mean)**4 for value in x) / denominator
    require(lower == Fraction(111656559, 51820639), "lower witness ratio differs from L")
    require(lower > bound, "lower witness misses the separating bound")

    forms = certificate["gram_forms"]
    require(set(forms) == {str(j) for j in range(1, n // 2 + 1)}, "incomplete multiplicity cover")
    for j in range(1, n // 2 + 1):
        k = n - j
        rows = [list(map(Fraction, row)) for row in forms[str(j)]]
        require(len(rows) == 3 and all(len(row) == 3 for row in rows), "wrong Gram size")
        require(rows == list(map(list, zip(*rows))), "asymmetric Gram matrix")
        (a, b, c), (_, d, e), (_, _, f) = rows
        centered = Fraction(j * k**4 + k * j**4, n**4)
        want = [n, 4*j, 6*j, 4*j, j - centered / bound]
        require([a, 2*b, d + 2*c, 2*e, f] == want, f"Gram identity at j={j}")
        minor = a*d - b*b
        det = a*d*f + 2*b*c*e - a*e*e - d*c*c - f*b*b
        require(a > 0 and minor > 0 and det > 0, f"Gram positivity at j={j}")
    print(f"7 positive rational Gram matrices; fourth-power lower {lower} = L > {bound}")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificate.json")
    try:
        check(json.loads(path.read_text()))
    except (ValueError, TypeError, KeyError, IndexError, ZeroDivisionError) as error:
        sys.exit(f"REJECT: {error}")
