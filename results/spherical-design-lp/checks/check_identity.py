#!/usr/bin/env python3
"""Check the rational moment identities and the coefficient positivity certificate."""
from argparse import ArgumentParser

from sympy import Poly, cancel, symbols

from moment_certificate import coefficients, moment_certificate


def formula_for_k(e, d, k):
    """Use the first three reversed coefficients and Jacobi moments."""
    t = 2 * e + d - 2
    a = e / t
    b = -e * (e - 1) / (2 * t)
    c = -e * (e - 1) * (e - 2) / (2 * t * (t - 2))

    def diagonal(j):
        return -(d - 2) / ((2 * j + d - 2) * (2 * j + d))

    def subdiagonal_squared(j):
        return j * (j + d - 2) / (2 * j + d - 2) ** 2

    degree = 2 * e + 1 + k
    p = -degree * (degree - 1) / (2 * (2 * degree + d - 4))
    reversed_coefficients = [
        1,
        -2 * a,
        3 * a**2 - 2 * b + p,
        -4 * a**3 + 6 * a * b - 2 * c - 2 * a * p,
    ]
    diagonal_e = diagonal(e)
    lower = subdiagonal_squared(e)
    upper = subdiagonal_squared(e + 1)
    moments = [
        1,
        diagonal_e,
        diagonal_e**2 + lower + upper,
        diagonal_e**3
        + (2 * diagonal_e + diagonal(e - 1)) * lower
        + (2 * diagonal_e + diagonal(e + 1)) * upper,
    ]
    return sum(
        reversed_coefficients[h] * sum(moments[: k - h + 1])
        for h in range(k + 1)
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tamper", action="store_true")
    arguments = parser.parse_args()
    e, t = symbols("e t")
    d = t - 2 * e + 2
    for k in (2, 3):
        actual = cancel(formula_for_k(e, d, k))
        proposed = moment_certificate(e, d, k, arguments.tamper)
        actual_numerator, actual_denominator = actual.as_numer_denom()
        proposed_numerator, proposed_denominator = proposed.as_numer_denom()
        # Cross-multiply as integer polynomials instead of asking a rational
        # simplifier to combine the unreduced terms and the shifted quartic.
        left = Poly(actual_numerator, e, t) * Poly(proposed_denominator, e, t)
        right = Poly(proposed_numerator, e, t) * Poly(actual_denominator, e, t)
        if left != right:
            raise SystemExit(f"K_{k} rational identity rejected: nonzero difference.")
        print(f"K_{k} rational identity verified.")

    rows = coefficients(arguments.tamper)
    if rows[0][0] <= 0 or any(value < 0 for row in rows for value in row):
        raise SystemExit("Quartic coefficient positivity certificate rejected.")
    print(f"Quartic has {sum(map(len, rows))} listed coefficients and constant {rows[0][0]}.")


if __name__ == "__main__":
    main()
