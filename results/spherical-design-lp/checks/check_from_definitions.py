#!/usr/bin/env python3
"""Rebuild and check small cases directly from the spherical measure."""
from argparse import ArgumentParser
from fractions import Fraction

from moment_certificate import moment_certificate


def multiply(left, right):
    product = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, left_coefficient in enumerate(left):
        for j, right_coefficient in enumerate(right):
            product[i + j] += left_coefficient * right_coefficient
    return product


def marginal_moments(d, highest_degree):
    """The exact moments of a coordinate of a uniform point on S^(d-1)."""
    moments = [Fraction(1)]
    previous_even = Fraction(1)
    for degree in range(1, highest_degree + 1):
        if degree % 2:
            moments.append(Fraction(0))
        else:
            previous_even *= Fraction(degree - 1, d + degree - 2)
            moments.append(previous_even)
    return moments


def integral(polynomial, moments):
    return sum(a * b for a, b in zip(polynomial, moments[:len(polynomial)], strict=True))


def monic_orthogonal(degree, moments):
    """Gram-Schmidt on 1,x,... using only the measure's moments."""
    orthogonal = []
    for power in range(degree + 1):
        polynomial = [Fraction(0)] * power + [Fraction(1)]
        for other, norm_squared in orthogonal:
            shift = integral(other, moments[power:]) / norm_squared
            for i, coefficient in enumerate(other):
                polynomial[i] -= shift * coefficient
        norm_squared = integral(multiply(polynomial, polynomial), moments)
        orthogonal.append((polynomial, norm_squared))
    return polynomial


def polynomial_remainder(polynomial, divisor):
    """Ordinary long division in ascending coefficient order."""
    remainder = polynomial.copy()
    while len(remainder) >= len(divisor):
        shift = len(remainder) - len(divisor)
        factor = remainder[-1] / divisor[-1]
        for i, coefficient in enumerate(divisor):
            remainder[i + shift] -= factor * coefficient
        assert remainder.pop() == 0
    return remainder


def radau_from_definitions(e, d):
    """Reconstruct Radau and the test polynomials without Jacobi recurrences."""
    highest_degree = 2 * (2 * e + 4)
    sphere = marginal_moments(d, highest_degree)
    shifted = [a - b for a, b in zip(sphere, sphere[1:])]
    # Polynomials vanish at the e interior nodes and at x=1 respectively.
    pi = monic_orthogonal(e, shifted)
    node_polynomial = multiply([Fraction(-1), Fraction(1)], pi)
    scale = integral(multiply(pi, pi), shifted)
    values = {}
    for k in (2, 3):
        degree = 2 * e + 1 + k
        gegenbauer = monic_orthogonal(degree, sphere)
        remainder = polynomial_remainder(gegenbauer, node_polynomial)
        # Quadrature is exact on the remainder and agrees with it at its nodes.
        monic_q = integral(remainder, sphere)
        values[k] = (monic_q / scale, monic_q / sum(gegenbauer))
    return pi, values


# (e, d, sign of Q_(2e+3), sign of Q_(2e+4)).
CASES = (
    (1, 3, 0, 1),
    (1, 4, 1, 1),
    (2, 5, -1, 1),
    (2, 6, 0, 1),
    (2, 7, 1, 1),
    (3, 11, 0, 1),
    (4, 17, -1, 1),
    (4, 18, 0, 1),
    (4, 19, 1, 1),
    (5, 21, -1, -1),
    (5, 27, 0, 1),
    (5, 28, 1, 1),
)


def check_pair(e, d, tamper=False):
    print(f"Computing the Radau polynomial and test moments for e={e}, d={d}.", flush=True)
    pi, values = radau_from_definitions(e, d)
    print("  pi ascending coefficients:", ", ".join(map(str, pi)))
    for k, (direct_k, normalized_q) in values.items():
        predicted = moment_certificate(Fraction(e), Fraction(d), k, tamper)
        if predicted != direct_k:
            raise SystemExit(
                f"degree {2 * e + 1 + k} fails direct Radau check: "
                f"predicted K={predicted}, direct K={direct_k}"
            )
        print(f"  degree {2 * e + 1 + k}: K={direct_k}, Q={normalized_q}")
    return tuple((q > 0) - (q < 0) for _k_value, q in values.values())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pair", nargs=2, type=int, metavar=("E", "D"))
    parser.add_argument("--tamper", action="store_true")
    arguments = parser.parse_args()
    if arguments.pair:
        check_pair(*arguments.pair, tamper=arguments.tamper)
    else:
        for e, d, sign_2, sign_3 in CASES:
            signs = check_pair(e, d, arguments.tamper)
            if signs != (sign_2, sign_3):
                raise SystemExit(f"Unexpected Radau signs for e={e}, d={d}: {signs}")


if __name__ == "__main__":
    main()
