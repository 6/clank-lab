"""Evaluate the paper's phase-volume bound at the three distance scales."""

from fractions import Fraction


def powers(n, d, alpha):
    """Substitute D = v**z in the last display of Section 4."""
    sigma = Fraction(2, 1) / alpha
    m = n - 3
    outer = sum(min(i, d) for i in range(1, m + 1))
    shell = -(sigma - 1) * d - 2 + 2 * outer
    rate = -1 - 2 * sigma
    return tuple(
        shell + rate - z * (alpha + 3) + (1 + z) * exponent
        for z, exponent in ((-sigma, d), (-1, d), (1, min(m + 1, d)))
    )


def check(n, d, alpha, expected):
    actual = powers(n, d, alpha)
    if actual != expected:
        raise ValueError(f"Expected {expected}, got {actual}")
    print(f"N={n}, d={d}, alpha={alpha} gives", *actual)


if __name__ == "__main__":
    for dimension in range(3, 8):
        check(5, dimension, 1, (7 - 2 * dimension, 3 - dimension, 1 - dimension))
    check(5, 3, Fraction(10, 11), (0, Fraction(-12, 11), Fraction(-32, 11)))
    check(6, 3, Fraction(10, 17), (0, Fraction(-24, 17), Fraction(-44, 17)))
