"""Exact integer matrix operations shared by the computational comparison."""
from fractions import Fraction
from math import gcd


def smith(matrix):
    """Smith factors via elementary integer row and column operations."""
    a = [row[:] for row in matrix]
    height = len(a)
    width = len(a[0]) if height else 0
    factors = []
    for k in range(min(height, width)):
        entry = min(
            ((abs(a[i][j]), i, j)
             for i in range(k, height) for j in range(k, width) if a[i][j]),
            default=None,
        )
        if entry is None:
            break
        _, i, j = entry
        a[k], a[i] = a[i], a[k]
        for row in a:
            row[k], row[j] = row[j], row[k]
        while True:
            for i in range(k + 1, height):
                if a[i][k]:
                    q = a[i][k] // a[k][k]
                    a[i] = [x - q * y for x, y in zip(a[i], a[k])]
                    if a[i][k]:
                        a[k], a[i] = a[i], a[k]
                        break
            else:
                for j in range(k + 1, width):
                    if a[k][j]:
                        q = a[k][j] // a[k][k]
                        for row in a:
                            row[j] -= q * row[k]
                        if a[k][j]:
                            for row in a:
                                row[k], row[j] = row[j], row[k]
                            break
                else:
                    repair = next(
                        (i for i in range(k + 1, height)
                         if any(x % a[k][k] for x in a[i][k + 1:])),
                        None,
                    )
                    if repair is None:
                        break
                    a[k] = [x + y for x, y in zip(a[k], a[repair])]
        factors.append(abs(a[k][k]))
    assert a == [[a[i][i] if i == j and i < len(factors) else 0
                  for j in range(width)] for i in range(height)]
    assert all(b % a == 0 for a, b in zip(factors, factors[1:]))
    return factors


def p_layers(matrix, prime, exponent):
    """For 1 <= k <= exponent, count Smith valuations at least k.

    Strip all unit pivots modulo p^exponent, then divide the residual matrix
    by p, repeating over the smaller quotient ring.
    """
    width = len(matrix[0]) if matrix else 0
    remaining_rows = [row[:] for row in matrix]
    modulus = prime ** exponent
    counts = []
    for _ in range(exponent):
        remaining_rows = [[x % modulus for x in row] for row in remaining_rows]
        while True:
            unit = next(
                ((i, j) for i, row in enumerate(remaining_rows)
                 for j, x in enumerate(row) if x % prime),
                None,
            )
            if unit is None:
                break
            i, j = unit
            pivot = remaining_rows.pop(i)
            inverse = pow(pivot.pop(j), -1, modulus)
            for row in remaining_rows:
                coefficient = row.pop(j) * inverse
                if coefficient:
                    for k, x in enumerate(pivot):
                        row[k] = (row[k] - coefficient * x) % modulus
            width -= 1
        counts.append(min(len(remaining_rows), width))
        remaining_rows = [[x // prime for x in row] for row in remaining_rows]
        modulus //= prime
    return counts


def prime_powers(n):
    prime = 2
    while prime * prime <= n:
        exponent = 0
        while n % prime == 0:
            exponent += 1
            n //= prime
        if exponent:
            yield prime, exponent
        prime += 1
    if n != 1:
        yield n, 1


def integer_coordinates(basis, vectors):
    """Find X with basis*X equal to vectors, checking all entries are integral."""
    size = len(basis)
    a = [[Fraction(x) for x in left + right] for left, right in zip(basis, vectors)]
    for j in range(size):
        pivot = next(i for i in range(j, size) if a[i][j])
        a[j], a[pivot] = a[pivot], a[j]
        factor = a[j][j]
        a[j] = [x / factor for x in a[j]]
        for i in range(size):
            if i != j and a[i][j]:
                factor = a[i][j]
                a[i] = [x - factor * y for x, y in zip(a[i], a[j])]
    assert all(x.denominator == 1 for row in a for x in row[size:])
    return [[int(x) for x in row[size:]] for row in a]


def bezout(a, b):
    if not b:
        return abs(a), (1 if a >= 0 else -1), 0
    d, x, y = bezout(b, a % b)
    return d, y, x - (a // b) * y


def intersect_congruence(basis, condition, modulus):
    """Basis for {basis*x : condition*basis*x = 0 mod modulus}."""
    if not basis:
        return
    size = len(basis)
    coefficients = [sum(row[j] * h for row, h in zip(basis, condition)) % modulus
                    for j in range(size)]
    for j in range(1, size):
        b = coefficients[j]
        if b:
            a = coefficients[0]
            d, u, v = bezout(a, b)
            coefficients[0] = d
            for row in basis:
                x, y = row[0], row[j]
                row[0], row[j] = u * x + v * y, -(b // d) * x + (a // d) * y
    scale = modulus // gcd(modulus, coefficients[0])
    for row in basis:
        row[0] *= scale


def column_hermite(basis):
    """Reduce a full-rank square column basis to lower triangular form."""
    size = len(basis)
    for i in range(size):
        for j in range(i + 1, size):
            b = basis[i][j]
            if b:
                a = basis[i][i]
                d, u, v = bezout(a, b)
                for row in basis[i:]:
                    x, y = row[i], row[j]
                    row[i], row[j] = u * x + v * y, -(b // d) * x + (a // d) * y
        if basis[i][i] < 0:
            for row in basis[i:]:
                row[i] *= -1
        for j in range(i):
            q = basis[i][j] // basis[i][i]
            if q:
                for row in basis[i:]:
                    row[j] -= q * row[i]
