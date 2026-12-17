#!/usr/bin/env python3
"""Check six claimed determinant multiplicities in G4 diagonal coinvariants.

Usage: python3 check_g4_diagonal.py CERTIFICATE
The ASCII certificate has six distinct lines, each giving x-degree y-degree.
All linear algebra takes place over Q[z]/(z^2 + z + 1).
"""

from fractions import Fraction
from functools import lru_cache
import re
import sys


ZERO = (0, 0)
ONE = (1, 0)
Z = (0, 1)
S = ((Z, ONE), (ZERO, ONE))
T = ((ONE, ZERO), ((0, -1), Z))
IDENTITY = ((ONE, ZERO), (ZERO, ONE))


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def subtract(left, right):
    return left[0] - right[0], left[1] - right[1]


def multiply(left, right):
    a, b = left
    c, d = right
    return a * c - b * d, a * d + b * c - b * d


def inverse(value):
    a, b = value
    norm = a * a - a * b + b * b
    return Fraction(a - b) / norm, Fraction(-b) / norm


def determinant(matrix):
    (a, b), (c, d) = matrix
    return subtract(multiply(a, d), multiply(b, c))


def inverse_transpose(matrix):
    (a, b), (c, d) = matrix
    scale = inverse(determinant(matrix))
    return (
        (multiply(scale, d), multiply(scale, subtract(ZERO, c))),
        (multiply(scale, subtract(ZERO, b)), multiply(scale, a)),
    )


def matrix_product(left, right):
    columns = tuple(zip(*right))
    return tuple(
        tuple(add(multiply(a, c), multiply(b, d)) for c, d in columns)
        for a, b in left
    )


def verify_generators():
    for generator in (S, T):
        square = matrix_product(generator, generator)
        if generator == IDENTITY or matrix_product(square, generator) != IDENTITY:
            raise ValueError("generator does not have order three")
        if determinant(generator) != Z:
            raise ValueError("generator determinant differs from z")

    st, ts = matrix_product(S, T), matrix_product(T, S)
    if matrix_product(st, S) != matrix_product(ts, T):
        raise ValueError("braid relation failed")
    commutator_difference = tuple(
        tuple(subtract(a, b) for a, b in zip(st_row, ts_row))
        for st_row, ts_row in zip(st, ts)
    )
    # A common eigenline over C would lie in the kernel of ST - TS.
    if determinant(commutator_difference) == ZERO:
        raise ValueError("irreducibility check failed")

    elements = {IDENTITY}
    pending = [IDENTITY]
    while pending:
        element = pending.pop()
        for generator in (S, T):
            product = matrix_product(element, generator)
            if product not in elements:
                elements.add(product)
                pending.append(product)
                if len(elements) > 24:
                    raise ValueError("group order exceeds 24")
    if len(elements) != 24:
        raise ValueError("group order differs from 24")


@lru_cache(maxsize=None)
def symmetric_columns(matrix, degree):
    """Expand generator images in the basis u^(degree-i) v^i."""
    first_column, second_column = zip(*matrix)
    columns = []
    for i in range(degree + 1):
        coefficients = [ONE]
        factors = (first_column,) * (degree - i) + (second_column,) * i
        for first, second in factors:
            expanded = [ZERO] * (len(coefficients) + 1)
            for j, coefficient in enumerate(coefficients):
                expanded[j] = add(expanded[j], multiply(first, coefficient))
                expanded[j + 1] = add(expanded[j + 1], multiply(second, coefficient))
            coefficients = expanded
        columns.append(tuple(coefficients))
    return tuple(columns)


def generator_equations(a, b, eigenvalue):
    """Stack the rows of g - eigenvalue * I for both generators."""
    for generator in (S, T):
        x_columns = symmetric_columns(inverse_transpose(generator), a)
        y_columns = symmetric_columns(generator, b)
        for i in range(a + 1):
            for j in range(b + 1):
                row = [
                    multiply(x_col[i], y_col[j])
                    for x_col in x_columns
                    for y_col in y_columns
                ]
                diagonal = i * (b + 1) + j
                row[diagonal] = subtract(row[diagonal], eigenvalue)
                yield row


def extend_row_basis(pivots, rows):
    for row in rows:
        row = list(row)
        for column, value in enumerate(row):
            if value == ZERO:
                continue
            pivot = pivots.get(column)
            if pivot is None:
                scale = inverse(value)
                pivots[column] = [multiply(entry, scale) for entry in row]
                break
            row[column] = ZERO
            for j in range(column + 1, len(row)):
                if pivot[j] != ZERO:
                    row[j] = subtract(row[j], multiply(value, pivot[j]))


@lru_cache(maxsize=None)
def eigenspace(a, b, eigenvalue):
    pivots = {}
    extend_row_basis(pivots, generator_equations(a, b, eigenvalue))
    dimension = (a + 1) * (b + 1)
    basis = []
    for free in range(dimension):
        if free in pivots:
            continue
        vector = [ZERO] * dimension
        vector[free] = ONE
        for column in sorted(pivots, reverse=True):
            row = pivots[column]
            value = ZERO
            for j in range(column + 1, dimension):
                if row[j] != ZERO and vector[j] != ZERO:
                    value = subtract(value, multiply(row[j], vector[j]))
            vector[column] = value
        basis.append(tuple(vector))
    return tuple(basis)


def ideal_products(a, b):
    """Span I_(a,b) by every eligible invariant times complementary monomials."""
    for u in range(a + 1):
        for v in range(b + 1):
            if (u, v) == (0, 0):
                continue
            for invariant in eigenspace(u, v, ONE):
                terms = [
                    (*divmod(k, v + 1), value)
                    for k, value in enumerate(invariant)
                    if value != ZERO
                ]
                for x_shift in range(a - u + 1):
                    for y_shift in range(b - v + 1):
                        product = [ZERO] * ((a + 1) * (b + 1))
                        for i, j, value in terms:
                            product[(i + x_shift) * (b + 1) + j + y_shift] = value
                        yield product


def determinant_multiplicity(a, b):
    # A full pure ideal component in degree 9 forces all higher degrees
    # in that coordinate into the ideal by monomial multiplication.
    if a > 8 or b > 8:
        boundary = (9, 0) if a > 8 else (0, 9)
        pivots = {}
        extend_row_basis(pivots, ideal_products(*boundary))
        if len(pivots) != 10:
            raise ValueError(f"pure ideal component {boundary} did not have full rank")
        return 0

    pivots = {}
    extend_row_basis(pivots, ideal_products(a, b))
    ideal_rank = len(pivots)
    # Character averaging lifts every determinant vector in the quotient
    # to a determinant vector upstairs. Its image has dimension
    # dim(I + E_det) - dim(I), computed by extending the ideal basis.
    extend_row_basis(pivots, eigenspace(a, b, Z))
    return len(pivots) - ideal_rank


def read_certificate(path):
    with open(path, "rb") as certificate:
        data = certificate.read(4097)
    if len(data) > 4096:
        raise ValueError("certificate exceeds 4096 bytes")
    lines = data.splitlines()
    line_pattern = rb"[0-9]+ [0-9]+"
    if len(lines) != 6 or any(re.fullmatch(line_pattern, line) is None for line in lines):
        raise ValueError("expected six ASCII lines of the form x-degree y-degree")
    degrees = [tuple(map(int, line.split())) for line in lines]
    if len(set(degrees)) != 6:
        raise ValueError("expected six distinct bidegrees")
    return degrees


def main(argv):
    if len(argv) != 2:
        print(f"usage: {argv[0]} CERTIFICATE", file=sys.stderr)
        return 2
    try:
        degrees = read_certificate(argv[1])
        verify_generators()
        for a, b in degrees:
            multiplicity = determinant_multiplicity(a, b)
            if multiplicity != 1:
                raise ValueError(
                    f"bidegree ({a}, {b}) has determinant multiplicity {multiplicity}, expected 1"
                )
            print(f"bidegree ({a}, {b}) has determinant multiplicity 1")
        for a in range(9):
            for b in range(9):
                if (a,b) not in degrees and determinant_multiplicity(a,b):
                    raise ValueError(f"unexpected surviving degree {(a,b)}")
        for a,b in ((9,0),(0,9)):
            determinant_multiplicity(a,b)  # verifies the full ideal rank
        print("Direct ideal: all 81 bidegrees and pure boundaries, G4 exact dimension 6")
    except (OSError, ValueError) as error:
        print(f"rejected: {error}", file=sys.stderr)
        return 1
    print("Accepted six distinct bidegrees. Verified group order 24 and irreducibility.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
