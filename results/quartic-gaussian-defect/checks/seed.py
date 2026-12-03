"""Rebuild the ordered integer Jacobian at the (8, 11) specialization."""

from collections import defaultdict
from itertools import combinations_with_replacement

from flint import nmod_mat


def product(left, right):
    coefficients = defaultdict(int)
    for a, u in left.items():
        for b, v in right.items():
            coefficients[tuple(sorted(a + b))] += u * v
    return coefficients


def linear_combination(*terms):
    coefficients = defaultdict(int)
    for scalar, polynomial in terms:
        for term, value in polynomial.items():
            coefficients[term] += scalar * value
    return coefficients


def component_columns(draws):
    # Coordinate 0 is z. The covariance is I + R R^T.
    mean = {(0,): 1}
    mean.update({(j + 1,): draws[j] % 19 - 9 for j in range(8)})
    rows = [[draws[8 + 8 * i + j] % 7 - 3 for j in range(8)] for i in range(8)]
    covariance = {}
    pairs = list(combinations_with_replacement(range(1, 9), 2))
    for i, j in pairs:
        entry = int(i == j) + sum(u * v for u, v in zip(rows[i - 1], rows[j - 1]))
        covariance[i, j] = entry if i == j else 2 * entry
    a2 = product(mean, mean)
    b = linear_combination((1, a2), (1, covariance))
    fourth = linear_combination((3, product(b, b)), (-2, product(a2, a2)))
    dmean = product(mean, linear_combination((12, b), (-8, a2)))
    yield fourth
    for j in range(1, 9):
        yield product(dmean, {(j,): 1})
    for i, j in pairs:
        yield product(b, {(i, j): 6 if i == j else 12})


def check():
    draws = []
    state = 20261202
    columns = []
    for _ in range(11):
        draws.clear()
        for _ in range(72):
            state = 48271 * state % 2147483647
            draws.append(state)
        columns.extend(component_columns(draws))
    rows = list(combinations_with_replacement(range(9), 4))
    if (len(rows), len(columns)) != (495, 495):
        raise ValueError("Unexpected Jacobian dimensions")
    matrix = [[column.get(row, 0) % 1009 for column in columns] for row in rows]
    minor = nmod_mat([row[:494] for row in matrix[:494]], 1009)
    if int(minor.det()) != 729 or nmod_mat(matrix, 1009).rank() != 494:
        raise ValueError("Seed determinant or rank disagrees")
    print("Seed (8,11): leading 494-square minor 729 mod 1009, full rank 494")
