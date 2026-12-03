"""Reconstruct the tangent and cofactor constraints using polynomial coefficients."""

import argparse
import hashlib
from itertools import permutations

PAIRS = [(i, j) for i in range(3) for j in range(i, 3)]


def monomials(degree):
    return [(a, b, degree - a - b)
            for a in range(degree + 1) for b in range(degree - a + 1)]


def product(left, right, prime):
    result = {}
    for (a, b, c), x in left.items():
        for (i, j, k), y in right.items():
            key = a + i, b + j, c + k
            result[key] = (result.get(key, 0) + x * y) % prime
    return result


def combine(terms, prime):
    result = {}
    for scalar, polynomial in terms:
        for key, value in polynomial.items():
            result[key] = (result.get(key, 0) + scalar * value) % prime
    return result


def hessian_of_monomial(exponents):
    result = []
    for i, j in PAIRS:
        factor = exponents[i] * (exponents[j] - (i == j))
        if factor:
            key = list(exponents)
            key[i] -= 1
            key[j] -= 1
            result.append((tuple(key), factor))
        else:
            result.append(None)
    return result


def hessian(coefficients, derivatives, prime):
    entries = [{} for _ in PAIRS]
    for value, partials in zip(coefficients, derivatives):
        for entry, partial in zip(entries, partials):
            if partial is not None:
                exponent, factor = partial
                entry[exponent] = value * factor % prime
    return [[entries[PAIRS.index(tuple(sorted((i, j))))] for j in range(3)]
            for i in range(3)]


def cofactors(matrix, prime):
    result = []
    for i, j in PAIRS:
        r, s = [a for a in range(3) if a != i]
        t, u = [a for a in range(3) if a != j]
        sign = (-1) ** (i + j)
        result.append(combine([
            (sign, product(matrix[r][t], matrix[s][u], prime)),
            (-sign, product(matrix[r][u], matrix[s][t], prime)),
        ], prime))
    return result


def determinant_polynomial(matrix, prime):
    terms = []
    for perm in permutations(range(3)):
        sign = (-1) ** sum(perm[i] > perm[j] for i, j in PAIRS)
        partial = product(matrix[0][perm[0]], matrix[1][perm[1]], prime)
        terms.append((sign, product(partial, matrix[2][perm[2]], prime)))
    return combine(terms, prime)


def echelon(rows, prime):
    pivots = {}
    independent_rows = []
    for i, values in enumerate(rows):
        row = values[:]
        for j in sorted(pivots):
            factor = row[j]
            if factor:
                row = [(a - factor * b) % prime for a, b in zip(row, pivots[j])]
        first = next((j for j, value in enumerate(row) if value), None)
        if first is not None:
            scale = pow(row[first], -1, prime)
            pivots[first] = [a * scale % prime for a in row]
            independent_rows.append(i)
    return pivots, independent_rows


def annihilator(pivots, columns, prime):
    reduced = {j: row[:] for j, row in pivots.items()}
    for j in sorted(reduced, reverse=True):
        for k in sorted(reduced):
            if k >= j:
                break
            factor = reduced[k][j]
            reduced[k] = [(a - factor * b) % prime
                          for a, b in zip(reduced[k], reduced[j])]
    result = []
    for free in range(columns):
        if free not in reduced:
            row = [0] * columns
            row[free] = 1
            for j, values in reduced.items():
                row[j] = -values[free] % prime
            result.append(row)
    return result


def minor(rows, indices, columns, prime):
    matrix = [[rows[i][j] for j in columns] for i in indices]
    det = 1
    for j in range(len(indices)):
        pivot = next(i for i in range(j, len(indices)) if matrix[i][j])
        if pivot != j:
            matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
            det = -det
        leading = matrix[j][j]
        det = det * leading % prime
        inverse = pow(leading, -1, prime)
        for i in range(j + 1, len(indices)):
            factor = matrix[i][j] * inverse % prime
            if factor:
                matrix[i] = [(a - factor * b) % prime
                             for a, b in zip(matrix[i], matrix[j])]
    return det


def divergence_rows(degree, prime):
    source = monomials(degree)
    targets = monomials(degree - 1)
    rows = [[0] * (6 * len(source)) for _ in range(3 * len(targets))]
    for pair, (a, b) in enumerate(PAIRS):
        for i, j in {(a, b), (b, a)}:
            for k, exponents in enumerate(source):
                if exponents[i]:
                    reduced = list(exponents)
                    reduced[i] -= 1
                    target = j * len(targets) + targets.index(tuple(reduced))
                    rows[target][pair * len(source) + k] = exponents[i] % prime
    return rows


def verify(degree, prime, prefix, divergence):
    source = monomials(degree)
    output = monomials(3 * (degree - 2))
    cofactor_basis = monomials(2 * (degree - 2))
    position = {m: i for i, m in enumerate(output)}
    coefficients = []
    for i in range(len(source)):
        digest = hashlib.sha256(f'{prefix}:{degree}:{i}'.encode('ascii')).digest()
        coefficients.append(int.from_bytes(digest[:4], 'big') % 97)
    partials = [hessian_of_monomial(m) for m in source]
    matrix = hessian(coefficients, partials, prime)
    adj = cofactors(matrix, prime)
    flat = [entry.get(m, 0) for entry in adj for m in cofactor_basis]
    assert any(flat) and any(determinant_polynomial(matrix, prime).values())

    # For each input monomial u, trace(A Hess(u)) has one shifted basis monomial
    # per unknown nonzero coefficient of A, with weight two off the diagonal.
    actions = []
    tangent = []
    for i, values in enumerate(partials):
        locations = []
        for (r, s), partial in zip(PAIRS, values):
            if partial is None:
                locations.extend([(0, 0)] * len(cofactor_basis))
                continue
            (x, y, z), multiplier = partial
            for a, b, c in cofactor_basis:
                locations.append((position[x + a, y + b, z + c],
                                  (1 + (r != s)) * multiplier))
        derivative = [0] * len(output)
        for (index, weight), value in zip(locations, flat):
            derivative[index] = (derivative[index] + weight * value) % prime
        # Independent formula for the coefficient of t in det Hess(f+t*u):
        # subtract the cubic coefficient after an antisymmetric difference.
        delta = [int(k == i) for k in range(len(source))]
        matrices = [hessian([a + sign * b for a, b in zip(coefficients, delta)],
                            partials, prime) for sign in (1, -1)]
        plus, minus = (determinant_polynomial(h, prime) for h in matrices)
        cubic = determinant_polynomial(hessian(delta, partials, prime), prime)
        direct = combine([(pow(2, -1, prime), plus),
                          (-pow(2, -1, prime), minus), (-1, cubic)], prime)
        assert derivative == [direct.get(m, 0) for m in output]
        tangent.append(derivative)
        actions.append(locations)

    tangent_pivots, tangent_indices = echelon(tangent, prime)
    tangent_columns = sorted(tangent_pivots)
    tangent_det = minor(tangent, tangent_indices, tangent_columns, prime)
    normal = annihilator(tangent_pivots, len(output), prime)
    assert all(sum(x * y for x, y in zip(row, n)) % prime == 0
               for row in tangent for n in normal)
    constraints = [[n[location] * weight % prime for location, weight in action]
                   for action in actions for n in normal]
    if divergence:
        constraints.extend(divergence_rows(2 * (degree - 2), prime))
    assert all(sum(x * y for x, y in zip(row, flat)) % prime == 0
               for row in constraints)
    pivots, chosen = echelon(constraints, prime)
    columns = sorted(pivots)
    constraint_det = minor(constraints, chosen, columns, prime)
    print(f'degree={degree} prime={prime} prefix={prefix} divergence={divergence}')
    print(f'coefficients={coefficients}')
    print(f'tangent_shape={len(tangent)}x{len(output)} rank={len(tangent_columns)} '
          f'minor_mod_p={tangent_det}')
    print(f'constraint_shape={len(constraints)}x{len(flat)} rank={len(columns)} '
          f'nullity={len(flat)-len(columns)} minor_mod_p={constraint_det}')
    print(f'tangent_columns={tangent_columns}')
    print(f'constraint_rows={chosen}')
    print(f'constraint_columns={columns}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('degree', type=int, choices=[3, 4, 5])
    parser.add_argument('prime', type=int, choices=[101, 1009])
    parser.add_argument('--alt', action='store_true')
    parser.add_argument('--divergence', action='store_true')
    args = parser.parse_args()
    verify(args.degree, args.prime, 'plane-hessian-alt' if args.alt else 'plane-hessian',
           args.divergence)
