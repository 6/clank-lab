"""Recover two point-count controls using Mozgovoy–Reineke interpolation."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import accumulate, product
from math import prod
from pathlib import Path

from replay import calculate_field


def point_counts(q):
    non_square = next(c for c in range(2, q) if pow(c, (q - 1) // 2, q) == q - 1)

    def multiply(x, y):
        a, b = x
        c, d = y
        return (a * c + non_square * b * d) % q, (a * d + b * c) % q

    def count(extension):
        points = list(product(range(q), range(q) if extension else (0,)))
        squares = Counter(multiply(y, y) for y in points)
        total = 1
        for x in points:
            x2 = multiply(x, x)
            x5 = multiply(multiply(x2, x2), x)
            if q == 3:
                a, b = x2[0] + 1, x2[1]  # y^2 = x^5 + x^2 + 1
            else:
                a, b = -x[0], -x[1]  # y^2 = x^5 - x
            total += squares[((x5[0] + a) % q, (x5[1] + b) % q)]
        return total

    return count(False), count(True)


def compositions(total):
    if total == 0:
        yield ()
    for part in range(1, total + 1):
        for suffix in compositions(total - part):
            yield (part, *suffix)


def completed_numerator(q, n, u, v):
    """Return the five coefficients from Mozgovoy–Reineke, Theorem 7.2."""
    def artin(t):
        return 1 + u * t + v * t**2 + q * u * t**3 + q * q * t**4

    def zeta(t):
        return artin(t) / ((1 - t) * (1 - q * t) * t)

    pole = Fraction(1, q)
    values = [None, artin(pole) / ((1 - pole) * pole)]
    for j in range(2, n):
        values.append(values[-1] * zeta(Fraction(q ** (j - 1))))

    terms = []
    for parts in compositions(n - 1):
        powers = [q**j for j in (0, *accumulate(parts))]
        edges = [1 - q ** (a + b) for a, b in zip(parts, parts[1:])]
        weight = prod(values[k] for k in parts) / prod(edges)
        terms.append((powers, edges, weight))

    def evaluate(t):
        total = Fraction(0)
        for powers, edges, weight in terms:
            summand = zeta(t) / (1 - q * powers[1] * t)
            for i, edge in enumerate(edges, start=1):
                shift = powers[i - 1] * t
                summand -= edge * shift * zeta(powers[i] * t) / (
                    (1 - shift) * (1 - q * powers[i + 1] * t)
                )
            shift = powers[-2] * t
            summand -= shift * zeta(powers[-1] * t) / (1 - shift)
            total += weight * summand
        return t * (1 - t) * (1 - q**n * t) * total

    nodes = tuple(Fraction(-j) for j in range(1, 6))
    coefficients = [Fraction(0)] * 5
    for x in nodes:
        basis = [evaluate(x)]
        for y in nodes:
            if x == y:
                continue
            basis.append(Fraction(0))
            for k in range(len(basis) - 1, -1, -1):
                basis[k] = ((basis[k - 1] if k else 0) - y * basis[k]) / (x - y)
        coefficients = [a + b for a, b in zip(coefficients, basis)]
    if sum(a * (-6)**j for j, a in enumerate(coefficients)) != evaluate(Fraction(-6)):
        raise ValueError('extra interpolation node failed')
    return coefficients


def reference(q):
    n = 5 if q == 3 else 12
    n1, n2 = point_counts(q)
    u = n1 - 1 - q
    v, remainder = divmod(n2 - 1 - q * q + u * u, 2)
    if remainder:
        raise ValueError(f'nonintegral rank-one numerator at q={q}')
    numerator = completed_numerator(q, n, u, v)
    d = numerator[0]
    a, b = numerator[1] / d, numerator[2] / d
    beta = sum(numerator) / (q**n - 1)
    if numerator[3:] != [q**n * a * d, q**(2 * n) * d]:
        raise ValueError(f'interpolated functional equation failed at q={q}')
    values = list(map(str, (d, a, b, beta)))
    if q == 3 and ((n1, n2, u, v) != (6, 18, 2, 6) or values[1:] != [
        str(Fraction(647_236_404_674, 113_086_929_897)), '70054530582/1396134937',
        '27365533240541792/154806795',
    ]):
        raise ValueError('historical rank-five control failed')
    return {'q': q, 'n': n, 'n1': n1, 'n2': n2, 'u': u, 'v': v, 'values': values}


def recover(q, reference_row):
    if reference_row['q'] != q:
        raise ValueError(f'reference field mismatch at q={q}')
    witness = tuple(reference_row[k] for k in ('n', 'u', 'v'))
    record, values = calculate_field(q, witness)
    if tuple(reference_row['values']) != values:
        raise ValueError(f'exact control mismatch at q={q}, witness={witness}')
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('q', type=int, choices=(3, 61))
    parser.add_argument('--recover', type=Path, metavar='REFERENCE')
    args = parser.parse_args()
    if args.recover is None:
        result = reference(args.q)
    else:
        row = json.loads(args.recover.read_text(encoding='ascii'))
        result = recover(args.q, row)
    print(json.dumps(result, separators=(',', ':')))


if __name__ == '__main__':
    main()
