"""Replay the frozen genus-two calculation using exact coefficient polynomials."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from itertools import groupby
from math import isqrt, lcm
from pathlib import Path


RANKS = range(4, 13)


def is_prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))


def prime_powers():
    fields = []
    for p in range(2, 64):
        if is_prime(p):
            q = p
            while q < 64:
                fields.append(q)
                q *= p
    return sorted(fields)


def scaled_margins(a, b, d, q_power):
    """Return the four margins for (a/d, b/d), with positive denominators."""
    a_squared = a * a
    d_squared = d * d
    b_shifted = b + 2 * q_power * d
    return (
        (a_squared - 4 * b * d + 8 * q_power * d_squared, d_squared),
        (16 * q_power * d_squared - a_squared, d_squared),
        (b_shifted, d),
        (b_shifted * b_shifted - 4 * q_power * a_squared, d_squared),
    )


def inputs(q):
    bound = min(q + 1, isqrt(16 * q))
    for u in range(-bound, bound + 1):
        for v in range(-2 * q, 6 * q + 1):
            if 1 + (q + 1) * u + v + q * q <= 0:
                continue
            if all(num >= 0 for num, _ in scaled_margins(u, v, 1, q)):
                yield u, v


def add_scaled(target, source, scale):
    for monomial, coefficient in source.items():
        target[monomial] = target.get(monomial, 0) + scale * coefficient


def multiply(left, right):
    product = {}
    for (i, j), a in left.items():
        for (k, ell), b in right.items():
            monomial = i + k, j + ell
            product[monomial] = product.get(monomial, 0) + a * b
    return product


def composition_sums(q):
    """Compute Shi's unweighted, head-weighted and tail-weighted sums."""
    max_rank = RANKS.stop - 1
    values = [None, {
        (0, 0): Fraction(1 + q * q, q - 1),
        (1, 0): Fraction(q + 1, q - 1),
        (0, 1): Fraction(1, q - 1),
    }]
    for j in range(2, max_rank + 1):
        t = Fraction(1, q**j)
        factor = 1 / (t * (1 - t) * (1 - q * t))
        values.append(multiply(values[-1], {
            (0, 0): factor * (1 + q * q * t**4),
            (1, 0): factor * (t + q * t**3),
            (0, 1): factor * t * t,
        }))

    # Appending part k contributes v_k and a denominator depending only
    # on k and the previous last part h. Reversal converts head weights
    # to last-part weights without changing the composition weight.
    edge = [None] + [Fraction(1, 1 - q**j) for j in range(1, max_rank + 1)]
    ending = [None]
    mass, head, tail = [None], [None], [None]
    for j in range(1, max_rank + 1):
        row = [None]
        for k in range(1, j):
            prefix = {}
            for h in range(1, j - k + 1):
                add_scaled(prefix, ending[j - k][h], edge[h + k])
            row.append(multiply(prefix, values[k]))
        row.append(values[j])
        ending.append(row)

        mass.append({})
        head.append({})
        tail.append({})
        for k, term in enumerate(row[1:], 1):
            add_scaled(mass[j], term, 1)
            add_scaled(head[j], term, q ** (k + 1))
            add_scaled(tail[j], term, Fraction(1, q**k))
    return mass, head, tail


def integer_columns(polynomial, scale):
    """Arrange scaled integer coefficients for Horner evaluation in u then v."""
    columns = []
    for j in range(max(j for _, j in polynomial) + 1):
        degree = max(i for i, exponent in polynomial if exponent == j)
        columns.append(tuple(
            int(scale * polynomial.get((i, j), 0)) for i in range(degree, -1, -1)
        ))
    return tuple(columns)


def rank_polynomials(q):
    mass, head, tail = composition_sums(q)
    for n in RANKS:
        q_power = q**n
        d = mass[n - 1]
        alpha = multiply(d, {(0, 0): q + 1, (1, 0): 1})
        add_scaled(alpha, head[n - 1], 1)
        add_scaled(alpha, tail[n - 1], -1)
        for j in range(1, n - 1):
            add_scaled(alpha, multiply(tail[j], mass[n - 1 - j]), -1)

        a = alpha.copy()
        add_scaled(a, d, -(q_power + 1))
        b = {}
        add_scaled(b, mass[n], q_power - 1)
        add_scaled(b, d, 2 * q_power)
        add_scaled(b, alpha, -(q_power + 1))

        scale = lcm(*(c.denominator for polynomial in (d, a, b) for c in polynomial.values()))
        yield n, q_power, scale, [integer_columns(p, scale) for p in (d, a, b)]


def horner(coefficients, x):
    value = 0
    for coefficient in coefficients:
        value = value * x + coefficient
    return value


def specialize(columns, u):
    return tuple(horner(column, u) for column in reversed(columns))


def get_witness(q_power, scale, d, a, b):
    # At T=1 the unnormalized numerator is (Q-1) times the mass.
    mass_n = (1 + q_power**2) * d + (1 + q_power) * a + b
    return tuple(map(str, (
        Fraction(d, scale), Fraction(a, d), Fraction(b, d),
        Fraction(mass_n, (q_power - 1) * scale),
    )))


def calculate_field(q, witness=None):
    polynomials = tuple(rank_polynomials(q))
    minima = {n: [None] * 4 for n in RANKS}
    witness_values = None
    digest = hashlib.sha256()
    count = 0
    for u, group in groupby(inputs(q), key=lambda pair: pair[0]):
        values = [v for _, v in group]
        count += len(values)
        digest.update(''.join(f'{u},{v}\n' for v in values).encode('ascii'))
        for n, q_power, scale, columns in polynomials:
            d_poly, a_poly, b_poly = (specialize(p, u) for p in columns)
            current_minima = minima[n]
            for v in values:
                d = horner(d_poly, v)
                a = horner(a_poly, v)
                b = horner(b_poly, v)
                if d <= 0:
                    raise ValueError(f'nonpositive mass at q={q}, n={n}, u={u}, v={v}')
                for i, (num, den) in enumerate(scaled_margins(a, b, d, q_power)):
                    if num < 0:
                        raise ValueError(f'negative margin {i + 1} at q={q}, n={n}, u={u}, v={v}')
                    old = current_minima[i]
                    if old is None or num * old[1] < old[0] * den:
                        current_minima[i] = num, den, u, v
                if (n, u, v) == witness:
                    witness_values = get_witness(q_power, scale, d, a, b)

    if witness is not None and witness_values is None:
        raise ValueError(f'witness absent from field q={q}: {witness}')
    ranks = []
    for n, row in minima.items():
        ranks.append({'n': n, 'minima': [
            {'value': str(Fraction(num, den)), 'u': u, 'v': v} for num, den, u, v in row
        ]})
    return {'q': q, 'count': count, 'inputs_sha256': digest.hexdigest(), 'ranks': ranks}, witness_values


def verify(certificate, fields):
    if set(certificate) != {'fields'} or [row['q'] for row in certificate['fields']] != fields:
        raise ValueError('certificate does not have the full ordered field inventory')
    for q, claimed in zip(fields, certificate['fields']):
        expected, _ = calculate_field(q)
        if json.dumps(claimed, sort_keys=True) != json.dumps(expected, sort_keys=True):
            raise ValueError(f'certificate differs from exact replay at q={q}')


def main():
    fields = prime_powers()
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--field', type=int, choices=fields)
    mode.add_argument('--check', type=Path, metavar='CERTIFICATE')
    args = parser.parse_args()
    try:
        if args.field is not None:
            record, _ = calculate_field(args.field)
            print(json.dumps(record, separators=(',', ':')))
        elif args.check is not None:
            sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
            from certificate_format import replay_bytes

            certificate = json.loads(replay_bytes(args.check.read_bytes()))
            verify(certificate, fields)
            print(f'Exact replay passed for {len(fields)} fields and {len(RANKS)} ranks.')
        else:
            certificate = {'fields': [calculate_field(q)[0] for q in fields]}
            print(json.dumps(certificate, separators=(',', ':')))
    except (IndexError, KeyError, OSError, TypeError, ValueError) as error:
        parser.exit(status=1, message=f'{error}\n')


if __name__ == '__main__':
    main()
