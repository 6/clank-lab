#!/usr/bin/env python3
"""Replay the frozen genus-two rank-two and rank-three finite certificate."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path


def prime_power(q):
    for p in range(2, q):
        if q % p == 0:
            # The smallest divisor greater than one is prime.
            while q % p == 0:
                q //= p
            return q == 1
    return q >= 2


def margins(q, a, b):
    return a * a - 4 * b + 8 * q, 16 * q - a * a, b + 2 * q, (b + 2 * q) ** 2 - 4 * q * a * a


def inputs(q):
    for u in range(-q - 1, q + 2):
        for v in range(-2 * q, 6 * q + 1):
            jacobian_order = 1 + (q + 1) * u + v + q * q
            if jacobian_order > 0 and min(margins(q, u, v)) >= 0:
                yield u, v


def completed(q, u, v, j):
    x = q**j
    numerator = (((x + u) * x + v) * x + q * u) * x + q * q
    return Fraction(numerator, x * (x - 1) * (x - q))


def coefficients(q, u, v):
    """Return (rank, a, b, preceding mass, mass) in the paper's normalization."""
    points = q + 1 + u
    jacobian_order = 1 + (q + 1) * u + v + q * q
    mass_one = Fraction(jacobian_order, q - 1)
    q_squared = q * q
    d = q_squared - 1
    volume_two = mass_one * completed(q, u, v, 2)
    mass_two = volume_two - mass_one**2 / d
    if min(mass_one, mass_two) <= 0:
        raise ValueError(f"nonpositive normalizing mass at {(q, u, v)}")

    # Evaluate the closed rank-two mass and coefficient expressions.
    a_value_two = q_squared + points - Fraction(1, q)
    b_value_two = a_value_two + Fraction(jacobian_order, d) + Fraction(2, q)
    a_two = a_value_two - q_squared - 1
    b_two = d * b_value_two + 2 * q_squared - (q_squared + 1) * a_value_two

    q_cubed = q**3
    volume_three = volume_two * completed(q, u, v, 3)
    mass_three = volume_three - 2 * mass_one * volume_two / (q_cubed - 1) + mass_one**3 / d**2
    first_two = q_cubed * volume_two - q_squared * mass_one**2 / d
    last_two = volume_two / q_squared - mass_one**2 / (q * d)
    a_value_three = points + (first_two - last_two - mass_one**2 / q) / mass_two
    b_value_three = mass_three / mass_two
    a_three = a_value_three - q_cubed - 1
    b_three = (q_cubed - 1) * b_value_three + 2 * q_cubed - (q_cubed + 1) * a_value_three
    return (2, a_two, b_two, mass_one, mass_two), (3, a_three, b_three, mass_two, mass_three)


def field(q):
    digest = hashlib.sha256()
    count = 0
    best = {n: [None] * 4 for n in (2, 3)}
    for u, v in inputs(q):
        count += 1
        digest.update(f"{u},{v}\n".encode("ascii"))
        for n, a, b, _, _ in coefficients(q, u, v):
            for index, value in enumerate(margins(q**n, a, b)):
                if value < 0:
                    raise ValueError(f"negative margin {index + 1} at {(q, n, u, v)}: {value}")
                current = best[n][index]
                if current is None or value < current[0]:
                    best[n][index] = value, u, v
    if count == 0:
        raise ValueError(f"empty field q={q}")
    ranks = [
        dict(n=n, minima=[dict(value=str(value), u=u, v=v) for value, u, v in best[n]])
        for n in (2, 3)
    ]
    return dict(q=q, count=count, inputs_sha256=digest.hexdigest(), ranks=ranks)


def canonical(record):
    return json.dumps(record, separators=(",", ":"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, nargs="?", help="replay one field in the frozen range")
    parser.add_argument("--certificate", type=Path, help="compare against a saved exact replay")
    args = parser.parse_args()
    fields = [q for q in range(2, 64) if prime_power(q)]
    if args.q is not None:
        if args.q not in fields:
            parser.error("q must be a prime power below 64")
        fields = [args.q]
    try:
        result = canonical(dict(fields=[field(q) for q in fields]))
        if args.certificate is not None:
            sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
            from certificate_format import replay_bytes

            if replay_bytes(args.certificate.read_bytes()) != (result + "\n").encode("ascii"):
                raise ValueError("certificate differs from the exact replay")
    except (KeyError, OSError, TypeError, ValueError) as error:
        print(f"REJECT {error}", file=sys.stderr)
        return 1
    print(result)
    return 0


if __name__ == "__main__":
    sys.exit(main())
