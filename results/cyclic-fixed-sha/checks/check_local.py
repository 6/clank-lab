"""Finite-field certificate for E = 11a1 at p = 3 and a = 2.

Run with Python 3.8 or newer. Run with --mutate to replace the second
unequal-case witness by three times the first. The checker must exit 1.

The cyclic group C27 and the split group C9 x C3 both have order 27 and
both contain elements of orders 9 and 3. Their quotients by 9 are C9
and C9 x C3, respectively. The checker certifies witness independence
and the 3-part of the full curve order.
"""

import argparse
from dataclasses import dataclass, replace
from math import isqrt
import sys

P = 3
A = 2
MODULUS = P**A
INFINITY = None


@dataclass(frozen=True)
class Case:
    name: str
    q: int
    order: int
    exponents: tuple
    witnesses: tuple


CASES = (
    Case("unequal", 523, 540, (2, 1), ((50, 61), (23, 71))),
    Case("one-factor", 613, 630, (2,), ((289, 272),)),
    Case("two-equal-factor", 62497, 62370, (2, 2), ((120, 9628), (7444, 12886))),
)


class CertificateError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CertificateError(message)


def is_odd_prime(q):
    return q >= 3 and q % 2 == 1 and all(
        q % divisor for divisor in range(3, isqrt(q) + 1, 2)
    )


def rhs(x):
    return ((x - 1) * x - 10) * x - 20


def derivative(x):
    return (3 * x - 2) * x - 10


def count_points(q):
    multiplicity = [0] * q
    for y in range(q):
        multiplicity[(y * y + y) % q] += 1

    # At Z = 0 the homogeneous equation has just [0:1:0].
    # The Z derivative there is 1, so that point is smooth.
    count = 1
    for x in range(q):
        value = rhs(x) % q
        # An affine singularity needs y = -1/2 and rhs'(x) = 0.
        require(
            ((4 * value + 1) % q, derivative(x) % q) != (0, 0),
            f"singular reduction at q={q}, x={x}",
        )
        count += multiplicity[value]
    return count


def on_curve(q, point):
    x, y = point
    return 0 <= x < q and 0 <= y < q and (y * y + y - rhs(x)) % q == 0


def add(q, left, right):
    if left is INFINITY:
        return right
    if right is INFINITY:
        return left

    x1, y1 = left
    x2, y2 = right
    if x1 != x2:
        numerator, denominator = y2 - y1, x2 - x1
    elif (y1 + y2 + 1) % q == 0:
        return INFINITY
    else:
        numerator, denominator = derivative(x1), 2 * y1 + 1

    slope = numerator * pow(denominator, -1, q) % q
    # The x coordinates of the three line intersections sum to 1 + slope^2.
    # Negation sends (x, y) to (x, -1-y).
    x3 = (1 + slope * slope - x1 - x2) % q
    y3 = (slope * (x1 - x3) - y1 - 1) % q
    return x3, y3


def cyclic_subgroup(q, point, order):
    require(on_curve(q, point), f"witness {point} is off the curve")
    multiples = set()
    current = INFINITY
    for _ in range(order):
        multiples.add(current)
        current = add(q, current, point)
    require(
        current is INFINITY and len(multiples) == order,
        f"witness {point} does not have exact order {order}",
    )
    return multiples


def verify(case):
    q = case.q
    require(is_odd_prime(q), f"q={q} is not an odd rational prime")
    require(q % MODULUS == 1, f"q={q} is not 1 modulo {MODULUS}")

    order = count_points(q)
    require(order == case.order, f"claimed curve order {case.order}, counted {order}")
    exponents = case.exponents
    require(
        len(exponents) == len(case.witnesses)
        and all(e > 0 for e in exponents)
        and tuple(sorted(exponents, reverse=True)) == exponents,
        "invalid exponent list",
    )
    primary_size = P**sum(exponents)
    cofactor, remainder = divmod(order, primary_size)
    require(remainder == 0 and cofactor % P != 0, "claimed 3-primary size is incorrect")

    subgroup = {INFINITY}
    for point, exponent in zip(case.witnesses, exponents):
        cyclic = cyclic_subgroup(q, point, P**exponent)
        subgroup = {add(q, left, right) for left in subgroup for right in cyclic}
    require(
        len(subgroup) == primary_size,
        f"dependent witnesses give {len(subgroup)} points, expected {primary_size}",
    )

    # The direct product of the certified cyclic subgroups has the full
    # 3-part of the curve order. Multiplication by 9 is bijective on the
    # prime-to-3 part and truncates each 3-primary exponent at a = 2.
    quotient = tuple(min(A, exponent) for exponent in exponents)
    factors = " x ".join(f"C{P**exponent}" for exponent in quotient)
    return (
        f"{case.name}: q={q}, #E={order}, 3-primary exponents={exponents}, "
        f"E(F_q)/{MODULUS}E(F_q)={factors}"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--mutate", action="store_true", help="test a dependent witness")
    args = parser.parse_args()
    cases = CASES
    if args.mutate:
        case = CASES[0]
        first = case.witnesses[0]
        dependent = add(case.q, add(case.q, first, first), first)
        cases = (replace(case, witnesses=(first, dependent)),)
        print(f"Mutated q={case.q} witness {case.witnesses[1]} to {dependent}", flush=True)

    for case in cases:
        try:
            print(verify(case))
        except CertificateError as error:
            print(f"Rejected q={case.q}: {error}", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
