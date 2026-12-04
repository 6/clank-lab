#!/usr/bin/env python3
"""Exact CM seed check for D=-11, conductor 7, characteristic 19.

Run with Python 3 or as an executable. The --corrupt option adds 19 to
the witness's constant coefficient and must fail the exact product check.
Use --expect FILE for a shared JSON object, or --expect - to read it
from stdin. The standalone default is the same object.

Put t=(eta(tau)/eta(7*tau))^4 on X0(7). Newman's eta-quotient criterion
applies: the weight is zero, the two exponent sums are -24 and 24,
and 7^(-4) is a square. The eta product gives t=q^(-1)+O(1) at infinity
and has no zeros or poles in the upper half-plane. The Fricke involution
w7 sends t to 49/t by eta inversion. The two cusps are infinity and zero,
so t has just one simple pole and is a coordinate on X0(7).

Let B(t)=(t^2+13*t+49)*(t^2+5*t+1)^3. Both j(7*tau) and B(t)/t
have poles of order at most 7 at infinity and at most 1 at zero.
For j(7*tau), the latter follows from j(7*w7(tau))=j(tau).
The code checks B(t)/t=q^(-7)+744+O(q^2) by the eta product.
Since j(7*tau)=q^(-7)+744+O(q^7), their difference has a zero of
order at least 2 and at most one simple pole, so it vanishes.
Fricke gives j(tau)=B(49/t)/(49/t). See Maier, Tables 4 and 5:
https://arxiv.org/abs/math/0611041

The maximal-order j for D=-11 is -32768 (Bilu et al., Table 1):
https://arxiv.org/abs/1410.1806
Set A(t)=t^7*(j(tau)+32768), a monic polynomial in t of degree 8.
The specialized cyclic-isogeny polynomial is
    Phi7(-32768,Y) = Res_t(A(t), Y*t-B(t)) / A(0).
Indeed the resultant is the product of Y*t-B(t) over the fiber
of j(tau)=-32768, and the product of those eight t's is A(0).
Each resultant evaluation is the determinant of multiplication
by Y*t-B(t) on Z[t]/(A). Nine integer evaluations suffice to check
the degree-eight polynomial identity with the witness product.

Since -11 is a nonsquare mod 7, all eight 7-isogenies descend.
Equivalently, index-7 sublattices L of the maximal order O correspond
to lines in O/7O = F_49. The order Z+7O stabilizes each line, and O
stabilizes none. Thus each target has endomorphism ring of conductor 7.
Also O*L=O, so homothetic such lattices differ by a unit of O, and
O has only the units +/-1. The eight targets are distinct. The ring
class polynomial of discriminant -539 is irreducible over Q by CM, so
it divides the rational specialization and equals it by degree.
Each degree-four factor over Q(sqrt(77)) is therefore irreducible there.
"""

import argparse
import json

# F(Y)=a(Y)+b(Y)*w, w=(1+sqrt(77))/2, w^2-w-19=0.
# Pairs are in ascending degree. The conjugate sends w to 1-w.
# F is the factor with negative sqrt(77) coefficient in its Y^3 term.
WITNESS = (
    (103896912696464893916723379223005929406464, -21257756538765336010578022209440270254080),
    (386992111990651951072447019816272789504, -79180260235911925396678998706001805312),
    (-200197108055029583357417721327255552, 40961194357546256183199026299011072),
    (26406503221989985937015399940096, -5402884793329670220598463954944),
    (1, 0),
)


EXPECTED_MULTIPLICITIES = {
    "quartic_at_sqrt77_plus_1": 2,
    "quartic_at_sqrt77_minus_1": 1,
    "product": 3,
}


def mul(left, right):
    product = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return product


def evaluate(poly, x):
    value = 0
    for coefficient in reversed(poly):
        value = value * x + coefficient
    return value


def verify_cusp_expansion(b):
    # u=q*t. Factors with 7|n cancel in the eta quotient.
    u = [1]
    for n in (1, 2, 3, 4, 5, 6, 8):
        factor = [1] + [0] * (n - 1) + [-1]
        for _ in range(4):
            u = mul(u, factor)[:9]
    # Multiply the desired identity by q^7*u and compare modulo q^9.
    lhs = [0] * 9
    power = [1]
    for k, coefficient in enumerate(b):
        shift = 8 - k
        for i, term in enumerate(power[:9 - shift]):
            lhs[shift + i] += coefficient * term
        power = mul(power, u)[:9]
    rhs = mul(u, [1, 0, 0, 0, 0, 0, 0, 744])[:9]
    if lhs != rhs:
        raise SystemExit("FAIL: cusp expansion")


def determinant(matrix):
    """Fraction-free Bareiss elimination with row pivoting."""
    sign, previous = 1, 1
    size = len(matrix)
    for k in range(size - 1):
        pivot_row = next((i for i in range(k, size) if matrix[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            matrix[k], matrix[pivot_row] = matrix[pivot_row], matrix[k]
            sign = -sign
        pivot = matrix[k][k]
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                numerator = pivot * matrix[i][j] - matrix[i][k] * matrix[k][j]
                matrix[i][j], remainder = divmod(numerator, previous)
                if remainder:
                    raise ArithmeticError("non-exact Bareiss division")
            matrix[i][k] = 0
        previous = pivot
    return sign * matrix[-1][-1]


def resultant_at(a, b, y):
    # Both A and B are monic in t of degree 8. Reduce Y*t-B modulo A.
    column = [a[i] - b[i] for i in range(8)]
    column[1] += y
    columns = [column]
    for _ in range(7):
        # Multiply the column by t modulo A to get the next column.
        column = [c - column[-1] * a[i]
                  for i, c in enumerate([0] + column[:-1])]
        columns.append(column)
    return determinant([list(row) for row in zip(*columns)])


def multiplicity(poly, root, prime):
    poly = [c % prime for c in poly]
    count = 0
    while len(poly) > 1:
        quotient = [0] * (len(poly) - 1)
        quotient[-1] = poly[-1]
        for i in range(len(quotient) - 1, 0, -1):
            quotient[i - 1] = (poly[i] + root * quotient[i]) % prime
        if (poly[0] + root * quotient[0]) % prime:
            break
        poly = quotient
        count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description="Check the exact CM period seed.")
    parser.add_argument("--corrupt", action="store_true",
                        help="add 19 to the witness constant to exercise rejection")
    parser.add_argument("--expect", type=argparse.FileType("r", encoding="utf-8"),
                        metavar="FILE", help="read expected multiplicities from FILE or -")
    options = parser.parse_args()
    expected = EXPECTED_MULTIPLICITIES
    if options.expect is not None:
        with options.expect as expectation_file:
            try:
                expected = json.load(expectation_file)
            except ValueError as error:
                raise SystemExit("FAIL: invalid expected multiplicities JSON: %s" % error)
        if (not isinstance(expected, dict) or expected.keys() != EXPECTED_MULTIPLICITIES.keys()
                or any(type(count) is not int or count < 0 for count in expected.values())):
            raise SystemExit("FAIL: expected all three multiplicity keys with nonnegative integers")

    quadratic = [1, 5, 1]
    b = mul([49, 13, 1], mul(mul(quadratic, quadratic), quadratic))
    verify_cusp_expansion(b)

    # A=t^7*(B(49/t)/(49/t) + 32768).
    a = [c * 49**k // 49 for k, c in enumerate(b)][::-1]
    a[7] += 32768

    rational, omega_part = map(list, zip(*WITNESS))
    if options.corrupt:
        rational[0] += 19
    # (a+b*w)*(a+b*(1-w)) = a*(a+b)-19*b^2.
    conjugate_rational = [r + c for r, c in zip(rational, omega_part)]
    product = [ab - 19 * b2 for ab, b2 in
               zip(mul(rational, conjugate_rational), mul(omega_part, omega_part))]
    for y in range(9):
        if resultant_at(a, b, y) != a[0] * evaluate(product, y):
            raise SystemExit("FAIL: witness product differs from Phi7(-32768,Y) at Y=%d" % y)

    # sqrt(77)=1 in F_19 gives w=1. Conjugation gives the w=0 evaluation.
    prime = 19
    root = 1728 % prime
    first = [c % prime for c in conjugate_rational]
    second = [r % prime for r in rational]
    counts = tuple(multiplicity(poly, root, prime) for poly in (first, second, product))
    actual = dict(zip(EXPECTED_MULTIPLICITIES, counts))
    if actual != expected:
        raise SystemExit("FAIL: expected multiplicities %s, computed %s"
                         % (json.dumps(expected, sort_keys=True), json.dumps(actual, sort_keys=True)))
    print("PASS: F times its conjugate equals Phi7(-32768,Y) = H_-539(Y)")
    print("sqrt(77) -> 1, j=1728 -> 18 in F_19")
    print("F coefficients (ascending):", first)
    print("Conjugate coefficients (ascending):", second)
    print("Root multiplicities in F, conjugate, and product:", *counts)


if __name__ == "__main__":
    main()
