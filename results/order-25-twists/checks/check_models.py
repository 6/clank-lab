"""Exact X_0(25) model and reduction checks. Run with Python 3."""

from argparse import ArgumentParser


def add(*polys):
    size = max(map(len, polys))
    values = [sum(p[i] for p in polys if i < len(p)) for i in range(size)]
    while len(values) > 1 and values[-1] == 0:
        values.pop()
    return tuple(values)


def scale(n, poly):
    return tuple(n * c for c in poly)


def mul(left, right):
    values = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            values[i + j] += a * b
    return add(tuple(values))


def power(poly, exponent):
    result = (1,)
    for _ in range(exponent):
        result = mul(result, poly)
    return result


def valuation_at_zero(poly):
    return next(i for i, c in enumerate(poly) if c)


def j_pair(u, v, plus):
    """Homogenize Maier's two degree-six j maps at z = u/v."""
    a, b = (10, 5) if plus else (250, 3125)
    term = add(power(u, 2), scale(a, mul(u, v)), scale(b, power(v, 2)))
    denominator = mul(u, power(v, 5)) if plus else mul(power(u, 5), v)
    return power(term, 3), denominator


def at(poly, point):
    return sum(c * point ** i for i, c in enumerate(poly))


def require(condition, label):
    if not condition:
        raise ValueError(label)


def check(mutation=None):
    s = (0, 1)
    f = (1, 5, 14 if mutation == "middle" else 15, 25, 25)
    x = ((1,), mul(s, f))
    y = (f, power(s, 5))
    start = j_pair(*x, plus=False)
    middle_x = j_pair(*x, plus=True)
    middle_y = j_pair(*y, plus=False)
    end = j_pair(*y, plus=mutation != "orientation")
    require(mul(middle_x[0], middle_y[1]) == mul(middle_y[0], middle_x[1]),
            "middle j-invariant")
    poles = tuple(valuation_at_zero(den) - valuation_at_zero(num)
                  for num, den in (start, middle_x, end))
    require(poles == (1, 5, 25), "cusp pole orders")
    require(all(num[0] == 1 for num, _ in (start, middle_x, end)), "cusp units")

    prime = 7
    num, den = (at(poly, 1) % prime for poly in start)
    j = num * pow(den, -1, prime) % prime
    c = j * pow(1728 - j, -1, prime) % prime
    require((j, c) == (1, 3), "two-division specialization")
    constant = 0 if mutation == "torsion" else 2 * c
    residues = tuple((x0 ** 3 + 3 * c * x0 + constant) % prime for x0 in range(prime))
    require(0 not in residues, "rational two-torsion")
    require(residues == (6, 2, 4, 4, 1, 1, 3), "two-division residues")

    # At s = 43 the short model has a nodal reduction at the protected prime 43.
    prime = 43
    num, den = (at(poly, 43) % prime for poly in start)
    c = num * pow((1728 * den - num) % prime, -1, prime) % prime
    c4 = -144 * c % prime
    delta = -1728 * c ** 2 * (c + 1) % prime
    minus_c6 = 1728 * c % prime
    require(c == prime - 1 and c4 and delta == 0, "multiplicative reduction")
    require(pow(minus_c6, (prime - 1) // 2, prime) == 1, "split reduction")
    return poles, residues


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--corrupt", choices=("middle", "orientation", "torsion"))
    args = parser.parse_args()
    poles, residues = check(args.corrupt)
    print(f"Exact middle identity; cusp pole orders {poles}; two-division values mod 7 {residues}.")
    print("At s = 43 the source model has split multiplicative reduction at 43.")
    if args.self_test:
        for change, expected in (("middle", "middle j-invariant"),
                                 ("orientation", "cusp pole orders"),
                                 ("torsion", "rational two-torsion")):
            try:
                check(change)
            except ValueError as error:
                if str(error) != expected:
                    raise
            else:
                raise ArithmeticError(f"corruption survived: {change}")
            print(f"Rejected {change} corruption at {expected}.")
