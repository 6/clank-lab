"""Check the examples by expansion in labeled variables over the rationals."""
from collections import defaultdict
from fractions import Fraction
from functools import cache


def add_multiple(target, source, scale):
    for monomial, coefficient in source.items():
        value = target.get(monomial, 0) + scale * coefficient
        if value:
            target[monomial] = value
        else:
            target.pop(monomial, None)


def multiply(left, right):
    product = defaultdict(int)
    for a, x in left.items():
        for b, y in right.items():
            product[tuple(i + j for i, j in zip(a, b))] += x * y
    return {key: value for key, value in product.items() if value}


def partitions(weight, maximum):
    if weight == 0:
        yield ()
        return
    for first in range(min(weight, maximum), 0, -1):
        for tail in partitions(weight - first, first):
            yield (first,) + tail


def rational_rank(columns):
    pivots = {}
    for column in columns:
        remainder = column.copy()
        while remainder:
            pivot = max(remainder)
            scale = remainder[pivot]
            if pivot in pivots:
                add_multiple(remainder, pivots[pivot], -scale)
            else:
                pivots[pivot] = {k: Fraction(v, scale) for k, v in remainder.items()}
                break
    return len(pivots)


def check_point(r, s, q, t, degree, example=False):
    q, t = Fraction(q), Fraction(t)
    one = {(0,) * (r + s): 1}
    moments = {}
    for h in range(1, degree + 1):
        y_weight = -(1 - t**h) / (1 - q**h)
        moments[h] = {}
        for i in range(r + s):
            powers = [0] * (r + s)
            powers[i] = h
            moments[h][tuple(powers)] = 1 if i < r else y_weight

    @cache
    def image(parts):
        if not parts:
            return one
        return multiply(moments[parts[0]], image(parts[1:]))

    for weight in range(degree + 1):
        columns = []
        for parts in partitions(weight, weight):
            # One coefficient per orbit gives coordinates for a symmetric polynomial.
            columns.append({
                powers: coefficient for powers, coefficient in image(parts).items()
                if all(a >= b for a, b in zip(powers[:r], powers[1:r]))
                and all(a >= b for a, b in zip(powers[r:], powers[r + 1:]))
            })
        rank = rational_rank(columns)
        expected = len(columns) - int(weight == degree)
        if rank != expected:
            raise ValueError(f"weight {weight}: rank {rank}, expected {expected}")
    print(f"r={r}, s={s}, q={q}, t={t}: full rank below {degree}; "
          f"rank {rank} of {len(columns)} at {degree}")

    if example:
        elementary = [one]
        for k in range(1, degree + 1):
            total = {}
            for h in range(1, k + 1):
                add_multiple(total, multiply(elementary[k - h], moments[h]),
                             Fraction((-1)**(h - 1), k))
            elementary.append(total)
        relation = {}
        for j, coefficient in enumerate((225, -98, 36, -8)):
            add_multiple(relation, multiply(elementary[8 - j], elementary[j]),
                         coefficient)
        if relation:
            raise ValueError("degree-eight relation has a nonzero coefficient")
        print("Every monomial coefficient of 225 e8 - 98 e7 e1 + 36 e6 e2 - 8 e5 e3 is zero.")


if __name__ == "__main__":
    check_point(1, 1, 2, Fraction(1, 2), 3)
    check_point(1, 1, 4, Fraction(1, 2), 4)
    check_point(2, 2, 2, 2, 9)
    check_point(2, 2, 2, Fraction(-1, 2), 8, example=True)
