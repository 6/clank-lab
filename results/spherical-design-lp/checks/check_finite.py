"""Exact dyadic Taylor enclosures for integer dimension blocks."""
from fractions import Fraction
from math import comb, isqrt
from argparse import ArgumentParser
from pathlib import Path

ORDER = 3
SCALE = 1 << 112


def ceil_div(n, d):
    return -(-n // d)


class Taylor:
    __slots__ = ("coefficients", "norm", "error")

    def __init__(self, coefficients, error=0):
        self.coefficients = coefficients
        self.norm = sum(map(abs, coefficients))
        self.error = error

    @classmethod
    def integer(cls, n):
        return cls((SCALE * n,) + (0,) * ORDER)

    def __add__(self, other):
        coefficients = tuple(a + b for a, b in zip(self.coefficients, other.coefficients))
        return Taylor(coefficients, self.error + other.error)

    def __neg__(self):
        return self.scale(-1)

    def __sub__(self, other):
        return self + (-other)

    def scale(self, n):
        return Taylor(tuple(a * n for a in self.coefficients), self.error * abs(n))

    def __mul__(self, other):
        convolution = [0] * (2 * ORDER + 1)
        for i, a in enumerate(self.coefficients):
            if a:
                for j, b in enumerate(other.coefficients):
                    convolution[i + j] += a * b
        rounded = tuple(a // SCALE for a in convolution[:ORDER + 1])
        error = sum(a % SCALE for a in convolution[:ORDER + 1])
        error += sum(map(abs, convolution[ORDER + 1:]))
        error += self.norm * other.error + other.norm * self.error
        error += self.error * other.error
        return Taylor(rounded, ceil_div(error, SCALE))

    def inverse(self):
        center = self.coefficients[0]
        lower = self.lower()
        if lower <= 0:
            raise Unresolved("Denominator enclosure includes zero")
        coefficients = [SCALE * SCALE // center]
        for k in range(1, ORDER + 1):
            numerator = -sum(self.coefficients[j] * coefficients[k - j] for j in range(1, k + 1))
            coefficients.append(numerator // center)
        approximate = Taylor(tuple(coefficients))
        residual = ONE - self * approximate
        error = ceil_div((residual.norm + residual.error) * SCALE, lower)
        return Taylor(tuple(coefficients), error)

    def lower(self):
        return 2 * self.coefficients[0] - self.norm - self.error


ZERO = Taylor.integer(0)
ONE = Taylor.integer(1)


def positive_radius_squared(e, a):
    """Upper bound from absolute row sums of the finite Jacobi matrix."""
    scale = 1 << 24
    magnitudes = [0]
    for j in range(1, e):
        square = Fraction(j * (j + a - 2), (2 * j + a - 2) ** 2)
        root = isqrt(square.numerator * scale**2 // square.denominator)
        if root**2 * square.denominator < square.numerator * scale**2:
            root += 1
        magnitudes.append(root)
    magnitudes.append(0)
    bound = max(magnitudes[j] + magnitudes[j + 1] for j in range(e))
    return (Fraction(bound, scale) + Fraction(1, a)) ** 2


def spherical_moments(d, n):
    values = [Fraction(1)]
    for j in range(n):
        values.append(values[-1] * Fraction(2 * j + 1, d + 2 * j))
    return values


def tail_bounds(e, a, b, candidates):
    """Yield exact upper bounds for the interior absolute contribution times M."""
    radius_squared = positive_radius_squared(e, a)
    cardinality_upper = comb(b + e - 1, e) + comb(b + e - 2, e - 1)
    moments = spherical_moments(a, e)
    interior = [cardinality_upper * value - 1 for value in moments]
    u_moments = [Fraction(1)]
    radius_powers = [Fraction(1)]
    complement_powers = [Fraction(1)]
    for m in candidates:
        for j in range(len(radius_powers), m + 1):
            u_moments.append(u_moments[-1] * Fraction(2 * j - 1, a + 2 * j - 3))
            radius_powers.append(radius_powers[-1] * radius_squared)
            complement_powers.append(complement_powers[-1] * (1 - radius_squared))
        weighted = sum(
            comb(m, j) * interior[min(j, e)] * radius_powers[max(j - e, 0)]
            * u_moments[m - j] for j in range(m + 1)
        )
        if weighted < 1 or radius_squared >= 1:
            yield m, weighted
            continue
        uniform = (cardinality_upper - 1) * sum(
            comb(m, j) * radius_powers[j] * complement_powers[m - j]
            * u_moments[m - j] for j in range(m + 1)
        )
        yield m, min(weighted, uniform)


def reverse_jacobi(e, d, k):
    coefficients = [ONE]
    previous = ZERO
    for j in range(1, min(e, k) + 1):
        numerator = coefficients[-1].scale(e - j + 1)
        numerator -= previous.scale((e - j + 2) * (e - j + 1))
        divisor_inverse = (d + Taylor.integer(2 * e - 1 - j)).scale(j).inverse()
        previous = coefficients[-1]
        coefficients.append(numerator * divisor_inverse)
    return coefficients


def reciprocal_series(c, k):
    """Invert in z using a triangular recurrence with correlated d throughout."""
    inverse = [ONE]
    for j in range(1, k + 1):
        value = ZERO
        for i in range(1, min(j + 1, len(c))):
            value += c[i] * inverse[j - i]
        inverse.append(-value)
    return inverse


def jacobi_moments(e, d, k):
    """Return the moments at index e from paths of the monic Jacobi matrix."""
    d_minus_two = d - Taylor.integer(2)
    highest = e + k // 2
    diagonal = []
    subdiagonal = [ZERO]
    for j in range(highest + 1):
        center = d + Taylor.integer(2 * j - 2)
        ratio = center.inverse()
        diagonal.append(d_minus_two * ratio * (center + Taylor.integer(2)).inverse())
        if j:
            subdiagonal.append((d_minus_two + Taylor.integer(j)).scale(j) * ratio * ratio)
    mass = [ZERO] * (highest + 1)
    mass[e] = ONE
    moments = [ONE]
    for steps in range(1, k + 1):
        reach = min(steps, k - steps)
        low = max(0, e - reach)
        high = min(highest, e + reach)
        updated = [ZERO] * (highest + 1)
        for j in range(low, high + 1):
            value = mass[j] * diagonal[j]
            if j:
                value += mass[j - 1]
            if j < highest:
                value += mass[j + 1] * subdiagonal[j + 1]
            updated[j] = value
        mass = updated
        moments.append(mass[e] if steps % 2 == 0 else -mass[e])
    return moments


def convolution(a, b, k):
    result = []
    for j in range(k + 1):
        value = ZERO
        for i in range(j + 1):
            value += a[i] * b[j - i]
        result.append(value)
    return result


def common_series(e, d, max_k):
    inverse = reciprocal_series(reverse_jacobi(e, d, max_k), max_k)
    squared = convolution(inverse, inverse, max_k)
    moments = jacobi_moments(e, d, max_k)
    common = convolution(squared, moments, max_k)
    for j in range(1, max_k + 1):
        common[j] += common[j - 1]
    return common


def check_degree(l, d, k, common):
    value = common[k]
    q = ONE
    for j in range(2, k + 1, 2):
        q = q.scale(-(l - j + 2) * (l - j + 1))
        q *= (d + Taylor.integer(2 * l - 2 - j)).scale(j).inverse()
        value += q * common[k - j]
    return value


class Unresolved(Exception):
    pass


class NegativeSign(Exception):
    pass


def exact_radau(e, d, l):
    """Independent singleton fallback via reduction modulo (x-1) pi_e."""
    jacobi = [Fraction(1)]
    previous = Fraction(0)
    for j in range(1, e + 1):
        numerator = (e - j + 1) * jacobi[-1] - (e - j + 2) * (e - j + 1) * previous
        previous = jacobi[-1]
        jacobi.append(numerator / (j * (2 * e + d - 1 - j)))
    jacobi.reverse()
    divisor = [-jacobi[0]]
    divisor.extend(jacobi[j - 1] - jacobi[j] for j in range(1, e + 1))
    remainder = [Fraction(0)] * (l + 1)
    remainder[l] = Fraction(1)
    for j in range(2, l + 1, 2):
        remainder[l - j] = -remainder[l - j + 2] * Fraction(
            (l - j + 2) * (l - j + 1), j * (2 * l + d - 2 - j)
        )
    for j in range(l, e, -1):
        coefficient = remainder.pop()
        if coefficient:
            for i, term in enumerate(divisor):
                remainder[j - e - 1 + i] -= coefficient * term
    moments = spherical_moments(d, e // 2)
    return sum(remainder[2 * j] * moment for j, moment in enumerate(moments))


def check_degrees(e, a, b, first, last):
    if first > last:
        return 0, 0
    max_k = last - 2 * e - 1
    d = Taylor(((a + b) * SCALE // 2, (b - a) * SCALE // 2) + (0,) * (ORDER - 1))
    common = common_series(e, d, max_k)
    fallbacks = 0
    zeros = 0
    for l in range(first, last + 1):
        k = l - 2 * e - 1
        if check_degree(l, d, k, common).lower() >= 0:
            continue
        if a < b:
            raise Unresolved(f"Taylor bound inconclusive at l={l}")
        exact = exact_radau(e, a, l)
        if exact < 0:
            raise NegativeSign(f"e={e} d={a} l={l} monic_Q={exact}")
        fallbacks += 1
        zeros += exact == 0
    return fallbacks, zeros


def check_row(row):
    e, a, b, tail, first, last = row
    expected = first == 2 * e + 1 and last == tail - 1
    if not expected or tail < 2 * e + 1 or tail % 2:
        raise ValueError("Degree ranges must cover exactly from 2e+1 to the even tail cutoff")
    if next(tail_bounds(e, a, b, [tail // 2]))[1] >= 1:
        raise ValueError("The manifest tail cutoff did not pass")
    return check_degrees(e, a, b, first, last)


def begin(e):
    return e * e + 2


def manifest_rows(path, first_e, last_e):
    expect_e, expect_dimension = first_e, begin(first_e)
    with path.open() as manifest:
        for line in manifest:
            row = tuple(map(int, line.split()))
            if len(row) != 6:
                raise ValueError("Each manifest row must contain six integers")
            e, a, b, tail, first, last = row
            if e != expect_e or e > last_e or a != expect_dimension or not a <= b <= 4095:
                raise ValueError(f"Dimension partition has a gap, overlap or unexpected row {row}")
            if first != 2 * e + 1 or last != tail - 1 or tail < 2 * e + 1 or tail % 2:
                raise ValueError(f"Degree partition has a gap, overlap or invalid tail {row}")
            yield row
            expect_dimension = b + 1
            if expect_dimension == 4096:
                expect_e += 1
                expect_dimension = begin(expect_e)
    if expect_e != last_e + 1:
        raise ValueError("Dimension partition ended before the end of the domain")


def verify(path, first_e, last_e, structure_only=False):
    count = points = triples = fallbacks = zeros = 0
    for row in manifest_rows(path, first_e, last_e):
        e, a, b, tail, first, last = row
        if not structure_only:
            row_fallbacks, row_zeros = check_row(row)
            fallbacks += row_fallbacks
            zeros += row_zeros
        count += 1
        points += b - a + 1
        triples += (b - a + 1) * (last - first + 1)
    print(f"e={first_e}..{last_e} dimensions={points} intervals={count} "
          f"finite_triples={triples} fallbacks={fallbacks} zeros={zeros}")


def main():
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for command in ("replay", "structure"):
        verifier = commands.add_parser(command, help="replay certificate or validate partition only")
        verifier.add_argument("manifest", type=Path)
        verifier.add_argument("--e", type=int)
    probe = commands.add_parser("probe", help="compute one exact monic Radau value")
    probe.add_argument("e", type=int)
    probe.add_argument("d", type=int)
    probe.add_argument("l", type=int)

    args = parser.parse_args()
    if args.command == "probe":
        if args.e < 1 or args.d < 3 or args.l <= 2 * args.e:
            parser.error("probe expects e >= 1, d >= 3, l > 2e")
        exact = exact_radau(args.e, args.d, args.l)
        print(f"e={args.e} d={args.d} l={args.l} monic_Q={exact}")
        return int(exact < 0)
    if args.e is not None and not 2 <= args.e <= 63:
        parser.error("e must be between 2 and 63")
    first_e, last_e = (2, 63) if args.e is None else (args.e, args.e)
    verify(args.manifest, first_e, last_e, structure_only=args.command == "structure")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
