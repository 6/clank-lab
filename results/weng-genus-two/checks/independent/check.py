#!/usr/bin/env python3
"""Independent integer replay of the genus-two rank-n quartic conditions."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from math import isqrt, lcm
from pathlib import Path


def prime_powers_below(limit):
    powers = set()
    for p in range(2, limit):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        power = p
        while power < limit:
            powers.add(power)
            power *= p
    return sorted(powers)


FIELD_SIZES = prime_powers_below(64)


def margins(Q, A, B, D):
    """Integer multiples of the margins for a=A/D and b=B/D."""
    edge = B + 2 * Q * D
    return (
        A * A - 4 * B * D + 8 * Q * D * D,
        16 * Q * D * D - A * A,
        edge,
        edge * edge - 4 * Q * A * A,
    )


def weil_inputs(q):
    # Enumerate the rectangle with v outermost. Sort only for certificate I/O.
    candidates = []
    max_trace = isqrt(16 * q)
    for v in range(-2 * q, 6 * q + 1):
        for u in range(-max_trace, max_trace + 1):
            if abs(u) > q + 1 or (q + 1) * u + v + 1 + q * q <= 0:
                continue
            if min(margins(q, u, v, 1)) >= 0:
                candidates.append((u, v))
    return sorted(candidates)


class Replay:
    def __init__(self, q, last_rank):
        self.q = q
        size = last_rank - 1
        self.power = [q**i for i in range(2 * last_rank + 1)]

        # v_hat[j] is an integer affine-product numerator divided by mass_den[j].
        self.mass_den = [1, q - 1]
        for j in range(2, last_rank):
            h = self.power[j - 1]
            self.mass_den.append(self.mass_den[-1] * h * (h - 1) * (q * h - 1))

        # F[m][j] stores the composition weight ending at j, multiplied by D[m].
        self.single = [1]
        self.links = [[]]
        den = [1]
        for m in range(1, last_rank):
            divisors = [
                [self.mass_den[j] * den[m - j] * (self.power[j + d] - 1)
                 for d in range(1, m - j + 1)]
                for j in range(1, m)
            ]
            den.append(lcm(self.mass_den[m], *(d for row in divisors for d in row)))
            self.single.append(den[m] // self.mass_den[m])
            self.links.append([[-(den[m] // d) for d in row] for row in divisors])

        self.taylor_den = [1, 1]
        self.taylor_scale = [[], []]
        for n in range(2, last_rank + 1):
            divisors = [self.power[k] * den[k] * den[n - 1 - k] for k in range(n)]
            common = lcm(*divisors)
            self.taylor_den.append(common)
            self.taylor_scale.append([common // divisor for divisor in divisors])

        self.weights = [
            [(1, self.power[j], self.power[2 * j],
              self.power[m - j], self.power[2 * (m - j)])
             for j in range(1, m + 1)]
            for m in range(size + 1)
        ]

    def coefficients(self, u, v, first_rank):
        q = self.q
        n1 = q + 1 + u
        s2 = q * q + q + 1 + (q + 1) * u + v
        last_rank = len(self.single)
        mass = [1, 1 + (q + 1) * u + v + q * q]
        for j in range(2, last_rank):
            h = self.power[j - 1]
            # Horner evaluation of P(h).
            value = (((q * q * h + q * u) * h + v) * h + u) * h + 1
            mass.append(mass[-1] * value)

        ending = [[]]
        # Right moments R0, R1, R2 and unsigned left moments L1, L2.
        moments = [(1, 0, 0, 0, 0)]
        for m in range(1, last_rank):
            row = [
                mass[j] * sum(w * f for w, f in zip(link, ending[m - j], strict=True))
                for j, link in enumerate(self.links[m], 1)
            ]
            row.append(self.single[m] * mass[m])
            ending.append(row)
            moments.append(tuple(
                sum(f * w for f, w in zip(row, weights, strict=True))
                for weights in zip(*self.weights[m], strict=True)
            ))

        for n in range(first_rank, last_rank + 1):
            scale = self.taylor_scale[n]
            right0, right1, right2, _, _ = moments[n - 1]
            right1 *= q
            right2 *= q * q
            z0 = scale[0] * right0
            z1 = scale[0] * (n1 * right0 + right1)
            z2 = scale[0] * (s2 * right0 + n1 * right1 + right2)
            for k in range(1, n):
                _, _, _, left1, left2 = moments[k]
                right0, right1, _, _, _ = moments[n - 1 - k]
                k_power = self.power[k]
                z1 -= scale[k] * left1 * right0
                z2 -= scale[k] * (
                    (left2 + left1 * k_power * n1) * right0
                    + left1 * k_power * q * right1
                )
            Q = self.power[n]
            yield n, z1 - (1 + Q) * z0, z2 - (1 + Q) * z1 + Q * z0, z0

    def field(self, first_rank):
        counts = 0
        digest = hashlib.sha256()
        minima = {n: [None] * 4 for n in range(first_rank, len(self.single) + 1)}
        for u, v in weil_inputs(self.q):
            counts += 1
            digest.update(f"{u},{v}\n".encode("ascii"))
            for n, A, B, D in self.coefficients(u, v, first_rank):
                if D <= 0:
                    raise ValueError(f"nonpositive constant coefficient at {(self.q, u, v, n)}")
                D2 = D * D
                denominators = (D2, D2, D, D2)
                bounds = margins(self.power[n], A, B, D)
                for index, (value, divisor) in enumerate(zip(bounds, denominators, strict=True)):
                    if value < 0:
                        key = self.q, u, v, n
                        raise ValueError(f"margin {index + 1} negative at {key}")
                    best = minima[n][index]
                    if best is None or value * best[1] < best[0] * divisor:
                        minima[n][index] = value, divisor, u, v

        if counts == 0:
            raise ValueError(f"no Weil inputs at q={self.q}")
        return dict(q=self.q, count=counts, inputs_sha256=digest.hexdigest(), ranks=[
            dict(n=n, minima=[dict(value=str(Fraction(value, divisor)), u=u, v=v)
                             for value, divisor, u, v in bounds])
            for n, bounds in minima.items()
        ])


def control_quartics():
    replay = Replay(3, 5)
    cases = dict((n, (A, B, D)) for n, A, B, D in replay.coefficients(2, 6, 2))
    A, B, D = cases[2]
    a, b = Fraction(A, D), Fraction(B, D)
    if D <= 0 or a != Fraction(14, 3) or b != 18:
        raise ValueError("rank-two F3 quartic coefficient control failed")
    # At T=1 the degree-zero mass of the next rank is the pole coefficient
    # with the common q^(n(n-1)/2) factor omitted.
    qn = 9
    mass = Fraction(D, replay.taylor_den[2]) * (1 + (1 + qn) * a + b + qn**2) / (qn - 1)
    if mass != 220:
        raise ValueError("rank-two F3 mass control failed")
    A, B, D = cases[5]
    if (D <= 0 or Fraction(A, D) != Fraction(647_236_404_674, 113_086_929_897)
            or Fraction(B, D) != Fraction(70054530582, 1396134937)):
        raise ValueError("rank-five F3 quartic coefficient control failed")


def curve_61_input():
    """Count points of y² = x^5 - x over F_61 and its quadratic extension."""
    q = 61
    squares = {x * x % q for x in range(1, q)}
    nonsquare = next(x for x in range(1, q) if x not in squares)

    def character(value):
        value %= q
        if value == 0:
            return 0
        return 1 if value in squares else -1

    def multiply(left, right):
        a, b = left
        c, d = right
        return (a * c + nonsquare * b * d) % q, (a * d + b * c) % q

    n1 = q + 1 + sum(character(x**5 - x) for x in range(q))
    n2 = q * q + 1
    for a in range(q):
        for b in range(q):
            x = (a, b)
            x2 = multiply(x, x)
            x4 = multiply(x2, x2)
            c, d = multiply(x4, x)
            n2 += character((c - a)**2 - nonsquare * (d - b)**2)
    u = n1 - q - 1
    v, remainder = divmod(n2 - q * q - 1 + u * u, 2)
    if remainder or (u, v) not in weil_inputs(q):
        raise ValueError("point counts gave a polynomial outside the cover")
    return n1, n2, u, v


def compositions(total):
    if total == 0:
        yield ()
    for first in range(1, total + 1):
        for tail in compositions(total - first):
            yield (first, *tail)


def interpolate_control(q, u, v, n):
    """Evaluate the literal composition sum at three negative rational points."""
    def qpower(i):
        return Fraction(q)**i

    def p(t):
        return (((q * q * t + q * u) * t + v) * t + u) * t + 1

    def completed(t):
        return p(t) / (t * (1 - t) * (1 - q * t))

    masses = [1, Fraction(p(1), q - 1)]
    for rank in range(2, n):
        masses.append(masses[-1] * completed(qpower(-rank)))

    samples = []
    Q = q**n
    for t in (Fraction(-1, q), Fraction(-2, q), Fraction(-3, q)):
        cut_value = [completed(q**k * t) for k in range(n)]
        total = Fraction(0)
        for parts in compositions(n - 1):
            weight = Fraction(1)
            for part in parts:
                weight *= masses[part]
            for a, b in zip(parts, parts[1:]):
                weight /= 1 - q**(a + b)

            value = cut_value[0] / (1 - q**(parts[0] + 1) * t)
            cut = 0
            for a, b in zip(parts, parts[1:]):
                cut += a
                lhs = 1 - qpower(a - cut) / t
                rhs = 1 - q**(cut + b + 1) * t
                value += (1 - q**(a + b)) * cut_value[cut] / (lhs * rhs)
            value += cut_value[n - 1] / (1 - qpower(parts[-1] - n + 1) / t)
            total += weight * value

        y = t * (1 - t) * (1 - Q * t) * total
        samples.append([1 + Q**2 * t**4, t + Q * t**3, t * t, y])

    # Gauss-Jordan interpolation in the reciprocal basis.
    for col in range(3):
        pivot = next(i for i in range(col, 3) if samples[i][col])
        samples[pivot], samples[col] = samples[col], samples[pivot]
        samples[col] = [value / samples[col][col] for value in samples[col]]
        for i in range(3):
            if i != col:
                factor = samples[i][col]
                samples[i] = [a - factor * b
                              for a, b in zip(samples[i], samples[col], strict=True)]
    return tuple(row[-1] for row in samples)


def hard_control():
    q, n = 61, 12
    n1, n2, u, v = curve_61_input()
    replay = Replay(q, n)
    _, A, B, D = next(replay.coefficients(u, v, n))
    expected = tuple(Fraction(x, replay.taylor_den[n]) for x in (D, A, B))
    if expected != interpolate_control(q, u, v, n):
        raise ValueError("rank-twelve F61 interpolation disagrees with the recurrence")
    print(json.dumps(dict(q=q, n=n, N1=n1, N2=n2, u=u, v=v,
                          a=str(Fraction(A, D)), b=str(Fraction(B, D)),
                          p0_without_prefactor=str(expected[0]))))


def verify_field(expected, actual):
    q = expected["q"]
    if actual["q"] != q:
        raise ValueError(f"missing or out-of-order field q={q}: got q={actual['q']}")
    if actual["count"] != expected["count"] or actual["inputs_sha256"] != expected["inputs_sha256"]:
        raise ValueError(f"changed input cover at q={q}")
    n_expected = [row["n"] for row in expected["ranks"]]
    n_actual = [row["n"] for row in actual["ranks"]]
    if n_actual != n_expected:
        raise ValueError(f"missing, extra or out-of-order rank at q={q}")
    for correct, supplied in zip(expected["ranks"], actual["ranks"], strict=True):
        n = correct["n"]
        if len(supplied["minima"]) != 4:
            raise ValueError(f"missing or extra margin at q={q}, n={n}")
        for i, (want, got) in enumerate(zip(correct["minima"], supplied["minima"], strict=True), 1):
            if Fraction(want["value"]) != Fraction(got["value"]):
                raise ValueError(f"changed margin {i} at q={q}, n={n}")
            if (want["u"], want["v"]) != (got["u"], got["v"]):
                raise ValueError(f"changed witness for margin {i} at q={q}, n={n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, nargs="*")
    parser.add_argument("--first-rank", type=int, default=4, choices=range(2, 13))
    parser.add_argument("--last-rank", type=int, default=12, choices=range(2, 13))
    parser.add_argument("--certificate", type=argparse.FileType("rb"))
    parser.add_argument("--hard-control", action="store_true")
    args = parser.parse_args()
    if args.first_rank > args.last_rank:
        parser.error("--first-rank must be at most --last-rank")
    if args.q != sorted(set(args.q)) or any(q not in FIELD_SIZES for q in args.q):
        parser.error("field sizes must be distinct prime powers below 64 in increasing order")
    try:
        control_quartics()
        if args.hard_control:
            if args.q or args.certificate:
                parser.error("--hard-control runs separately")
            hard_control()
            return 0

        fields = args.q or FIELD_SIZES
        supplied = None
        if args.certificate is not None:
            sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
            from certificate_format import replay_bytes

            supplied = json.loads(replay_bytes(args.certificate.read()))["fields"]
        results = []
        for index, q in enumerate(fields):
            if supplied is not None:
                if index >= len(supplied):
                    raise ValueError(f"missing field q={q} at end of certificate")
                if supplied[index]["q"] != q:
                    raise ValueError(f"missing or out-of-order field q={q}: got q={supplied[index]['q']}")
            record = Replay(q, args.last_rank).field(args.first_rank)
            if supplied is not None:
                verify_field(record, supplied[index])
            results.append(record)
        if supplied is not None and len(supplied) != len(results):
            raise ValueError("extra field after final case")
        print(json.dumps(dict(fields=results), separators=(",", ":")))
    except (ValueError, KeyError, TypeError, ZeroDivisionError, StopIteration) as error:
        print(f"REJECT {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
