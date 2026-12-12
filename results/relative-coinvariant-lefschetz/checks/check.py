"""Check the two ranks over Q, with the Python standard library or Singular."""
import argparse
import itertools
import json
import subprocess
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def hilbert(m):
    """Coefficient list of the product of the four geometric series."""
    counts = Counter(sum(j * n for j, n in enumerate(exps, 1))
                     for exps in itertools.product(range(m), repeat=4))
    return [counts[i] for i in range(10 * (m - 1) + 1)]


def monomials(degree, cutoff):
    """Exponent tuples of given weight in Q[a,b,c,d]/a^cutoff."""
    for d in range(degree // 4 + 1):
        for c in range((degree - 4*d) // 3 + 1):
            rest = degree - 4*d - 3*c
            for b in range(rest // 2 + 1):
                a = rest - 2*b
                if a < cutoff:
                    yield (a, b, c, d)


def power_sums(top, cutoff):
    """Newton recurrence for p_j=sum x_i^j in the truncated polynomial ring."""
    sums = [{}]
    for j in range(1, top + 1):
        current = Counter()
        for k in range(1, min(j, 4) + 1):
            sign = 1 if k % 2 else -1
            terms = {(0, 0, 0, 0): k} if j == k else sums[j-k]
            for exp, coeff in terms.items():
                shifted = list(exp)
                shifted[k-1] += 1
                if shifted[0] < cutoff:
                    current[tuple(shifted)] += sign * coeff
        sums.append({exp: v for exp, v in current.items() if v})
    return sums


def cokernel(m, degree, cutoff):
    # In characteristic zero the first four power sums of x_i^m generate
    # the same ideal as the four elementary symmetric functions of x_i^m.
    powers = power_sums(min(degree, 4*m), cutoff)
    basis = {exp: i for i, exp in enumerate(monomials(degree, cutoff))}
    pivots = {}
    for j in range(m, min(degree, 4*m) + 1, m):
        for shift in monomials(degree-j, cutoff):
            row = {}
            for exp, value in powers[j].items():
                product = tuple(x+y for x, y in zip(exp, shift))
                if product in basis:
                    row[basis[product]] = Fraction(value)
            while row:
                lead = min(row)
                coeff = row[lead]
                if lead not in pivots:
                    pivots[lead] = {i: v/coeff for i, v in row.items()}
                    break
                for i, v in pivots[lead].items():
                    row[i] = row.get(i, 0) - coeff*v
                    if not row[i]:
                        del row[i]
    return len(basis) - len(pivots)


def singular_cases():
    version = subprocess.check_output(["Singular", "--version"], text=True)
    if "(44105," not in version:
        raise ValueError("expected Singular 4.4.1p5 (44105)")
    output = subprocess.check_output(["Singular", "-q", str(HERE / "ranks.sing")],
                                     text=True, stderr=subprocess.STDOUT)
    # Singular may return status zero on script errors. Accept only a complete
    # two-case transcript with the expected field labels and Hilbert functions.
    lines = iter(output.splitlines())
    cases = {}
    for m, k in ((2, 2), (7, 12)):
        if next(lines) != f"m={m} k={k}":
            raise ValueError("unexpected Singular case header")
        series = {}
        for label in ("A", "W", "H"):
            field, values = next(lines).split()
            if field != label:
                raise ValueError("unexpected Singular series")
            series[label] = list(map(int, values.split(",")))
            if len(series[label]) != 10*(m-1)+1:
                raise ValueError("incomplete Singular series")
        if series["A"] != hilbert(m):
            raise ValueError("Singular quotient disagrees with complete intersection formula")
        cases[m] = series
    if list(lines):
        raise ValueError("unexpected trailing Singular output")
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", action="store_true")
    parser.add_argument("certificate", nargs="?", type=Path, default=HERE / "certificate.json")
    args = parser.parse_args()
    cases = singular_cases() if args.singular else None

    def rank(m, degree, k):
        codim = (cases[m]["W" if k == 1 else "H"][degree]
                 if cases is not None else cokernel(m, degree, k))
        return hilbert(m)[degree] - codim

    # Known strong Lefschetz A(2,4), degrees 4 -> 5 and 4 -> 6.
    if (rank(2, 5, 1), rank(2, 6, 2)) != (2, 2):
        raise ValueError("strong Lefschetz control failed")
    observed = {
        "rank_e1_from_24": rank(7, 25, 1),
        "rank_e1_pow12_from_24": rank(7, 36, 12),
        "hilbert_24_through_36": hilbert(7)[24:37],
    }
    if json.loads(args.certificate.read_text()) != observed:
        raise ValueError(f"certificate mismatch; computed {observed}")
    print(json.dumps(observed))


if __name__ == "__main__":
    main()
