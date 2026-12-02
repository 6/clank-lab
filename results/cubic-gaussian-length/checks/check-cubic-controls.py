"""Exact controls for the positive cubic witness and ARS Table 1.

Run with Python 3 and SymPy. Mutations "moment", "singular" and "indefinite"
are rejected with exit status 1. All indices below are zero-based.
"""

import argparse
from itertools import combinations, combinations_with_replacement
from math import comb

from sympy import Matrix, Poly, Rational as Q, symbols


def witness(mutation):
    # Shifting both rare yz entries by h preserves the third moments.
    # Shifting the bulk yz entry by -h/31 also preserves the covariance.
    h = {"singular": 1, "indefinite": 2}.get(mutation, 0)
    contrast = 15 if mutation == "moment" else 16
    bulk = 15 * Matrix.eye(3) / 31
    bulk[1, 2] = bulk[2, 1] = -Q(h, 31)
    components = [(Q(31, 32), (0, 0, 0), bulk)]
    for sign in (1, -1):
        rare = Matrix.diag(1, 17, 17)
        rare[1, 2] = rare[2, 1] = h + sign*contrast
        components.append((Q(1, 64), (sign*4, 0, 0), rare))
    return components


def gaussian_moment(indices, mean, cov):
    """Integration by parts, using the multiplicity of each occurrence."""
    if not indices:
        return 1
    i, *tail = indices
    value = mean[i] * gaussian_moment(tail, mean, cov)
    for j, index in enumerate(tail):
        value += cov[i, index] * gaussian_moment(tail[:j] + tail[j+1:], mean, cov)
    return value


def check_witness(components):
    assert all(weight > 0 for weight, _, _ in components)
    assert sum(weight for weight, _, _ in components) == 1
    bad_minors = []
    moments = {}
    for number, (weight, mean, cov) in enumerate(components):
        assert cov.is_symmetric()
        for size in range(1, 4):
            for subset in combinations(range(3), size):
                minor = cov.extract(subset, subset).det()
                if minor <= 0:
                    bad_minors.append((number, subset, minor))
        for degree in range(4):
            for indices in combinations_with_replacement(range(3), degree):
                raw = gaussian_moment(indices, mean, cov)
                moments[indices] = moments.get(indices, 0) + weight*raw

    expected = {key: 0 for key in moments}
    expected.update({(): 1, (0, 0): 1, (1, 1): 1, (2, 2): 1, (0, 1, 2): 2})
    bad_moments = [(key, value, expected[key]) for key, value in moments.items()
                   if value != expected[key]]
    # Zero means identify raw and centered third moments. The six ordered
    # permutations of the three distinct indices contribute to xyz.
    mixed = moments[0, 1, 2]
    print(f"E[XYZ]={mixed}, directional xyz coefficient={6*mixed}, "
          f"mismatches among {len(moments)} moments={len(bad_moments)}, "
          f"nonpositive principal minors among 21={len(bad_minors)}")
    if bad_moments:
        print("First mismatched moment (indices, value, expected):", bad_moments[0])
    if bad_minors:
        print("First failed minor (component, indices, determinant):", bad_minors[0])
    return not (bad_minors or bad_moments)


# Published dimensions, in order of k starting at 3 for each n.
# Améndola, Ranestad and Sturmfels, arXiv:1612.01129v2, p. 13, Table 1.
TABLE_ONE = {
    5: (51,), 6: (71, 82), 7: (94, 111), 8: (120, 144, 160),
    9: (149, 181, 204), 10: (181, 222, 253, 275),
}


def slice_dimension(n, k):
    rank = min(k-1, n)
    m = n-rank
    return comb(n+3, 3) - 1 - max(0, comb(m+2, 3) - rank*m)


def equation_14(n, k):
    return Q(1, 6)*k*(k**2 - 3*(n+4)*k + 3*n*(n+6) + 23) - (n+2)


def check_dimensions():
    n, k = symbols("n k")
    m = n-k+1
    ambient = (n+3)*(n+2)*(n+1)/6 - 1
    unsaturated = ambient - m*(m+1)*(m+2)/6 + (k-1)*m
    assert Poly(unsaturated-equation_14(n, k), n, k).is_zero
    for n, row in TABLE_ONE.items():
        for k, published in enumerate(row, 3):
            assert slice_dimension(n, k) == published
    assert [slice_dimension(*pair) for pair in [(3, 2), (6, 3), (10, 6)]] == [17, 71, 275]

    first_full = []
    for n in range(2, 16):
        ambient = comb(n+3, 3)-1
        for k in range(1, n+2):
            dim = slice_dimension(n, k)
            assert dim == min(ambient, equation_14(n, k))
            if dim == ambient:
                first_full.append(k)
                break
        else:
            raise AssertionError(f"Missing saturation for n={n}")
    # The published *strict* overshoot rule gives a different cutoff at n=2.
    assert [equation_14(2, k) for k in (2, 3, 4)] == [9, 9, 6]
    assert next(k for k in range(1, 15) if equation_14(2, k) > 9) == 14
    print("Table 1: all 15 dimensions match; polynomial identity holds.")
    print(f"First saturation k for n=2..15: {first_full} ({sum(first_full)} checks).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", choices=["moment", "singular", "indefinite"])
    mutation = parser.parse_args().mutate
    if not check_witness(witness(mutation)):
        raise SystemExit(1)
    check_dimensions()
