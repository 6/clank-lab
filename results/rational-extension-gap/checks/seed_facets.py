"""Count facets in the paired prismatoid for the Chistikov et al. seed.

In the affine hull sum(x)=1, write an inequality as d*x + a*t >= 0.
The bottom simplex forces d >= 0. The rays with a >= 0 are exactly the
coordinate facets and the bottom: each coordinate vanishes on a stabilized
top column, and the bottom spans a facet. For a < 0, set a=-1. The facets
in this slice biject with its vertices. Pair averaging gives the covering
polyhedron {u >= 0: M^T u >= 1} times [1,infinity) for the extra coordinate.
At a vertex, each positive pair has just one nonzero member (otherwise
shift within the pair). After fixing these signs, the slice is a face
linearly isomorphic to the cover. The new coordinate equals 1 at a vertex.
Thus a cover vertex of support s gives 2^(s+1) facets, all containing the
top exactly when every original column is tight. The bottom is omitted.

Source: arXiv:1605.06848, Theorem 2 (journal DOI 10.1137/16M1078835,
Theorem 3.1). Theorem TeX and original source archive SHA-256 respectively:
04d9073ef4f9387edc17ebc12dc8b2ba885266ca860a1af9edba96b4cf57ee72
2f1dcdb2c61841b662b48e4bea39945796cf1b436beffc52f496087f483f2238
"""
import argparse
import hashlib
import re
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, lcm
from pathlib import Path

SOURCE_SHA256 = "04d9073ef4f9387edc17ebc12dc8b2ba885266ca860a1af9edba96b4cf57ee72"

# Columns 1--6 are M', columns 7--11 are W_epsilon.
SEED = """
5/44 5/11 85/121 0 0 0           0 133/165 640/2233 0 0
0 0 0 2/11 3/11 7/33             1/111540 0 0 17209/58047 997/5082
1/11 1/44 2/121 1/44 15/88 17/88   114721/892320 1/146850 17/506 385/1759 2921/203280
1/44 1/44 8/121 1/44 19/88 5/24    47/1248 413/5874 1/102718 2915/10554 4381/203280
3/11 3/11 12/121 8/11 2/11 2/33    36/169 22/267 18674/51359 1/116094 3252/4235
1/2 5/22 14/121 1/22 7/44 43/132  276953/446160 1009/24475 16239/51359 1100/5277 1/101640
"""


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def check_source(path, matrix):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == SOURCE_SHA256, "unexpected source TeX hash")
    theorem = data.decode().split(r"\end{theorem}", 1)[0]
    blocks = re.findall(r"(?m)^\\begin\{pmatrix\}\s*\n(.*?)\\end\{pmatrix\}", theorem, re.S)
    require(len(blocks) == 2, "expected the two displayed matrix blocks")
    rows = [[] for _ in matrix]
    for block in blocks:
        lines = re.split(r"\\\\\[\\dis\]", block.strip())
        for row, line in zip(rows, lines, strict=True):
            values = re.sub(r"\\frac\{(\d+)\}\{(\d+)\}", r"\1/\2", line)
            row.extend(Fraction(cell.strip()) for cell in values.split("&"))
    require(rows == matrix, "embedded entries differ from the source theorem")


def integer_solution(system):
    """Exact square solve; return primitive (numerators..., denominator), or None."""
    n = len(system)
    if n == 0:
        return (1,)
    a = [row.copy() for row in system]
    previous = 1
    for j in range(n - 1):
        pivot_row = next((i for i in range(j, n) if a[i][j]), None)
        if pivot_row is None:
            return None
        a[j], a[pivot_row] = a[pivot_row], a[j]
        pivot = a[j][j]
        for i in range(j + 1, n):
            for k in range(j + 1, n + 1):
                value = pivot * a[i][k] - a[i][j] * a[j][k]
                a[i][k], rem = divmod(value, previous)
                require(rem == 0, "nonexact fraction-free elimination step")
        previous = pivot
    den = abs(a[-1][-2])
    if den == 0:
        return None
    nums = [0] * n
    for i in reversed(range(n)):
        value = den * a[i][-1] - sum(a[i][j] * nums[j] for j in range(i + 1, n))
        nums[i], rem = divmod(value, a[i][i])
        require(rem == 0, "nonintegral determinant-scaled solution")
    common = gcd(den, *nums)
    return tuple(x // common for x in [*nums, den])


def integer_columns(matrix):
    """Represent each nonnegative stochastic column as integer coefficients and RHS."""
    columns = []
    for c in zip(*matrix, strict=True):
        require(min(c) >= 0 and sum(c) == 1, "a source column is not stochastic")
        den = lcm(*(x.denominator for x in c))
        columns.append(tuple(int(x * den) for x in c) + (den,))
    require(columns and all(any(row) for row in matrix), "empty column set or unused row")
    return columns


def cover_vertices(matrix):
    """Exhaust all supports and independent tight bases, deduplicating degenerate bases."""
    cols = integer_columns(matrix)
    n = len(matrix)
    vertices = {}
    systems = 0
    # Exactly n-s coordinate inequalities are tight on support S. This point is
    # a vertex iff the tight covering rows restricted to S span all s dimensions.
    for s in range(n + 1):
        for support in combinations(range(n), s):
            restricted = [[*(c[i] for i in support), c[-1]] for c in cols]
            for basis in combinations(restricted, s):
                systems += 1
                sol = integer_solution(basis)
                if sol is None or any(x <= 0 for x in sol[:-1]):
                    continue
                nums = [0] * n
                for i, x in zip(support, sol[:-1], strict=True):
                    nums[i] = x
                v = (*nums, sol[-1])
                if v in vertices:
                    continue
                slacks = [sum(c[i] * nums[i] for i in support) - c[-1] * v[-1]
                          for c in cols]
                if min(slacks) >= 0:
                    vertices[v] = max(slacks) == 0
    require(systems == comb(n + len(cols), n), "incomplete basis enumeration")
    return systems, vertices


def convex_weights(vertices, n):
    """Represent the all-ones point by all-tight vertices in homogeneous coordinates."""
    # This face contains 1 by stochasticity. Every row has a positive entry,
    # which bounds its coordinate on the all-tight face. The face is therefore
    # a polytope. Carathéodory supplies an independent subset of <= n+1 vertices.
    # The last row enforces that the barycentric weights sum to 1.
    for size in range(1, min(n + 1, len(vertices)) + 1):
        for chosen in combinations(vertices, size):
            rows = [[*(v[i] for v in chosen), 1] for i in range(n + 1)]
            for indices in combinations(range(n + 1), size):
                sol = integer_solution([rows[i] for i in indices])
                if sol is None:
                    continue
                nums, den = sol[:-1], sol[-1]
                if min(nums) > 0 and all(sum(x * y for x, y in zip(nums, row[:-1], strict=True))
                                         == den for row in rows):
                    return [(Fraction(x * v[-1], den), v)
                            for x, v in zip(nums, chosen, strict=True)]
                break  # independent columns give at most one possible solution
    raise ValueError("all-ones point missing from convex hull of the all-tight vertices")


def oriented_normal(u, signs):
    return tuple(2 * x if j == side else 0 for x, side in zip(u, signs, strict=True)
                 for j in (0, 1)) + (-1,)


def verify_signs(weights, n):
    require(all(w > 0 for w, _ in weights) and sum(w for w, _ in weights) == 1,
            "invalid convex coefficients")
    stabilized = [(w, tuple(Fraction(x, v[-1]) for x in v[:-1]) + (1,))
                  for w, v in weights]
    count = 0
    for signs in product((0, 1), repeat=n + 1):
        summands = [(w, oriented_normal(u, signs)) for w, u in stabilized]
        mean = tuple(sum(w * v[i] for w, v in summands) for i in range(2 * (n + 1) + 1))
        require(mean == oriented_normal((1,) * (n + 1), signs), "incorrect sign certificate")
        count += 1
    return count
