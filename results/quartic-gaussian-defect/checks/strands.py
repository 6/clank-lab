#!/usr/bin/env python3
"""Exact multigraded bilinear multiplication ranks for eight-variable blocks."""
import itertools
import math

BLOCK = 8
FORMS = 11
TYPES = ("11", "21", "111", "31", "22", "211", "1111")
DEFAULT_SEED = 20261202


def forms(seed, duplicate):
    """One bit per ordered pair of variables. Use one shared four-block point."""
    state = seed
    mask = 2**64 - 1

    def draw():
        nonlocal state
        state = (state + 0x9E3779B97F4A7C15) & mask
        word = ((state ^ (state >> 30)) * 0xBF58476D1CE4E5B9) & mask
        word = ((word ^ (word >> 27)) * 0x94D049BB133111EB) & mask
        return word ^ (word >> 31)

    result = {}
    for edge in itertools.combinations(range(4), 2):
        result[edge] = [draw() for _ in range(FORMS)]
    if duplicate:
        result[0, 1][-1] = result[0, 1][-2]
    return result


def matrix(alpha, polynomials):
    length = len(alpha)
    edges = list(itertools.combinations(range(length), 2))
    bases = [list(itertools.combinations_with_replacement(range(BLOCK), degree))
             for degree in range(max(alpha) + 1)]
    dims = [len(bases[degree]) for degree in alpha]
    strides = [math.prod(dims[j + 1:]) for j in range(length)]
    height = math.prod(dims)
    units = [1 << i for i in range(height)]
    # Position after multiplying the residual basis monomial by variable v.
    lifts = {}
    for deg in set(alpha):
        index = {monomial: pos for pos, monomial in enumerate(bases[deg])}
        lifts[deg] = [[index[tuple(sorted(monomial + (v,)))] for v in range(BLOCK)]
                      for monomial in bases[deg - 1]]

    columns = []
    generators = []
    for i, j in edges:
        supports = [[p for p in range(BLOCK * BLOCK) if (word >> p) & 1]
                    for word in polynomials[i, j]]
        residual = [d - int(h == i or h == j) for h, d in enumerate(alpha)]
        by_form = [[] for _ in supports]
        for monomial in itertools.product(*(range(len(bases[d])) for d in residual)):
            fixed = sum(monomial[h] * strides[h] for h in range(length) if h != i and h != j)
            first = lifts[alpha[i]][monomial[i]]
            second = lifts[alpha[j]][monomial[j]]
            entries = [units[fixed + a * strides[i] + b * strides[j]] for a in first for b in second]
            for positions, dest in zip(supports, by_form):
                v = 0
                for p in positions:
                    v |= entries[p]
                dest.append(v)
        for local, block in enumerate(by_form):
            generators.append(((i, j), local, len(columns)))
            columns.extend(block)

    relations = []
    if sum(alpha) == 4:
        for (e, r, start_e), (f, s, start_f) in itertools.combinations(generators, 2):
            if tuple(e.count(h) + f.count(h) for h in range(length)) != alpha:
                continue
            # Each eligible residual is a pair of distinct blocks, with
            # its 64 monomials ordered by the first and then the second index.
            relation = (polynomials[f][s] << start_e) ^ (polynomials[e][r] << start_f)
            value, image = relation, 0
            while value:
                bit = value & -value
                image ^= columns[bit.bit_length() - 1]
                value -= bit
            if image:
                raise ArithmeticError("Koszul column has nonzero multiplication image")
            relations.append(relation)
    return height, columns, relations


def locate(columns):
    """Process columns left to right, taking their largest nonzero row as pivot."""
    basis = {}
    chosen = []
    for j, value in enumerate(columns):
        while value:
            r = value.bit_length() - 1
            if r not in basis:
                basis[r] = value
                chosen.append(j)
                break
            value ^= basis[r]
    return sorted(basis), chosen


def transposed_minor(columns, rows, kept):
    """Build compact row bitsets directly from the original selected columns."""
    row_positions = {r: i for i, r in enumerate(rows)}
    transposed = [0] * len(rows)
    for j, source in enumerate(kept):
        value = columns[source]
        while value:
            bit = value & -value
            r = row_positions.get(bit.bit_length() - 1)
            if r is not None:
                transposed[r] |= 1 << j
            value -= bit
    return transposed


def determinant_gf2(rows):
    """Row elimination from the smallest bit, returning det in F_2."""
    pivots = {}
    for row in rows:
        while row:
            bit = row & -row
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
        if not row:
            return 0
    return 1


def determinant_flint(rows):
    from flint import nmod_mat
    d = len(rows)
    m = nmod_mat(d, d, 2)
    for i, row in enumerate(rows):
        while row:
            bit = row & -row
            m[i, bit.bit_length() - 1] = 1
            row -= bit
    return int(m.det())



def check():
    quadrics = forms(DEFAULT_SEED, False)
    if any(len(locate(edge)[1]) != 11 for edge in quadrics.values()):
        raise ValueError("Dependent edge generators")
    ranks = (11, 88, 264, 396, 649, 1683, 3861)
    koszul = (0, 0, 0, 0, 55, 121, 363)
    for strand, rank, pairs in zip(TYPES, ranks, koszul, strict=True):
        _, columns, relations = matrix(tuple(map(int, strand)), quadrics)
        if len(columns) != rank + pairs or len(locate(relations)[1]) != pairs:
            raise ValueError(f"Unexpected number of independent Koszul relations in {strand}")
        rows, pivots = locate(columns)
        minor = transposed_minor(columns, rows, pivots)
        if len(rows) != rank or determinant_gf2(minor) != 1 or determinant_flint(minor) != 1:
            raise ValueError(f"Singular or incorrectly sized minor in {strand}")
        print(f"Strand {strand}: rank {rank}, determinant 1 mod 2")
