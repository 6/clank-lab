"""Exact direct triple in three blocks of eight. Run with python-flint 0.9.0."""
import hashlib
import json
from itertools import combinations, combinations_with_replacement, product

from flint import nmod_mat

P = 5
B = 8
COUNT = 11
EDGES = list(combinations(range(3), 2))
VARS = [tuple(range(B * b, B * (b + 1))) for b in range(3)]
NMEAN = len(EDGES) * COUNT * B
IDEAL_RANK = 1683
DEFAULT_SEED = 20261202
DEFAULT_CERTIFICATE = "25adc5a0a5b5646565b45d1fd4945360fe201ce257cedae422dd458a393339c7"


def parameters(seed, duplicate):
    """Separate Park-Miller streams give integer lifts in the range 0 through 4."""
    def residues(state):
        if not 0 < state < 2147483647:
            raise ValueError("Park-Miller state outside its period")
        while True:
            state = 48271 * state % 2147483647
            yield state % P
    g_stream = residues(seed)
    l_stream = residues(1 + (seed + 104729) % 2147483646)
    gs, ls = {}, {}
    for edge in EDGES:
        i, j = edge
        for f in range(COUNT):
            gs[edge, f] = {(x, y): next(g_stream)
                           for x in VARS[i] for y in VARS[j]}
            ls[edge, f] = {x: next(l_stream) for x in VARS[i] + VARS[j]}
    if duplicate:
        ls[EDGES[0], COUNT-1] = ls[EDGES[0], COUNT-2].copy()
    return gs, ls


def monomials(degrees):
    choices = [combinations_with_replacement(v, d) for v, d in zip(VARS, degrees)]
    return [sum(parts, ()) for parts in product(*choices)]


def layout(doubled):
    degree = [1, 1, 1]
    degree[doubled] = 2
    mons = monomials(degree)
    row = {m: r for r, m in enumerate(mons)}
    tags = []
    for edge in EDGES:
        residual = [n - (b in edge) for b, n in enumerate(degree)]
        multipliers = monomials(residual)
        tags.extend((edge, f, m) for f in range(COUNT) for m in multipliers)
    assert len(mons) == 2304 and len(tags) == 1804
    return mons, row, tags


def cubic_tags():
    return [(edge, f, h) for edge in EDGES for f in range(COUNT)
            for h in VARS[3-sum(edge)]]


def formula_columns(doubled, row, tags, gs, ls):
    ideal = []
    for edge, f, multiplier in tags:
        ideal.append({row[tuple(sorted(pair + multiplier))]: c
                      for pair, c in gs[edge, f].items() if c})
    means = []
    for edge, f, h in cubic_tags():
        column = {}
        if doubled in edge:
            neighbor = sum(edge) - doubled
            form = ls[edge, f]
            for x, y in combinations_with_replacement(VARS[doubled], 2):
                for z in VARS[neighbor]:
                    c = (3 if x == y else 6) * form[x] * form[y] * form[z] % P
                    if c:
                        column[row[tuple(sorted((x, y, z, h)))]] = c
        means.append(column)
    return ideal, means


def block(raw, generators, coords):
    """Transpose convention: polynomial columns index rows of returned matrix."""
    where = {j: k for k, j in enumerate(coords)}
    result = nmod_mat(len(generators), len(coords), P)
    for r, i in enumerate(generators):
        for j, value in raw[i].items():
            k = where.get(j)
            if k is not None:
                result[r, k] = value
    return result


def pivots(reduced, rank):
    j = 0
    selected = []
    for i in range(rank):
        while j < reduced.ncols() and not reduced[i, j]:
            j += 1
        assert j < reduced.ncols()
        selected.append(j)
        j += 1
    return selected


def retained(doubled, tags, gs):
    """Omit 121 generator/multiplier pairs at pivots of the Koszul relations."""
    left, right = [edge for edge in EDGES if doubled in edge]
    pairs = list(product(VARS[right[0]], VARS[right[1]]))
    right_forms = nmod_mat(COUNT, len(pairs),
                           [gs[right, f][pair] for f in range(COUNT) for pair in pairs], P)
    red, rank = right_forms.rref()
    assert rank == COUNT
    bad = {pairs[j] for j in pivots(red, rank)}
    keep = [i for i, (edge, _, m) in enumerate(tags) if edge != left or m not in bad]
    assert len(keep) == IDEAL_RANK
    return keep


def selected_entries(matrix, rows, cols):
    return nmod_mat(len(rows), len(cols), [int(matrix[i, j]) for i in rows for j in cols], P)


def digest(value):
    return hashlib.sha256(json.dumps(value, separators=(",", ":")).encode()).hexdigest()


def raw_digest(ideal, means):
    h = hashlib.sha256()
    for polynomial in ideal + means:
        data = bytearray(2304)
        for j, value in polynomial.items():
            data[j] = value
        h.update(data)
    return h.hexdigest()


def calculate(seed, duplicate, certificate):
    gs, ls = parameters(seed, duplicate)
    pieces, selected, free_coords = [], [], []
    for d in range(3):
        mons, row, tags = layout(d)
        ideal, means = formula_columns(d, row, tags, gs, ls)
        coefficient_hash = raw_digest(ideal, means)
        mat = block(ideal, range(len(tags)), range(len(mons)))
        red, rank = mat.rref(inplace=True)
        assert rank == IDEAL_RANK, (d, rank)
        lead = pivots(red, rank)
        left = set(lead)
        free = [j for j in range(len(mons)) if j not in left]
        e = selected_entries(red, range(rank), free)
        q = block(means, range(NMEAN), free) - block(means, range(NMEAN), lead) * e
        pieces.append(q)
        selected.append({"generators": retained(d, tags, gs), "ambient": lead})
        free_coords.extend((d, j) for j in free)
        print(f"strand={d} ideal_rank={rank} quotient_dim={len(free)} raw_sha256={coefficient_hash}", flush=True)
    all_q = nmod_mat(NMEAN, len(free_coords),
                     [int(piece[i, j]) for i in range(NMEAN)
                      for piece in pieces for j in range(piece.ncols())], P)
    red, r = all_q.rref()
    if certificate is None:
        pcols = pivots(red, r)
    else:
        if selected != certificate["strands"]:
            raise ValueError("the specified ideal pivot matrices differ")
        coord = {key: i for i, key in enumerate(free_coords)}
        pcols = [coord[tuple(pair)] for pair in certificate["extra"]]
        assert len(set(pcols)) == len(pcols) == NMEAN
    schur_det = None
    if len(pcols) == NMEAN:
        schur_det = int(selected_entries(all_q, range(NMEAN), pcols).det())
    total = 3 * IDEAL_RANK + r
    print(f"quotient_rank={r} total_rank={total} quotient_minor={schur_det}", flush=True)
    return {"seed": seed, "prime": P, "strands": selected,
            "extra": [free_coords[j] for j in pcols]}, r, schur_det



def certificate():
    witness, rank, residue = calculate(DEFAULT_SEED, False, None)
    if rank != NMEAN or residue != 4 or digest(witness) != DEFAULT_CERTIFICATE:
        raise ValueError("Triple witness does not reconstruct the specified minor")
    return witness
