"""Replay the fixed raw 5313-square minor with independent coefficient code."""
import hashlib
import json
from itertools import combinations_with_replacement, product
from math import prod

from flint import nmod_mat

EDGES = ((0, 1), (0, 2), (1, 2))
PRIME = 5
PINNED = "25adc5a0a5b5646565b45d1fd4945360fe201ce257cedae422dd458a393339c7"


def entries(initial):
    state = initial
    while True:
        state = (state * 48271) % 0x7fffffff
        yield state % PRIME


def specialize(seed, repeated):
    quadrics, linear = {}, {}
    quad_entry = entries(seed)
    mean_entry = entries((seed + 104729) % 2147483646 + 1)
    for a, b in EDGES:
        left = range(8 * a, 8 * a + 8)
        right = range(8 * b, 8 * b + 8)
        for serial in range(11):
            key = (a, b, serial)
            quadrics[key] = {pair: next(quad_entry) for pair in product(left, right)}
            linear[key] = {x: next(mean_entry) for x in (*left, *right)}
    if repeated:
        linear[0, 1, 10] = dict(linear[0, 1, 9])
    return quadrics, linear


def variables_by_block(monomial):
    return tuple(sum(x // 8 == b for x in monomial) for b in range(3))


def total_monomials(degree):
    return combinations_with_replacement(range(24), degree)


def construct(doubled, quadrics, linear):
    degree = tuple(1 + (b == doubled) for b in range(3))
    rows = [m for m in total_monomials(4) if variables_by_block(m) == degree]
    pos = {m: j for j, m in enumerate(rows)}
    slots = {}
    for a, b in EDGES:
        residual = tuple(n - (k in (a, b)) for k, n in enumerate(degree))
        multipliers = [m for m in total_monomials(2) if variables_by_block(m) == residual]
        for f in range(11):
            for m in multipliers:
                slots[a, b, f, m] = len(slots)
    assert len(rows) == 2304 and len(slots) == 1804
    ideal = [{} for _ in slots]
    for j, mon in enumerate(rows):
        for a, b in EDGES:
            xs = {v for v in mon if v // 8 == a}
            ys = {v for v in mon if v // 8 == b}
            for x, y in product(xs, ys):
                residual = list(mon)
                residual.remove(x)
                residual.remove(y)
                m = tuple(residual)
                for f in range(11):
                    value = quadrics[a, b, f][x, y]
                    if value:
                        ideal[slots[a, b, f, m]][j] = value

    means = []
    for (a, b, _), form in linear.items():
        cube = {}
        # Multiply literally over ordered triples before collecting like monomials.
        for x, y, z in product(form, repeat=3):
            mon = tuple(sorted((x, y, z)))
            cube[mon] = (cube.get(mon, 0) + form[x] * form[y] * form[z]) % PRIME
        outside = next(k for k in range(3) if k not in (a, b))
        for h in range(8 * outside, 8 * outside + 8):
            col = {}
            for mon, value in cube.items():
                j = pos.get(tuple(sorted((*mon, h))))
                if j is not None and value:
                    col[j] = value
            means.append(col)
    assert len(means) == 264
    return ideal, means


def coefficient_hash(ideal, means):
    dense = bytearray(2304 * (len(ideal) + len(means)))
    for c, polynomial in enumerate((*ideal, *means)):
        for r, value in polynomial.items():
            dense[2304 * c + r] = value
    return hashlib.sha256(dense).hexdigest()


def slice_block(columns, col_ids, row_ids):
    # Slice the transpose of the raw polynomial-coefficient matrix.
    matrix = nmod_mat(len(col_ids), len(row_ids), PRIME)
    dest = dict(zip(row_ids, range(len(row_ids))))
    for i, c in enumerate(col_ids):
        for r, value in columns[c].items():
            if r in dest:
                matrix[i, dest[r]] = value
    return matrix


def check(certificate, repeated):
    obj = certificate
    raw = json.dumps(obj, separators=(",", ":")).encode()
    assert obj["prime"] == PRIME and len(obj["strands"]) == 3
    if obj["seed"] == 20261202:
        assert hashlib.sha256(raw).hexdigest() == PINNED
    extra = [tuple(pair) for pair in obj["extra"]]
    assert len(set(extra)) == len(extra) == 264
    assert all(0 <= d < 3 and 0 <= j < 2304 for d, j in extra)
    quadrics, linear = specialize(obj["seed"], repeated)
    schur = nmod_mat(264, 264, PRIME)
    factors = []
    for d, indices in enumerate(obj["strands"]):
        ideal, means = construct(d, quadrics, linear)
        gen, base = indices["generators"], indices["ambient"]
        assert len(set(gen)) == len(gen) == len(set(base)) == len(base) == 1683
        assert all(0 <= i < 1804 for i in gen) and all(0 <= j < 2304 for j in base)
        dest = [i for i, pair in enumerate(extra) if pair[0] == d]
        supplementary = [extra[i][1] for i in dest]
        assert set(supplementary).isdisjoint(base)
        a = slice_block(ideal, gen, base)
        b = slice_block(ideal, gen, supplementary)
        c = slice_block(means, range(264), base)
        e = slice_block(means, range(264), supplementary)
        determinant = int(a.det())
        if not determinant:
            raise SystemExit("rejected: singular principal ideal block")
        factors.append(determinant)
        x = a.solve(b)
        assert a * x == b
        section = e - c * x
        for i in range(264):
            for j, target in enumerate(dest):
                schur[i, target] = section[i, j]
        print(f"strand={d} ideal_det={determinant} extra={len(dest)} "
              f"raw_sha256={coefficient_hash(ideal, means)}", flush=True)
    tail = int(schur.det())
    full = tail * prod(factors) % PRIME
    print(f"raw_schur_det={tail} raw_full_det={full} mod={PRIME}", flush=True)
    if not full:
        raise SystemExit("rejected: singular fixed 5313-square raw minor")
    if obj["seed"] == 20261202:
        assert factors == [2, 2, 4] and full == 4
