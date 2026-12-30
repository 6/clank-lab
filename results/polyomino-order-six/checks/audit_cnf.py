#!/usr/bin/env python3
"""Independent semantic auditor for the exact-cover CNFs of P38.

Does NOT import encode_exclusions.py. Reconstructs P38 from witness.json, enumerates
all 8 D4 orientations and all valid placements in R(a, b) from scratch, and checks
every single clause of the CNF against the exact-cover specification.
"""
import json
import sys
from pathlib import Path

def d4_orients(tile):
    out = set()
    for swap in (0, 1):
        for sx in (-1, 1):
            for sy in (-1, 1):
                pts = [(sx * (p[1] if swap else p[0]), sy * (p[0] if swap else p[1])) for p in tile]
                mx = min(x for x, y in pts)
                my = min(y for x, y in pts)
                out.add(frozenset((x - mx, y - my) for x, y in pts))
    return out

def audit_case(witness_path, cnf_path, meta_path, a, b):
    w = json.loads(Path(witness_path).read_text())
    tile = [tuple(c) for c in w["tile"]]
    assert len(tile) == 38 and len(set(tile)) == 38
    orients = d4_orients(tile)
    assert len(orients) == 8

    # Independently enumerate every valid placement of P38 in R(a, b)
    expected_placements = set()
    for o in orients:
        ow = max(x for x, y in o) + 1
        oh = max(y for x, y in o) + 1
        for oy in range(b - oh + 1):
            for ox in range(a - ow + 1):
                expected_placements.add(frozenset((ox + x, oy + y) for x, y in o))

    meta = json.loads(Path(meta_path).read_text())
    assert meta["width"] == a and meta["height"] == b
    M = meta["num_placements"]
    assert M == len(expected_placements), f"Placement count mismatch: {M} vs {len(expected_placements)}"

    # Check 1-to-1 bijection between placement variables 1..M and expected_placements
    var_to_cells = {}
    seen_sets = set()
    for pl in meta["placements"]:
        v = pl["var"]
        assert 1 <= v <= M and v not in var_to_cells
        cset = frozenset(tuple(c) for c in pl["cells"])
        assert cset in expected_placements, f"Invalid placement for var {v}"
        assert cset not in seen_sets, f"Duplicate placement for var {v}"
        seen_sets.add(cset)
        var_to_cells[v] = cset
    assert seen_sets == expected_placements

    # Parse DIMACS CNF
    lines = Path(cnf_path).read_text().splitlines()
    hdr = lines[0].split()
    assert len(hdr) == 4 and hdr[0] == "p" and hdr[1] == "cnf"
    nv, nc = int(hdr[2]), int(hdr[3])
    clauses = []
    for line in lines[1:]:
        toks = list(map(int, line.split()))
        assert toks[-1] == 0
        cl = toks[:-1]
        assert all(1 <= abs(x) <= nv for x in cl)
        clauses.append(tuple(cl))
    assert len(clauses) == nc

    # Reconstruct the exact expected clause multiset directly from expected_placements and amo_aux
    cell_vars = {(x, y): [] for y in range(b) for x in range(a)}
    for v in range(1, M + 1):
        for c in var_to_cells[v]:
            cell_vars[c].append(v)

    aux_by_cell = {}
    used_aux = set()
    for rec in meta["amo_aux"]:
        c = tuple(rec["cell"])
        aux = rec["aux"]
        assert c not in aux_by_cell
        assert len(set(aux)) == len(aux), f"Duplicate auxiliary ID in counter at {c}"
        assert all(M < s <= nv and s not in used_aux for s in aux)
        used_aux.update(aux)
        aux_by_cell[c] = (rec["lits"], aux)
    assert len(used_aux) == nv - M, "Unaccounted auxiliary variables"

    expected_clauses = []
    for y in range(b):
        for x in range(a):
            vs = cell_vars[(x, y)]
            assert vs, f"Uncovered cell {(x, y)}"
            expected_clauses.append(tuple(vs))
            m = len(vs)
            if m <= 8:
                assert (x, y) not in aux_by_cell
                for i in range(m):
                    for j in range(i + 1, m):
                        expected_clauses.append((-vs[i], -vs[j]))
            else:
                lits, s = aux_by_cell[(x, y)]
                assert set(lits) == set(vs) and len(lits) == m and len(s) == m - 1
                expected_clauses.append((-lits[0], s[0]))
                for i in range(1, m - 1):
                    expected_clauses.append((-lits[i], s[i]))
                    expected_clauses.append((-s[i - 1], s[i]))
                    expected_clauses.append((-lits[i], -s[i - 1]))
                expected_clauses.append((-lits[m - 1], -s[m - 2]))

    assert clauses == expected_clauses, "CNF clauses differ from audited exact-cover specification!"
    print(f"AUDIT PASS {Path(cnf_path).name}: {M} placements (exact bijection with D4), {nv} vars, {nc} clauses verified")

if __name__ == "__main__":
    audit_case(sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]))
