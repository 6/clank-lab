#!/usr/bin/env python3
"""Generate witness.json and deterministic exact-cover CNFs for all non-trivial k<6 factor rectangles."""
import hashlib
import json
from pathlib import Path

COL_HEIGHTS = [5, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2]
TILE = [[x, y] for x, h in enumerate(COL_HEIGHTS) for y in range(h)]
assert len(TILE) == 38

# Pure rotation placements (rot_deg in {0, 90, 180, 270} CCW) tiling R(12, 19)
WITNESS_SPECS = [
    {"label": "A", "rot_deg": 0,   "origin": [0,  0]},
    {"label": "B", "rot_deg": 180, "origin": [0, 14]},
    {"label": "C", "rot_deg": 90,  "origin": [7,  2]},
    {"label": "D", "rot_deg": 90,  "origin": [1,  4]},
    {"label": "E", "rot_deg": 270, "origin": [6,  3]},
    {"label": "F", "rot_deg": 270, "origin": [0,  5]},
]

def apply_rot(cells, deg, ox, oy):
    out = []
    for x, y in cells:
        if deg == 0:     rx, ry = x, y
        elif deg == 90:  rx, ry = 4 - y, x
        elif deg == 180: rx, ry = 11 - x, 4 - y
        elif deg == 270: rx, ry = y, 11 - x
        else: raise ValueError(deg)
        out.append([rx + ox, ry + oy])
    return sorted(out)

def all_d4_orientations(cells):
    orients = set()
    for swap in (False, True):
        for sx in (1, -1):
            for sy in (1, -1):
                pts = [(sy * y, sx * x) if swap else (sx * x, sy * y) for x, y in cells]
                mx = min(p[0] for p in pts)
                my = min(p[1] for p in pts)
                orients.add(tuple(sorted((x - mx, y - my) for x, y in pts)))
    return sorted(orients)

def build_witness():
    placements = []
    for spec in WITNESS_SPECS:
        ox, oy = spec["origin"]
        placements.append({
            "label": spec["label"],
            "rot_deg": spec["rot_deg"],
            "origin": [ox, oy],
            "cells": apply_rot(TILE, spec["rot_deg"], ox, oy),
        })
    factor_rectangles = []
    for k in range(1, 6):
        area = 38 * k
        for a in range(1, area + 1):
            if area % a == 0 and a <= area // a:
                b = area // a
                fits_box = (a >= 5 and b >= 12)
                factor_rectangles.append({
                    "copies": k,
                    "width": a,
                    "height": b,
                    "fits_bounding_box": fits_box,
                    "case_id": f"k{k}_{a}x{b}" if fits_box else None,
                })
    return {
        "name": "order6_staircase_38",
        "area": 38,
        "bounding_box": [12, 5],
        "column_heights": COL_HEIGHTS,
        "row_lengths": [12, 12, 7, 6, 1],
        "tile": TILE,
        "rectangle": [12, 19],
        "copies": 6,
        "uses_reflections": False,
        "placements": placements,
        "smaller_factor_rectangles": factor_rectangles,
    }

def encode_exact_cover(a, b, out_cnf, out_meta=None):
    """Deterministic DIMACS CNF for exact cover of R(a, b) by congruent copies (full D4) of P38."""
    orients = all_d4_orientations(TILE)
    placements = []
    for oi, o in enumerate(orients):
        ow = max(x for x, y in o) + 1
        oh = max(y for x, y in o) + 1
        for oy in range(b - oh + 1):
            for ox in range(a - ow + 1):
                cells = [[ox + x, oy + y] for x, y in o]
                placements.append({
                    "var": len(placements) + 1,
                    "orient_idx": oi,
                    "origin": [ox, oy],
                    "cells": cells,
                })
    M = len(placements)
    assert M > 0, f"No placements fit in {a}x{b}"
    cell_vars = {(x, y): [] for y in range(b) for x in range(a)}
    for pl in placements:
        for x, y in pl["cells"]:
            cell_vars[(x, y)].append(pl["var"])

    clauses = []
    nvars = M
    amo_aux = []
    for y in range(b):
        for x in range(a):
            vs = cell_vars[(x, y)]
            assert vs, f"Uncovered cell {(x, y)}"
            # At least one
            clauses.append(list(vs))
            # At most one (pairwise for <= 8, else Sinz sequential counter)
            m = len(vs)
            if m <= 8:
                for i in range(m):
                    for j in range(i + 1, m):
                        clauses.append([-vs[i], -vs[j]])
            else:
                s = [nvars + i + 1 for i in range(m - 1)]
                nvars += m - 1
                amo_aux.append({"cell": [x, y], "lits": vs, "aux": s})
                clauses.append([-vs[0], s[0]])
                for i in range(1, m - 1):
                    clauses.append([-vs[i], s[i]])
                    clauses.append([-s[i - 1], s[i]])
                    clauses.append([-vs[i], -s[i - 1]])
                clauses.append([-vs[m - 1], -s[m - 2]])

    lines = [f"p cnf {nvars} {len(clauses)}\n"]
    for cl in clauses:
        lines.append(" ".join(map(str, cl)) + " 0\n")
    content = "".join(lines).encode("ascii")
    Path(out_cnf).write_bytes(content)
    if out_meta is not None:
        meta = {
            "width": a,
            "height": b,
            "num_placements": M,
            "num_vars": nvars,
            "num_clauses": len(clauses),
            "cnf_sha256": hashlib.sha256(content).hexdigest(),
            "placements": placements,
            "amo_aux": amo_aux,
        }
        Path(out_meta).write_text(json.dumps(meta, indent=2) + "\n")
    return hashlib.sha256(content).hexdigest(), M, nvars, len(clauses)

if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-witness", help="Write witness.json to this path")
    ap.add_argument("--out-dir", required=True, help="Directory for generated CNFs and metadata")
    args = ap.parse_args()
    w = build_witness()
    if args.write_witness:
        Path(args.write_witness).write_text(json.dumps(w, indent=2) + "\n")
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    hashes = {}
    for rec in w["smaller_factor_rectangles"]:
        if not rec["fits_bounding_box"]:
            continue
        cid = rec["case_id"]
        cnf_path = out_dir / f"{cid}.cnf"
        meta_path = out_dir / f"{cid}.meta.json"
        h, M, nv, nc = encode_exact_cover(rec["width"], rec["height"], cnf_path, meta_path)
        hashes[f"{cid}.cnf"] = h
        print(f"Encoded {cid}: M={M}, vars={nv}, clauses={nc}, sha256={h}")
    (out_dir / "cnf-hashes.json").write_text(json.dumps(hashes, indent=2, sort_keys=True) + "\n")
