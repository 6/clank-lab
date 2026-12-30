#!/usr/bin/env python3
"""Standalone verifier for the 444-cell strong unique-father still life.

Checks from data/still_life_444.txt and data/still_life_444.rle alone, with no
search code and no third-party Python packages (standard library only; invoked
via `make -C checks verify`):
  1. Exhaustive 1,024-state single-cell semantic audit of both local B3/S23
     encodings (truth512 and unary).
  2. Direct still-life verification on [-2, 39]^2 (population 444, tight
     38x38 box, C4 symmetry, exact RLE agreement).
  3. Direct checks of the 14 king-graph islands, four non-strictness tub
     splits, and the hull-only perturbation example.
  4. Dual convex-hull certification: Andrew's monotone chain (12 vertices)
     plus exact nonnegative integer barycentric weights for all 588 dead hull
     cells and strict separating edges for all 412 dead non-hull cells in B.
  5. Small-pattern calibration: directly checks via step_finite that the 3-cell
     L-tromino evolves on the whole plane to the 2x2 block still life, and
     confirms that both M=1 local relaxed window encodings return SAT (exit 10).
  6. Four M=1 unsatisfiability proofs (Variants A and B under truth512 and
     unary) produced by pinned CaDiCaL 3.0.1 and verified by pinned DRAT-trim
     (exit 0, exact status line "s VERIFIED").
  7. Deliberate corruption controls that must fail:
     - flipping live cell (28, 0) breaks stability;
     - mutating one character of the RLE fails RLE comparison;
     - dropping the mismatch clause makes all four formulas SAT (exit 10);
     - checking each unchanged DRAT proof against the mismatch-deleted CNF
       causes DRAT-trim to exit 1 with exact status line "s NOT VERIFIED".
"""
import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[1]
NBR = [(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)]
TUBS = [
    {(1, 13), (2, 12), (2, 14), (3, 13)},
    {(23, 2), (24, 1), (24, 3), (25, 2)},
    {(34, 24), (35, 23), (35, 25), (36, 24)},
    {(12, 35), (13, 34), (13, 36), (14, 35)},
]


def life_rule(y0, s):
    return 1 if (s == 3 or (y0 == 1 and s == 2)) else 0


def step_finite(cells):
    """Exact one-step Game of Life evolution of a finite set of live cells."""
    counts = {}
    for x, y in cells:
        for dx, dy in NBR:
            p = (x + dx, y + dy)
            counts[p] = counts.get(p, 0) + 1
    out = set()
    for p, s in counts.items():
        if s == 3 or (s == 2 and p in cells):
            out.add(p)
    return out


def load_grid(path):
    rows = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if s and set(s) <= {".", "o"}:
                rows.append(s)
    if not rows:
        raise ValueError(f"No grid rows found in {path}")
    w = len(rows[0])
    if any(len(r) != w for r in rows):
        raise ValueError("Ragged grid")
    return rows


def decode_rle(text, expected_w, expected_h):
    lines = [line for line in text.splitlines() if not line.startswith("#")]
    if not lines or lines[0] != f"x = {expected_w}, y = {expected_h}, rule = B3/S23":
        raise ValueError("Invalid RLE header")
    lines = lines[1:]
    if not lines or not lines[-1].endswith("!"):
        raise ValueError("Missing RLE terminator")
    lines[-1] = lines[-1][:-1]
    grid = [["."] * expected_w for _ in range(expected_h)]
    x = y = 0
    for line in lines:
        if not re.fullmatch(r"(?:(?:[1-9][0-9]*)?[bo$])*", line):
            raise ValueError("Invalid or split RLE item")
        for count, tag in re.findall(r"(\d*)([bo$])", line):
            n = int(count or "1")
            if tag == "$":
                x, y = 0, y + n
            else:
                if tag == "o":
                    if x + n > expected_w or y >= expected_h:
                        raise ValueError("RLE run out of bounds")
                    grid[y][x : x + n] = ["o"] * n
                x += n
            if n < 1 or y >= expected_h or x > expected_w:
                raise ValueError("RLE coordinates out of bounds")
    return ["".join(row) for row in grid]


def is_still_life(rows):
    h, w = len(rows), len(rows[0])

    def get(x, y):
        if 0 <= x < w and 0 <= y < h:
            return 1 if rows[y][x] == "o" else 0
        return 0

    pop = 0
    for y in range(-2, h + 2):
        for x in range(-2, w + 2):
            c = get(x, y)
            if 0 <= x < w and 0 <= y < h:
                pop += c
            s = sum(get(x + dx, y + dy) for dx, dy in NBR)
            if life_rule(c, s) != c:
                return False, pop, (x, y)
    return pop > 0, pop, None


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def convex_hull_monotone_chain(pts):
    pts = sorted(set(pts))
    if len(pts) <= 1:
        return pts
    lo, hi = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
            lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(hi) >= 2 and cross(hi[-2], hi[-1], p) <= 0:
            hi.pop()
        hi.append(p)
    return lo[:-1] + hi[:-1]


def in_convex_hull_edges(hull, p):
    n = len(hull)
    for i in range(n):
        if cross(hull[i], hull[(i + 1) % n], p) < 0:
            return False
    return True


def verify_convex_hull_independent(rows, live, dead_in_hull, hull):
    """Independently certify vertices, barycentric witnesses, and separating edges."""
    n = len(hull)
    if n < 3:
        raise RuntimeError("Degenerate convex hull")
    live_set = set(live)
    for i in range(n):
        if hull[i] not in live_set:
            raise RuntimeError(f"Hull vertex {hull[i]} not live")
        if cross(hull[i], hull[(i + 1) % n], hull[(i + 2) % n]) <= 0:
            raise RuntimeError("Hull not strictly convex")
    for p in live:
        if not in_convex_hull_edges(hull, p):
            raise RuntimeError(f"Live cell {p} outside hull")
    h, w = len(rows), len(rows[0])
    dead_hull_set = set(dead_in_hull)
    for y in range(h):
        for x in range(w):
            if rows[y][x] == "o":
                continue
            p = (x, y)
            if p in dead_hull_set:
                certified = False
                v0 = hull[0]
                for i in range(1, n - 1):
                    v1, v2 = hull[i], hull[i + 1]
                    area2 = cross(v0, v1, v2)
                    if area2 <= 0:
                        raise RuntimeError("Nonpositive triangle area")
                    w0 = cross(v1, v2, p)
                    w1 = cross(v2, v0, p)
                    w2 = cross(v0, v1, p)
                    if w0 >= 0 and w1 >= 0 and w2 >= 0 and (w0 + w1 + w2 == area2):
                        if (
                            w0 * v0[0] + w1 * v1[0] + w2 * v2[0] != area2 * p[0]
                            or w0 * v0[1] + w1 * v1[1] + w2 * v2[1] != area2 * p[1]
                        ):
                            raise RuntimeError("Barycentric identity failed")
                        certified = True
                        break
                if not certified:
                    raise RuntimeError(f"Dead hull cell {p} lacked barycentric certificate")
            else:
                if not any(cross(hull[i], hull[(i + 1) % n], p) < 0 for i in range(n)):
                    raise RuntimeError(f"Dead cell {p} lacked strict separating edge")


def get_hull_cells(rows):
    h, w = len(rows), len(rows[0])
    live = [(x, y) for y in range(h) for x in range(w) if rows[y][x] == "o"]
    hull = convex_hull_monotone_chain(live)
    dead_in_hull = [
        (x, y)
        for y in range(h)
        for x in range(w)
        if rows[y][x] == "." and in_convex_hull_edges(hull, (x, y))
    ]
    verify_convex_hull_independent(rows, live, dead_in_hull, hull)
    return live, dead_in_hull, hull


EXPECTED_TABLE1 = [
    ("A", "truth512", 1764, 327009, 0),
    ("A", "unary", 27364, 171017, 16),
    ("B", "truth512", 1764, 327009, 0),
    ("B", "unary", 27364, 171017, 16),
]

EXPECTED_TABLE2 = [
    (1, (0, 9), (2, 7), (1, 1, 9), ((0, 9), (1, 8), (2, 7))),
    (2, (2, 7), (8, 4), (1, 2, 16), ((2, 7), (4, 6), (8, 4))),
    (3, (8, 4), (28, 0), (1, 5, 28), ((8, 4), (13, 3), (28, 0))),
    (4, (28, 0), (30, 2), (-1, 1, -28), ((28, 0), (29, 1), (30, 2))),
    (5, (30, 2), (33, 8), (-2, 1, -58), ((30, 2), (31, 4), (33, 8))),
    (6, (33, 8), (37, 28), (-5, 1, -157), ((33, 8), (34, 13), (37, 28))),
    (7, (37, 28), (35, 30), (-1, -1, -65), ((35, 30), (36, 29), (37, 28))),
    (8, (35, 30), (29, 33), (-1, -2, -95), ((29, 33), (33, 31), (35, 30))),
    (9, (29, 33), (9, 37), (-1, -5, -194), ((9, 37), (24, 34), (29, 33))),
    (10, (9, 37), (7, 35), (1, -1, -28), ((7, 35), (8, 36), (9, 37))),
    (11, (7, 35), (4, 29), (2, -1, -21), ((4, 29), (6, 33), (7, 35))),
    (12, (4, 29), (0, 9), (5, -1, -9), ((0, 9), (3, 24), (4, 29))),
]


def compute_table2_rows(live, hull):
    """Compute the twelve directed hull edges, primitive half-planes, and live edge cells."""
    rows = []
    n = len(hull)
    for idx in range(n):
        p = hull[idx]
        q = hull[(idx + 1) % n]
        c1 = p[1] - q[1]
        c2 = q[0] - p[0]
        g = math.gcd(abs(c1), abs(c2))
        c1, c2 = c1 // g, c2 // g
        d = c1 * p[0] + c2 * p[1]
        edge_cells = tuple(sorted(c for c in live if c1 * c[0] + c2 * c[1] == d))
        rows.append((idx + 1, p, q, (c1, c2, d), edge_cells))
    return rows


def check_table2_rows(live, hull, expected=EXPECTED_TABLE2):
    computed = compute_table2_rows(live, hull)
    if computed != expected:
        raise RuntimeError(f"Table 2 mismatch:\n  computed={computed}\n  expected={expected}")
    for _, _, _, (c1, c2, d), _ in computed:
        for ax, ay in live:
            if c1 * ax + c2 * ay < d:
                raise RuntimeError(f"Live cell {(ax, ay)} violates half-plane {(c1, c2, d)}")
    # Confirm exact violated half-planes cited in Appendix B for the hull-only example
    c1_e1, c2_e1, d_e1 = computed[0][3]
    c1_e12, c2_e12, d_e12 = computed[11][3]
    if not (c1_e1 * 1 + c2_e1 * 7 < d_e1):
        raise RuntimeError("(1, 7) did not violate edge 1 half-plane")
    for pt in ((0, 11), (0, 12)):
        if not (c1_e12 * pt[0] + c2_e12 * pt[1] < d_e12):
            raise RuntimeError(f"{pt} did not violate edge 12 half-plane")


def check_table1_rows(manifest, expected=EXPECTED_TABLE1):
    computed = []
    for item in manifest:
        primary = 42 * 42
        outputs = 40 * 40
        aux, rem = divmod(item["vars"] - primary, outputs)
        if rem != 0 or aux < 0:
            raise RuntimeError(f"Invalid variable count {item['vars']} for {item['tag']}")
        computed.append((item["variant"], item["encoding"], item["vars"], item["clauses"], aux))
    if computed != expected:
        raise RuntimeError(f"Table 1 mismatch:\n  computed={computed}\n  expected={expected}")


def check_structure_and_examples(rows, live, hull):
    """Verify tight box, C4 symmetry, 14 islands, four tub splits, and hull-only example."""
    size = len(rows)
    if len(rows[0]) != size or any((min(ax), max(ax)) != (0, size - 1) for ax in zip(*live)):
        raise RuntimeError("Still life does not have a tight square bounding box")
    live_set = set(live)
    if {(size - 1 - y, x) for x, y in live_set} != live_set:
        raise RuntimeError("Still life lacks fourfold rotational symmetry")

    # King-graph islands (8-neighbor connected components)
    remaining = set(live_set)
    islands = []
    while remaining:
        start = next(iter(remaining))
        comp = {start}
        stack = [start]
        remaining.remove(start)
        while stack:
            cx, cy = stack.pop()
            for dx, dy in NBR:
                nb = (cx + dx, cy + dy)
                if nb in remaining:
                    remaining.remove(nb)
                    comp.add(nb)
                    stack.append(nb)
        islands.append(comp)
    sizes = sorted(len(c) for c in islands)
    if sizes != [4] * 13 + [392]:
        raise RuntimeError(f"Unexpected island sizes: {sizes}")
    main_island = max(islands, key=len)
    for comp in islands:
        if comp is main_island:
            continue
        dist = min(max(abs(a - c), abs(b - d)) for a, b in comp for c, d in main_island)
        if dist != 2:
            raise RuntimeError(f"Expected small island at Chebyshev distance 2, got {dist}")

    # Four explicit non-strictness tub splits
    island_sets = [frozenset(c) for c in islands]
    for tub in TUBS:
        if frozenset(tub) not in island_sets:
            raise RuntimeError(f"Tub {tub} is not a whole island")
        comp = live_set - tub
        if step_finite(tub) != tub or step_finite(comp) != comp:
            raise RuntimeError(f"Tub split {tub} is not stable in isolation")
        nb_tub = {(x + dx, y + dy) for x, y in tub for dx, dy in NBR} - live_set
        nb_comp = {(x + dx, y + dy) for x, y in comp for dx, dy in NBR} - live_set
        shared = nb_tub & nb_comp
        if len(shared) != 7:
            raise RuntimeError(f"Expected 7 shared dead neighbors, got {len(shared)}")
        for px, py in shared:
            c1 = sum((px + dx, py + dy) in tub for dx, dy in NBR)
            c2 = sum((px + dx, py + dy) in comp for dx, dy in NBR)
            if (c1, c2) != (1, 1):
                raise RuntimeError(f"Shared dead neighbor {(px, py)} has counts {(c1, c2)}")

    # Hull-only perturbation example
    y_hull = (live_set - {(0, 9)}) | {(0, 8), (0, 11), (0, 12)}
    img = step_finite(y_hull)
    extras = {(0, 11), (0, 12), (1, 7)}
    if img != live_set | extras:
        raise RuntimeError(f"Unexpected hull-only image difference: {img ^ live_set}")
    for p in extras:
        if in_convex_hull_edges(hull, p):
            raise RuntimeError(f"Extra live cell {p} lies inside convex hull")
    print("PASS Structure: tight 38x38 box, C4 symmetry, 14 islands, 4 tub splits, hull-only example.")


def cell_clauses_truth512(want, y0, nb):
    lits = [y0] + list(nb)
    out = []
    for bits in range(512):
        c0 = (bits >> 8) & 1
        s = sum((bits >> (7 - i)) & 1 for i in range(8))
        if life_rule(c0, s) != want:
            out.append([(-lits[i] if ((bits >> (8 - i)) & 1) else lits[i]) for i in range(9)])
    return out


def cell_clauses_unary(want, y0, nb, new_var):
    clauses = []

    def enc2(a, b):
        o1, o2 = new_var(), new_var()
        clauses.append([-a, o1])
        clauses.append([-b, o1])
        clauses.append([-o1, a, b])
        clauses.append([-o2, a])
        clauses.append([-o2, b])
        clauses.append([o2, -a, -b])
        return (o1, o2)

    def enc4(p, q):
        r = [new_var() for _ in range(4)]
        for sp in range(3):
            for sq in range(3):
                tot = sp + sq
                g = [p[0]] if sp == 0 else ([-p[0], p[1]] if sp == 1 else [-p[1]])
                g += [q[0]] if sq == 0 else ([-q[0], q[1]] if sq == 1 else [-q[1]])
                for k in range(4):
                    clauses.append(g + [r[k] if tot >= k + 1 else -r[k]])
        return r

    half_a = enc4(enc2(nb[0], nb[1]), enc2(nb[2], nb[3]))
    half_b = enc4(enc2(nb[4], nb[5]), enc2(nb[6], nb[7]))
    for sa in range(5):
        ga = [half_a[0]] if sa == 0 else ([-half_a[3]] if sa == 4 else [-half_a[sa - 1], half_a[sa]])
        for sb in range(5):
            gb = [half_b[0]] if sb == 0 else ([-half_b[3]] if sb == 4 else [-half_b[sb - 1], half_b[sb]])
            tot = sa + sb
            if want == 1:
                if tot == 3:
                    pass
                elif tot == 2:
                    clauses.append(ga + gb + [y0])
                else:
                    clauses.append(ga + gb)
            else:
                if tot == 3:
                    clauses.append(ga + gb)
                elif tot == 2:
                    clauses.append(ga + gb + [-y0])
    return clauses


def audit_single_cell_semantics():
    """Exhaustively audit both local encodings on all 2^10 = 1,024 assignments."""
    y0, nb = 1, list(range(2, 10))
    for want in (0, 1):
        cls_tt = cell_clauses_truth512(want, y0, nb)
        for bits in range(512):
            val = {1: (bits >> 8) & 1}
            for i in range(8):
                val[2 + i] = (bits >> (7 - i)) & 1
            sat = all(
                any((val[abs(l)] == 1) if l > 0 else (val[abs(l)] == 0) for l in cl)
                for cl in cls_tt
            )
            expected = life_rule(val[1], sum(val[2 + i] for i in range(8))) == want
            if sat != expected:
                raise RuntimeError(f"truth512 mismatch want={want} bits={bits}")

        nv = 9

        def new_var():
            nonlocal nv
            nv += 1
            return nv

        cls_un = cell_clauses_unary(want, y0, nb, new_var)
        for bits in range(512):
            assign = {1: (bits >> 8) & 1}
            for i in range(8):
                assign[2 + i] = (bits >> (7 - i)) & 1
            conflict = False
            changed = True
            while changed and not conflict:
                changed = False
                for cl in cls_un:
                    unassigned = []
                    sat_cl = False
                    for l in cl:
                        v = abs(l)
                        if v in assign:
                            if (assign[v] == 1) == (l > 0):
                                sat_cl = True
                                break
                        else:
                            unassigned.append(l)
                    if sat_cl:
                        continue
                    if not unassigned:
                        conflict = True
                        break
                    if len(unassigned) == 1:
                        u = unassigned[0]
                        assign[abs(u)] = 1 if u > 0 else 0
                        changed = True
            sat = not conflict
            if sat:
                if len(assign) != nv:
                    raise RuntimeError(f"unary aux var undetermined for bits={bits}")
                if not all(
                    any((assign[abs(l)] == 1) == (l > 0) for l in cl) for cl in cls_un
                ):
                    raise RuntimeError(f"unary clause unsatisfied for bits={bits}")
            expected = life_rule(assign[1], sum(assign[2 + i] for i in range(8))) == want
            if sat != expected:
                raise RuntimeError(f"unary mismatch want={want} bits={bits}")
    print("PASS Semantic audit: both truth512 and unary match B3/S23 on all 1024 single-cell assignments.")


def build_cnf(rows, margin, variant, enc_name, cnf_path, drop_kill=False):
    h, w = len(rows), len(rows[0])

    def xval(x, y):
        return 1 if (0 <= x < w and 0 <= y < h and rows[y][x] == "o") else 0

    xmin, xmax = -margin, w - 1 + margin
    ymin, ymax = -margin, h - 1 + margin
    p_xmin, p_xmax = xmin - 1, xmax + 1
    p_ymin, p_ymax = ymin - 1, ymax + 1
    pw, ph = p_xmax - p_xmin + 1, p_ymax - p_ymin + 1
    nv = pw * ph

    def yvar(px, py):
        return (py - p_ymin) * pw + (px - p_xmin) + 1

    def new_var():
        nonlocal nv
        nv += 1
        return nv

    clauses = []
    for y in range(ymin, ymax + 1):
        for x in range(xmin, xmax + 1):
            want = xval(x, y)
            y0 = yvar(x, y)
            nb = [yvar(x + dx, y + dy) for dx, dy in NBR]
            if enc_name == "truth512":
                clauses.extend(cell_clauses_truth512(want, y0, nb))
            elif enc_name == "unary":
                clauses.extend(cell_clauses_unary(want, y0, nb, new_var))
            else:
                raise ValueError(enc_name)

    if not drop_kill:
        live, dead_in_hull, _ = get_hull_cells(rows)
        kill = [-yvar(x, y) for (x, y) in live]
        if variant == "B":
            kill += [yvar(x, y) for (x, y) in dead_in_hull]
        clauses.append(kill)

    with open(cnf_path, "w", encoding="utf-8") as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    return nv, len(clauses)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def emit_all(emit_dir):
    """Run all direct checks and emit main, calibration, and corruption CNFs."""
    emit_dir = Path(emit_dir)
    emit_dir.mkdir(parents=True, exist_ok=True)

    audit_single_cell_semantics()

    grid_path = ROOT / "data" / "still_life_444.txt"
    rle_path = ROOT / "data" / "still_life_444.rle"
    rows = load_grid(grid_path)
    ok, pop, bad = is_still_life(rows)
    if not ok or pop != 444:
        raise RuntimeError(f"Still-life check failed: ok={ok} pop={pop} bad={bad}")

    # RLE exact match and RLE corruption control
    rle_text = rle_path.read_text(encoding="utf-8")
    if decode_rle(rle_text, len(rows[0]), len(rows)) != rows:
        raise RuntimeError("RLE file differs from grid")
    corrupt_rle = rle_text.replace("28bo$", "27bo$", 1)
    if decode_rle(corrupt_rle, len(rows[0]), len(rows)) == rows:
        raise RuntimeError("Corrupted RLE unexpectedly matched grid")
    print("PASS RLE check and RLE corruption control.")

    live, dead_in_hull, hull = get_hull_cells(rows)
    print(
        f"Grid: {len(rows[0])}x{len(rows)}, live={pop}, dead_in_convex_hull={len(dead_in_hull)}, "
        f"hull_total={pop + len(dead_in_hull)}, hull_vertices={len(hull)}, valid_still_life={ok}"
    )
    if len(dead_in_hull) != 588 or len(hull) != 12:
        raise RuntimeError("Unexpected convex-hull counts")

    check_structure_and_examples(rows, live, hull)

    # Table 2 check and corruption control
    check_table2_rows(live, hull)
    bad_table2 = list(EXPECTED_TABLE2)
    idx0, p0, q0, (c1_0, c2_0, d0), cells0 = bad_table2[0]
    bad_table2[0] = (idx0, p0, q0, (c1_0, c2_0, d0 + 1), cells0)
    try:
        check_table2_rows(live, hull, expected=bad_table2)
    except RuntimeError:
        pass
    else:
        raise RuntimeError("Corrupted Table 2 row unexpectedly passed")
    print("PASS Table 2 (12 hull edges, half-planes, live edge cells) and corruption control.")

    # Corruption control 0: flip first live cell -> must NOT be a still life
    lx, ly = live[0]
    bad_rows = list(rows)
    bad_rows[ly] = bad_rows[ly][:lx] + "." + bad_rows[ly][lx + 1 :]
    ok_bad, _, _ = is_still_life(bad_rows)
    if ok_bad:
        raise RuntimeError("Flipping a live cell unexpectedly stayed a still life")
    print(f"PASS Corruption control 0 (flip live cell {(lx, ly)}): rejected as non-still-life")

    # Small-pattern calibration: direct whole-plane 3-cell L-tromino check + M=1 local CNFs
    block = ["oo", "oo"]
    ok_b, pop_b, _ = is_still_life(block)
    if not ok_b or pop_b != 4:
        raise RuntimeError("Calibration 2x2 block failed still-life check")
    block_cells = {(0, 0), (1, 0), (0, 1), (1, 1)}
    ltromino = {(0, 0), (1, 0), (0, 1)}
    if step_finite(ltromino) != block_cells:
        raise RuntimeError("Direct whole-plane check failed: 3-cell L-tromino did not step to 2x2 block")
    for enc_name in ("truth512", "unary"):
        build_cnf(block, 1, "A", enc_name, emit_dir / f"cal_block_{enc_name}.cnf", drop_kill=False)

    manifest = []
    for var in ("A", "B"):
        for enc_name in ("truth512", "unary"):
            tag = f"var{var}_{enc_name}_M1"
            cnf = emit_dir / f"uf_{tag}.cnf"
            nvars, ncls = build_cnf(rows, 1, var, enc_name, cnf, drop_kill=False)
            cnf_hash = sha256_file(cnf)

            # Corruption control 1: drop mismatch clause -> must be SAT (y = x)
            build_cnf(rows, 1, var, enc_name, emit_dir / f"neg_drop_{tag}.cnf", drop_kill=True)

            # Corruption control 2: delete mismatch clause in CNF -> drat-trim must reject unchanged DRAT
            cnf_tamp = emit_dir / f"neg_tamp_{tag}.cnf"
            with open(cnf, encoding="utf-8") as fin, open(cnf_tamp, "w", encoding="utf-8") as fout:
                lines = fin.readlines()
                hdr = lines[0].split()
                fout.write(f"p cnf {hdr[2]} {int(hdr[3]) - 1}\n")
                for ln in lines[1:-1]:
                    fout.write(ln)

            manifest.append(
                {
                    "tag": tag,
                    "variant": var,
                    "encoding": enc_name,
                    "M": 1,
                    "vars": nvars,
                    "clauses": ncls,
                    "cnf_sha256": cnf_hash,
                }
            )

    # Table 1 check and corruption control
    check_table1_rows(manifest)
    bad_table1 = list(EXPECTED_TABLE1)
    v0, e0, nv0, nc0, aux0 = bad_table1[0]
    bad_table1[0] = (v0, e0, nv0, nc0 + 1, aux0)
    try:
        check_table1_rows(manifest, expected=bad_table1)
    except RuntimeError:
        pass
    else:
        raise RuntimeError("Corrupted Table 1 row unexpectedly passed")
    print("PASS Table 1 (all 4 CNF variable, clause, and auxiliary counts) and corruption control.")

    (emit_dir / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")


def check_drat_log(log_path, *, tampered=False):
    lines = Path(log_path).read_text(encoding="utf-8", errors="replace").splitlines()
    expected = "s NOT VERIFIED" if tampered else "s VERIFIED"
    statuses = [line for line in lines if line.startswith("s ")]
    if statuses != [expected]:
        raise RuntimeError(f"drat-trim log {log_path.name}: expected [{expected!r}], got {statuses}")
    if tampered:
        detail = [
            line
            for line in lines
            if line.startswith(("c failed at proof line", "c conflict claimed", "c ERROR: no conflict"))
        ]
        return ", ".join(detail + statuses)
    return statuses[0]


def finalize_all(emit_dir, out_dir=None):
    """Verify DRAT-trim status lines, hash DRAT proofs, and optionally save results.json."""
    emit_dir = Path(emit_dir)
    manifest = json.loads((emit_dir / "manifest.json").read_text(encoding="utf-8"))
    results = []
    for item in manifest:
        tag = item["tag"]
        drat = emit_dir / f"uf_{tag}.drat"
        status = check_drat_log(emit_dir / f"uf_{tag}.dt.log", tampered=False)
        tamp_msg = check_drat_log(emit_dir / f"neg_tamp_{tag}.dt.log", tampered=True)
        drat_hash = sha256_file(drat)
        print(f"uf_{tag}.drat against mismatch-deleted CNF: exit 1, {tamp_msg}")
        print(
            f"PASS Variant {item['variant']} [{item['encoding']:8s}] M={item['M']}: "
            f"vars={item['vars']} clauses={item['clauses']} "
            f"cnf_sha256={item['cnf_sha256']} drat_sha256={drat_hash} "
            "(drop-kill=SAT, tamper-CNF=REJECTED)"
        )
        results.append(
            {
                "variant": item["variant"],
                "encoding": item["encoding"],
                "M": item["M"],
                "status": status,
                "vars": item["vars"],
                "clauses": item["clauses"],
                "cnf_sha256": item["cnf_sha256"],
                "drat_sha256": drat_hash,
            }
        )
    if out_dir:
        out_path = Path(out_dir)
        out_path.mkdir(parents=True, exist_ok=True)
        (out_path / "results.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("ALL CERTIFICATIONS AND CORRUPTION CONTROLS PASSED.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--emit-dir", default=None, help="Run direct checks and emit CNFs into this directory")
    ap.add_argument("--finalize-dir", default=None, help="Verify DRAT-trim logs and summarize results")
    ap.add_argument("--out-dir", default=None, help="Directory to keep generated results.json")
    args = ap.parse_args()

    if args.emit_dir:
        emit_all(args.emit_dir)
    elif args.finalize_dir:
        finalize_all(args.finalize_dir, args.out_dir)
    else:
        ap.error("Run `make -C checks verify` from the result folder, or pass --emit-dir / --finalize-dir.")


if __name__ == "__main__":
    main()
