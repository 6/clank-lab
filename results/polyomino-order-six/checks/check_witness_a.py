#!/usr/bin/env python3
"""Independent checker A: BFS connectivity, hole-freeness, witness congruence, and MRV exact-cover for k=1..5."""
import json
import sys
from collections import deque
from pathlib import Path

def normalize(cells):
    mx = min(x for x, y in cells)
    my = min(y for x, y in cells)
    return frozenset((x - mx, y - my) for x, y in cells)

def get_orientations(cells, allow_reflections=True):
    out = set()
    for refl in ((False, True) if allow_reflections else (False,)):
        q = [(-x if refl else x, y) for x, y in cells]
        for _ in range(4):
            out.add(normalize(q))
            q = [(-y, x) for x, y in q]
    return sorted(out, key=lambda s: sorted(s))

def check_connected_and_hole_free(tile):
    tset = set(tile)
    assert len(tset) == len(tile) and len(tile) > 0
    # Edge connectivity via BFS
    q = deque([tile[0]])
    vis = {tile[0]}
    while q:
        x, y = q.popleft()
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nb = (x + dx, y + dy)
            if nb in tset and nb not in vis:
                vis.add(nb)
                q.append(nb)
    assert len(vis) == len(tset), "Tile is not edge-connected"
    # Hole-freeness via exterior BFS in padded bounding box
    xs = [x for x, y in tile]; ys = [y for x, y in tile]
    x0, x1, y0, y1 = min(xs) - 1, max(xs) + 1, min(ys) - 1, max(ys) + 1
    ext = {(x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1)} - tset
    start = (x0, y0)
    q = deque([start]); evis = {start}
    while q:
        x, y = q.popleft()
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nb = (x + dx, y + dy)
            if nb in ext and nb not in evis:
                evis.add(nb)
                q.append(nb)
    assert evis == ext, "Tile has a hole"

def mrv_exact_cover(orients, a, b, k):
    placements = []
    for o in orients:
        ow = max(x for x, y in o) + 1
        oh = max(y for x, y in o) + 1
        for oy in range(b - oh + 1):
            for ox in range(a - ow + 1):
                m = 0
                for x, y in o:
                    m |= 1 << ((oy + y) * a + (ox + x))
                placements.append(m)
    if not placements:
        return False, 0
    full = (1 << (a * b)) - 1
    by_cell = [[] for _ in range(a * b)]
    for m in placements:
        for c in range(a * b):
            if (m >> c) & 1:
                by_cell[c].append(m)
    nodes = 0
    def dfs(used, depth):
        nonlocal nodes
        nodes += 1
        if used == full:
            return True
        if depth == k:
            return False
        best_opts = None
        for c in range(a * b):
            if not ((used >> c) & 1):
                opts = [m for m in by_cell[c] if (m & used) == 0]
                if not opts:
                    return False
                if best_opts is None or len(opts) < len(best_opts):
                    best_opts = opts
                    if len(best_opts) == 1:
                        break
        for m in best_opts:
            if dfs(used | m, depth + 1):
                return True
        return False
    return dfs(0, 0), nodes

def main(path):
    d = json.loads(Path(path).read_text())
    tile = [tuple(c) for c in d["tile"]]
    W, H = d["rectangle"]
    assert len(tile) == 38
    check_connected_and_hole_free(tile)

    rot_orients = set(get_orientations(tile, allow_reflections=False))
    d4_orients = get_orientations(tile, allow_reflections=True)
    assert len(rot_orients) == 4 and len(d4_orients) == 8

    # Verify 6-copy tiling
    assert len(d["placements"]) == 6
    covered = {}
    for pl in d["placements"]:
        cells = [tuple(c) for c in pl["cells"]]
        assert len(cells) == 38 and len(set(cells)) == 38
        assert normalize(cells) in rot_orients, f"Placement {pl['label']} is not a pure rotation of P38"
        for x, y in cells:
            assert 0 <= x < W and 0 <= y < H, f"Cell {(x, y)} out of bounds"
            assert (x, y) not in covered, f"Overlap at {(x, y)}"
            covered[(x, y)] = pl["label"]
    assert len(covered) == W * H == 228

    # Verify ALL k=1..5 factor rectangles (reflections INCLUDED) via MRV exact cover
    checked_rects = 0
    for k in range(1, 6):
        area = 38 * k
        for a in range(1, area + 1):
            if area % a == 0 and a <= area // a:
                b = area // a
                found, nodes = mrv_exact_cover(d4_orients, a, b, k)
                assert not found, f"Found unexpected {k}-copy tiling of {a}x{b}!"
                checked_rects += 1

    print(f"PASS checker A: 38-cell hole-free polyomino, 6-copy {W}x{H} pure-rotation tiling, all {checked_rects} smaller factor rectangles (k=1..5, full D4) impossible")

if __name__ == "__main__":
    main(sys.argv[1])
