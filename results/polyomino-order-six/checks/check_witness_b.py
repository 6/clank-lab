#!/usr/bin/env python3
"""Independent checker B: signed-permutation-matrix witness audit + elementary hand-proof bound check.

Shares zero code with checker A or encode_exclusions.py.
"""
import itertools
import json
import sys
from pathlib import Path

def main(path):
    obj = json.loads(Path(path).read_text())
    tile = [tuple(p) for p in obj["tile"]]
    W, H = obj["rectangle"]
    assert len(tile) == len(set(tile)) == 38

    # Connectivity without collections.deque
    rem = set(tile)
    seen = {rem.pop()}
    while rem:
        nxt = {p for p in rem if any(abs(p[0] - q[0]) + abs(p[1] - q[1]) == 1 for q in seen)}
        assert nxt, "Disconnected tile"
        seen |= nxt
        rem -= nxt

    # Check exact bounding box 12x5
    xs = [p[0] for p in tile]; ys = [p[1] for p in tile]
    assert min(xs) == 0 and max(xs) == 11 and min(ys) == 0 and max(ys) == 4

    # Verify all 6 placements by signed permutation matrices with det = +1 (pure rotations)
    board = [0] * (W * H)
    assert len(obj["placements"]) == 6
    for pl in obj["placements"]:
        q = [tuple(c) for c in pl["cells"]]
        assert len(q) == 38 and len(set(q)) == 38
        matched_rot = False
        for swap, sx, sy in itertools.product((0, 1), (-1, 1), (-1, 1)):
            det = (sx * sy) * (-1 if swap else 1)
            if det != 1:
                continue
            img = [(sx * p[swap], sy * p[1 - swap]) for p in tile]
            p0 = min(img); q0 = min(q)
            dx, dy = q0[0] - p0[0], q0[1] - p0[1]
            if sorted((x + dx, y + dy) for x, y in img) == sorted(q):
                matched_rot = True
                break
        assert matched_rot, f"Placement {pl['label']} failed signed-permutation rotation check"
        for x, y in q:
            assert 0 <= x < W and 0 <= y < H
            board[y * W + x] += 1
    assert all(v == 1 for v in board), "Board not partitioned"

    # Independently verify the exact-proof invariants for all 8 D4 orientations in k=1..5:
    # For every vertical (5x12) D4 orientation and every oy in 0..7 (inside R(a, 19)):
    #   (i) cells in middle band y in {7,8,9,10,11} is >= 10
    #   (ii) if cells in middle band == 10, then cells in end rows {0, 18} is == 5!
    vert_orients = set()
    for swap, sx, sy in itertools.product((0, 1), (-1, 1), (-1, 1)):
        img = [(sx * p[swap], sy * p[1 - swap]) for p in tile]
        mx = min(x for x, y in img); my = min(y for x, y in img)
        norm = frozenset((x - mx, y - my) for x, y in img)
        ow = max(x for x, y in norm) + 1; oh = max(y for x, y in norm) + 1
        if ow == 5 and oh == 12:
            vert_orients.add(norm)
    assert len(vert_orients) == 4
    for vo in vert_orients:
        for oy in range(0, 8): # 19 - 12 = 7
            mid = sum(1 for x, y in vo if 7 <= y + oy <= 11)
            ends = sum(1 for x, y in vo if (y + oy) in (0, 18))
            assert mid >= 10
            if mid == 10:
                assert ends == 5
        # For 5x38: row 0 intersection has size 0, 2, or 5; if size 5, row 1 has size 4
        r0 = sum(1 for x, y in vo if y == 0)
        r1 = sum(1 for x, y in vo if y == 1)
        assert r0 in (2, 5)
        if r0 == 5:
            assert r1 == 4

    print("PASS checker B: signed-permutation rotation tiling and hand-proof middle-band/end-row invariants verified")

if __name__ == "__main__":
    main(sys.argv[1])
