"""Check the post-fixed-point certificate directly on physical boards."""
import sys
from itertools import combinations


def code(height, cells):
    # A cell is a (rank, file) pair in physical coordinates.
    bottom = height - 1
    ranks = sorted({0, bottom, *(row for row, _ in cells)})
    lengths = [y - x for x, y in zip(ranks, ranks[1:])]
    prefix = [0]
    for length in lengths:
        prefix.append(prefix[-1] + (length if length < 4 else 4 + length % 2))
    row_map = dict(zip(ranks, prefix))
    a, b, f = [2 * row_map[r] + c // 2 for r, c in cells]
    return prefix[-1] + 1, min(a, b), max(a, b), f


def masks(path):
    table = {}
    with open(path, encoding="ascii") as source:
        for line in source:
            n, g, h, f, value = map(int, line.split())
            key = n, g, h, f
            if key in table or not 0 <= value < 4096:
                raise ValueError("duplicate position or invalid mask")
            table[key] = value
    return table


def check(table, first_height=1, last_height=29):
    covered = set()
    goals = set()
    move_labels = {}
    for height in range(first_height, last_height + 1):
        board = [(r, c) for r in range(height) for c in range(4) if (r + c) % 2]
        # Enumerate edges from physical adjacency. A goose's successor has
        # greater row; there are no jump, capture or shared-square moves.
        neighbors = {p: [q for q in board if abs(p[0]-q[0]) == abs(p[1]-q[1]) == 1]
                     for p in board}
        codes = {}
        for a, b in combinations(board, 2):
            for f in board:
                if f not in (a, b):
                    codes[a, b, f] = code(height, (a, b, f))
        for (a, b, f), key in codes.items():
            covered.add(key)
            if key not in table:
                raise ValueError(f"missing position {key}")
            mask = table[key]
            after = [[], []]
            labels = []
            for i, goose in enumerate((a, b)):
                other = (b, a)[i]
                for q in neighbors[goose]:
                    if q[0] > goose[0] and q not in (other, f):
                        labels.append((i, 1, q[1]-goose[1]))
                        pair = sorted((other, q))
                        after[0].append(table[codes[pair[0], pair[1], f]])
            for q in neighbors[f]:
                if q not in (a, b):
                    labels.append((2, q[0]-f[0], q[1]-f[1]))
                    after[1].append(table[codes[a, b, q]])
            signature = frozenset(labels)
            if move_labels.setdefault(key, signature) != signature:
                raise ValueError(f"inconsistent move labels at {key}")
            for t, child in enumerate(after):
                # Union of child masks encodes existence, intersection universality.
                any_child, every_child = 0, 4095
                for target in child:
                    any_child |= target
                    every_child &= target
                for comp in range(3):
                    for side in range(2):
                        i = 4*comp + 2*side + t
                        if not (mask >> i & 1):
                            continue
                        child_bit = 1 << (i ^ 1)
                        exists = t == side
                        ok = bool((any_child if exists else every_child) & child_bit)
                        if comp:
                            nxt = (1-t if comp == 1 else t)
                            extra = bool(mask & (1 << (4*nxt + 2*side + 1-t)))
                            ok = (ok or extra) if exists else (ok and extra)
                        if not ok:
                            raise ValueError(f"unsafe assertion at {key} bit {i}")
            # Use physical file coordinates local to the northern goose row;
            # at odd absolute parity mirror the whole board.
            r = a[0]
            if height - r < 5 or f[0] <= r:
                continue
            across = (lambda c: 3-c) if r % 2 else (lambda c: c)
            local = sorted(((p[0]-r, across(p[1])) for p in (a, b)))
            fx = f[0]-r, across(f[1])
            if local == [(0, 1), (1, 2)]:
                comp = 1
            elif local == [(0, 1), (0, 3)]:
                comp = 0 if r and fx == (1, 2) else 2 if r and fx[0] == 2 else 1
            else:
                continue
            goals.add((key, comp))
            if (mask >> (4*comp)) & 6 != 6:
                raise ValueError(f"missing second-player survival at {key} for {comp}")
    if first_height == 1 and covered != table.keys():
        raise ValueError("extraneous certificate rows")
    return len(covered), len(goals)


if __name__ == "__main__":
    count, goals = check(masks(sys.argv[1]))
    print(f"Certified {count} positions and {goals} starting comparisons")
