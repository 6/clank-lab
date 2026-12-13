"""Integer dual and support checker. Python 3.10+, no search dependencies."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys


def require(test, why):
    if not test:
        raise SystemExit(why)


def covered(n):
    """Masks requiring two occupied positions, without projecting the grid."""
    centres = [1 << (r*n+c) for r, c in product(range(1, n-1), repeat=2)]
    boxes = {u: (u >> 1) | u | (u << 1) for u in centres}
    boxes = {u: row | (row << n) | (row >> n) for u, row in boxes.items()}
    return [*boxes.values(), *(u | v | (boxes[u] ^ boxes[v])
                              for u, v in combinations(centres, 2))]


def transpose(p):
    return sum(((p >> i) & 1) << (4*(i % 4) + i//4) for i in range(16))


def strips(p):
    q = transpose(p)
    return p & 4095, p >> 4, q & 4095, q >> 4


def rows(p):
    return tuple((p >> i) & 15 for i in (0, 4, 8, 12))


def kind(p):
    counts = tuple(r.bit_count() for r in rows(p))
    for name, seq in [('A', (0, 2, 1, 2)), ('B', (2, 1, 1, 1))]:
        if any(counts == seq[i:] + seq[:i] for i in range(4)):
            return name
    raise SystemExit(f"unknown profile {counts}")


def check_dual(v, report):
    masks = covered(4)
    tight = set()
    count = 0
    for p in range(65536):
        if any((p & m).bit_count() < 2 for m in masks):
            report.write("x\n")
            continue
        count += 1
        t, d, l, r = strips(p)
        h = 42*(p.bit_count()-5) - v[t] + v[d] - v[l] + v[r]
        require(h >= 0, f"negative slack {p:04x}")
        report.write(f"{h}\n")
        if h == 0:
            tight.add(p)
    require(count == 56122 and len(tight) == 176, "wrong admissible or tight count")
    require(max(map(abs, v)) == 84, "wrong potential maximum")
    return tight


def neighbours(pool):
    index = {}
    for p in pool:
        for i, strip in enumerate(strips(p)):
            index.setdefault((i, strip), set()).add(p)
    return {p: [index.get((i ^ 1, s), set()) for i, s in enumerate(strips(p))]
            for p in pool}


def families(pool, steps):
    typ = {p: kind(p)+kind(transpose(p)) for p in pool}
    require(Counter(typ.values()) == {'AA': 16, 'AB': 32, 'BA': 32}, "types")
    require({transpose(p) for p in pool} == pool, "transpose")
    for p in pool:
        for group in steps[p]:
            require(all(typ[p] == typ[q] for q in group), "mixed edge")
    # In AA the four sites of the base parity are in the two weight-two rows.
    aa = {}
    for i, j in product(range(2), repeat=2):
        full = sum(1 << (4*r+c) for r in (i, i+2) for c in (j, j+2))
        for r in (1-i, 3-i):
            for c in (1-j, 3-j):
                aa[full | (1 << (4*r+c))] = (i, j)
    require(aa.keys() == {p for p in pool if typ[p] == 'AA'}, "sublattices")
    for p, (i, j) in aa.items():
        for q in steps[p][1]:
            require(aa[q] == (1-i, j), "south parity")
        for q in steps[p][3]:
            require(aa[q] == (i, 1-j), "east parity")

    ab = {p for p in pool if typ[p] == 'AB'}
    pair = [3, 6, 12, 9]
    start = set()
    generated = set()
    for a, s, t in product(range(4), (-1, 1), (-1, 1)):
        b = (a+s) % 4
        c = (b+2) % 4
        d = (c+t) % 4
        block = (0, pair[a], 15 ^ (pair[a] | pair[b]), pair[b],
                 0, pair[c], 15 ^ (pair[c] | pair[d]), pair[d])
        start.add(block[:4])
        generated.update(block[k:k+4] for k in range(4))
    require({rows(p) for p in ab} == generated, "band converse")
    require({rows(p) for p in ab if not p & 15} == start and len(start) == 8,
            "band starts")
    for p in ab:
        a, b, c, _ = rows(p)
        require(b or a ^ c == 15, "band recurrence")
        shifted = ((p & 0xeeee) >> 1) | ((p & 0x1111) << 3)
        require(steps[p][3] == {shifted}, "band horizontal successor")


def five(pool, steps):
    # Enumerate four overlapping E windows. Check equality on each
    # glued cell, then apply all radius-one and distance-two tests.
    masks = covered(5)
    seen = set()
    for a in pool:
        for b, c in product(steps[a][3], steps[a][1]):
            for d in steps[b][1] & steps[c][3]:
                square = {}
                for i, p in enumerate((a, b, c, d)):
                    for k in range(16):
                        pos = 5*(i//2+k//4) + i%2 + k%4
                        bit = (p >> k) & 1
                        require(square.setdefault(pos, bit) == bit, "gluing")
                require(len(square) == 25, "missing cell")
                q = sum(x << j for j, x in square.items())
                require(all((q & m).bit_count() >= 2 for m in masks), "five-square")
                seen.add(q)
    require(len(seen) == 104, "five-square count")
    return seen


def main(vector, table):
    v = list(map(int, Path(vector).read_text().split()))
    require(len(v) == 4096, "potential length")
    with open(table, 'w') as report:
        pool = check_dual(v, report)
        for size in (96, 80, 80):
            pool = {p for p, dirs in neighbours(pool).items() if all(dirs)}
            require(len(pool) == size, "pruning")
        require(sorted(pool) == [int(x, 16) for x in Path('equality.txt').read_text().split()],
                "wrong equality list")
        require(all(p.bit_count() == 5 for p in pool), "weight")
        steps = neighbours(pool)
        families(pool, steps)
        for q in sorted(five(pool, steps)):
            report.write(f"{q:07x}\n")
    print("dual valid=56122 tight=176 prune=96,80,80 types=16,32,32 five=104")


if __name__ == '__main__':
    main(*sys.argv[1:])
