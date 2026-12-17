"""Independent completeness check of the 5195-view catalog.
Reads the supplied view file, then for each view checks
legality by my own BFS, computes its orbit size under my own construction
of the rooted-tree automorphism group, checks the orbits are distinct, and
compares the sum of orbit sizes with the labelled total from enum.c."""
import sys
from itertools import permutations, product
# my group: arm perm s, parent swaps (3 bits), leaf swaps (6 bits)
G = set()
for s in permutations(range(3)):
    for ps in product((0,1), repeat=3):
        for ls in product((0,1), repeat=6):
            img = []
            for i in range(12):
                a, p, q = i//4, (i//2) % 2, i % 2
                img.append(4*s[a] + 2*(p ^ ps[a]) + (q ^ ls[i//2]))
            G.add(tuple(img))
G = list(G); assert len(G) == 3072

adj0 = {v: set() for v in range(22)}
def e(a, b): adj0[a].add(b); adj0[b].add(a)
for c in (1,2,3): e(0, c)
for g in range(4, 10): e(1 + (g-4)//2, g)
for l in range(12): e(4 + l//2, 10 + l)

def legal(E):
    adj = {v: set(w) for v, w in adj0.items()}
    for i, j in E:
        a, b = 10+i, 10+j
        if a == b or b in adj[a]: return False
        # distance before adding must be >= 6
        d = {a: 0}; fr = [a]
        while fr:
            nf = []
            for u in fr:
                for w in adj[u]:
                    if w not in d: d[w] = d[u]+1; nf.append(w)
            fr = nf
        if d.get(b, 99) < 6: return False
        adj[a].add(b); adj[b].add(a)
    return all(len(adj[10+i]) <= 3 for i in range(12))

def canon(F, E, p):
    return (sum(1 << p[i] for i in range(12) if F >> i & 1),
            tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in E)))

total = 0; seen = set(); n = 0
for line in open(sys.argv[1]):
    F, *edges = map(int, line.split())
    assert 0 <= F < 4096 and all(0 <= m < 4096 for m in edges)
    E = [tuple(i for i in range(12) if u >> i & 1) for u in edges]
    assert all(len(x) == 2 for x in E)
    ends = 0
    for i, j in E: ends |= (1 << i) | (1 << j)
    assert F & ends == ends
    # legality order-independent: legal(E) checks sequentially, and any order of a legal set passes
    assert legal(E), (F, E)
    orb = {canon(F, E, p) for p in G}
    key = min(orb)
    assert key not in seen
    seen.add(key)
    total += len(orb); n += 1
print("views", n, "distinct orbits", len(seen), "sum of orbit sizes", total)
assert total == int(sys.argv[2]) == 11171072 and n == 5195, "orbit sum"
