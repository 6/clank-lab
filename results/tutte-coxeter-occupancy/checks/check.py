"""Check the three local duals using only the Python standard library."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
import json
import sys

if not __debug__:
    raise RuntimeError("assertions required")

FULL = 4095
D = [0, 0, 16, 16, 4]
T = [1,30,390,2890,13515,41736,86610,120690,111225,66090,24948,6420,1370,240,30,2]


def add(*terms):
    z = [0] * max(map(len, terms))
    for p in terms:
        for j, a in enumerate(p):
            z[j] += a
    return z


def mul(p, q):
    z = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                z[i+j] += a*b
    return z


def lin(terms):
    return add(*([k*a for a in p] for k, p in terms if k))


def positive(p, left, right, strict=False):
    # Taylor shift followed by homogenization. Test both endpoints
    # (the left endpoint of the first piece is excluded for strictness).
    n = len(p)-1
    q = [a*132**(n-i) for i, a in enumerate(p)]
    u = [(right-left)**i * sum(q[j]*comb(j, i)*left**(j-i) for j in range(i, n+1))
         for i in range(n+1)]
    b = [sum(comb(n-i, k-i)*u[i] for i in range(k+1)) for k in range(n+1)]
    assert min(b) >= 0, ("negative interval coefficient", left, right, b.index(min(b)))
    if strict:
        assert b[-1] > 0 and (left == 0 or b[0] > 0), "denominator"


def typ(m):
    pairs = [((m >> i) & 3).bit_count() for i in range(0, 12, 2)]
    return tuple(sorted(tuple(sorted(pairs[j:j+2])) for j in (0, 2, 4)))


def completions():
    # Eight triples, indexed by (A leaf, B parent). For each B parent,
    # the two siblings of A use different actual leaves. Likewise for C.
    def choices():
        for v in product(range(2), repeat=4):
            yield [[2*j + (v[2*(i//2)+j] ^ (i % 2)) for j in range(2)]
                   for i in range(4)]
    for b, c, sw in product(choices(), choices(), product(range(2), repeat=4)):
        w = [(i, 4+b[i][j], 8+c[i][sw[i]^j]) for i in range(4) for j in range(2)]
        # A shared leaf forbids even siblings in another arm (4- or 6-cycle).
        if any(sum(i == j for i,j in zip(s,t)) >= 1 and
               sum(i//2 == j//2 for i,j in zip(s,t)) >= 2
               for s,t in combinations(w,2)):
            continue
        masks = [sum(1<<i for i in t) for t in w]
        if any(a&b and b&c and c&a for a,b,c in combinations(masks,3)):
            continue
        yield masks


def saturated():
    seen = set()
    n = 0
    for edges in completions():
        n += 1
        unions = {0}
        for e in edges:
            unions |= {m|e for m in unions}
        seen.update(typ(FULL ^ m) for m in unions)
    assert n and len(seen) == 13
    print("saturated completions", n, "types", len(seen))
    return seen


def views():
    # Grow leaf edges, taking orbits before augmenting again. Encode each
    # candidate pair as a single bit, include the identity permutation.
    pairs = [(i,j) for i,j in combinations(range(12),2) if i//4 != j//4]
    bits = [(1<<i)|(1<<j) for i,j in pairs]
    name = {m: 1<<i for i,m in enumerate(bits)}
    group = []
    for arms in permutations(range(3)):
        for f in range(512):
            group.append([1 << (4*arms[i//4] + (i%4 ^ (f>>(i//2)&1)
                                        ^ (2*(f>>(6+i//4)&1)))) for i in range(12)])
    images = [[name[p[i]|p[j]] for p in group] for i,j in pairs]
    d = [[2*(int(i!=j)+int(i//2!=j//2)+int(i//4!=j//4))
          for i in range(12)] for j in range(12)]
    nodes = [([], d, [0]*12, [0]*len(group))]
    known = {0}
    for ids, dist, deg, labels in nodes:
        code = sum(1<<k for k in ids)
        stab = [p for x,p in zip(labels, group) if x == code]
        ends = sum(1<<i for i in range(12) if deg[i])
        done = set()
        m = FULL ^ ends
        while True:
            if m not in done:
                yield m|ends, [bits[k] for k in ids]
                idx = [i for i in range(12) if m>>i&1]
                done.update(sum(p[i] for i in idx) for p in stab)
            if not m:
                break
            m = (m-1) & (FULL ^ ends)
        for k,(i,j) in enumerate(pairs):
            if dist[i][j] < 6 or max(deg[i],deg[j]) == 2:
                continue
            new = [a|b for a,b in zip(labels, images[k])]
            key = min(new)
            if key in known:
                continue
            known.add(key)
            v = deg.copy()
            v[i] += 1
            v[j] += 1
            nd = [[min(dist[a][b], dist[a][i]+1+dist[j][b], dist[a][j]+1+dist[i][b])
                   for a in range(12)] for b in range(12)]
            nodes.append((ids+[k], nd, v, new))
    assert len(nodes) == 602


def fixed(m, keys):
    # Fix the 12 leaf spins and exhaust all 10 remaining spins.
    rows = [[0]*23 for _ in range(17)]
    for s in range(1024):
        x = [(s>>i)&1 for i in range(10)] + [(m>>i)&1 for i in range(12)]
        if any(x[i] and x[(i-2)//2] for i in range(4,22)) or (x[0] and any(x[1:4])):
            continue
        n = sum(x)
        rows[0][n] += 3
        rows[-1][n] -= 3*x[0]
        if any(x[:4]):
            continue
        for i in range(3):
            if any(x[4+2*i:6+2*i]):
                continue
            a,b = sorted(sum(x[4+2*j:6+2*j]) for j in range(3) if i != j)
            c,d = sorted(sum(x[10+4*i+2*j:12+4*i+2*j]) for j in range(2))
            l,r = 4*a+b, 4*c+d
            if l != r:
                rows[1+keys.index(sorted((l,r)))][n] += 1 if l<r else -1
    return rows


def census(out):
    labels = [typ(m) for m in range(4096)]
    stats = []
    for m, edges in views():
        print(m,*edges,file=out)
        counts = Counter()
        u = m
        while True:
            if all(u&e != e for e in edges):
                counts[labels[u]] += 1
            if not u:
                break
            u = (u-1) & m
        stats.append((labels[m], bool(edges), counts))
    assert len(stats) == 5195, "view count"
    return stats, {t: i for i,t in enumerate(labels)}


def check(stats, mat, tight, v, left, right):
    assert len(v)==18 and all(p and all(type(i) is int for i in p) for p in v)
    a, g, den = v[0], v[-2], v[-1]
    assert not any(lin([(30,mul(a,T)),(-1,mul(den,[i*c for i,c in enumerate(T)]))])), "cage ratio"
    positive(den,left,right,True)
    positive(g,left,right)
    comp = {t: add(*(mul(row,p) for row,p in zip(rows, v[:16]+[den])))
            for t,rows in mat.items()}
    debit = mul(g,D)
    z = 0
    single = double = None
    for t, chords, counts in stats:
        h = lin((n,comp[u]) for u,n in counts.items())
        if not chords and t in tight:
            assert not any(h), "saturated equality"
        if not chords and t == typ(FULL):
            continue
        r = add(h, mul([t.count((1,1))],g), mul([-t.count((2,2))],debit))
        positive(r,left,right)
        z += int(not any(r))
        if not chords and t == typ(FULL-1):
            single = r
        if not chords and t == typ(FULL-17):
            double = r
    for i,j in ((3,0),(1,1),(0,2)):
        p = add(mul([0,i],single), mul([0,j,j],double), mul([-3,-6,-3],debit))
        positive(p,left,right)
    print(left,right,"zero ordinary slacks",z)


def main():
    with open(sys.argv[1]) as f:
        keys,*pieces = json.load(f)
    assert keys == [list(k) for k in combinations([0,1,2,5,6,10],2)]
    assert len(pieces)==3
    with open(sys.argv[2],"w") as out:
        stats,reps = census(out)
    tight = saturated()
    mat = {t:fixed(m,keys) for t,m in reps.items()}
    for v,(l,r) in zip(pieces, [(0,11),(11,12),(12,132)]):
        check(stats,mat,tight,v,l,r)
    print("5195 views, 3 pieces OK")


if __name__ == "__main__":
    main()
