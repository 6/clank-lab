"""End-to-end check on actual graphs (McGee (3,7)-cage, Tutte-Coxeter):
for every root v, sum over all global independent sets I of
x^|I| (3A - 3B[v in I] + sum_u phi(v,u;I)), with phi computed directly on the
graph. Check the per-root sums are >= 0 on each
piece (sampled exactly), the phi sum cancels, and the total equals 3(nAZ - BM)."""
import json, sys
from fractions import Fraction as Fr

keys, *pieces = json.load(open(sys.argv[1]))

def lcf(n, pat):
    adj = {i:set() for i in range(n)}
    for i in range(n):
        for j in (i-1, i+1): adj[i].add(j % n)
        j = (i + pat[i % len(pat)]) % n; adj[i].add(j); adj[j].add(i)
    return adj
def girth(adj):
    best = 99
    for s in adj:
        dist={s:0}; par={s:None}; fr=[s]
        while fr:
            nf=[]
            for u in fr:
                for w in adj[u]:
                    if w not in dist: dist[w]=dist[u]+1; par[w]=u; nf.append(w)
                    elif par[u]!=w: best=min(best,dist[u]+dist[w]+1)
            fr=nf
    return best
mcgee = lcf(24, [12,7,-7])
tc = lcf(30, [-13,-9,7,-7,9,13])
for name, adj in [("McGee", mcgee), ("Tutte-Coxeter", tc)]:
    n = len(adj); assert all(len(adj[v]) == 3 for v in adj)
    assert girth(adj) == (7 if n == 24 else 8)
    print(name, "n", n, "girth", girth(adj))
    nb = [sum(1<<w for w in adj[v]) for v in range(n)]
    sets = []
    def rec(i, m):
        if i == n: sets.append(m); return
        rec(i+1, m)
        if not nb[i] & m: rec(i+1, m | (1<<i))
    rec(0, 0)
    assert len(sets) == (34305 if n == 24 else 476187)
    print(" independent sets:", len(sets))
    def code(I, a, b):
        # side at a facing away from b: a and its two other neighbours vacant
        ch = [c for c in adj[a] if c != b]
        if I>>a&1 or any(I>>c&1 for c in ch): return None
        cnt = sorted(sum(I>>g&1 for g in adj[c] if g != a) for c in ch)
        return 4*cnt[0]+cnt[1]
    # polynomials per root: coefficient vectors over the 17 basis entries
    per_root = []
    phisum_total = [[0]*(n+1) for _ in range(17)]
    for v in range(n):
        vec = [[0]*(n+1) for _ in range(17)]
        for I in sets:
            k = I.bit_count()
            vec[0][k] += 3
            if I>>v&1: vec[16][k] -= 3
            for u in adj[v]:
                l, r = code(I, v, u), code(I, u, v)
                if l is None or r is None or l == r: continue
                j = 1 + keys.index(sorted((l, r)))
                vec[j][k] += 1 if l < r else -1
                phisum_total[j][k] += 1 if l < r else -1
        per_root.append(vec)
    assert not any(any(row) for row in phisum_total), "phi does not cancel"
    Z = [0]*(n+1); M=[0]*(n+1)
    for I in sets: Z[I.bit_count()] += 1
    M = [k*c for k,c in enumerate(Z)]
    def ev(p, x): return sum(c*x**i for i,c in enumerate(p))
    worst = None
    for piece,(l,r) in zip(pieces, [(0,11),(11,12),(12,132)]):
        basis = [piece[0]] + piece[1:16] + [piece[17]]
        for t in range(1, 41):
            x = Fr(l,132) + Fr(r-l,132)*Fr(t,40)
            bv = [ev(p, x) for p in basis]
            vals = [sum(ev(vec[k], x)*bv[k] for k in range(17)) for vec in per_root]
            tot = sum(vals)
            A, B = bv[0], bv[16]
            assert tot == 3*(n*A*ev(Z,x) - B*ev(M,x)), "transport identity"
            assert min(vals) >= 0 and (n != 30 or max(vals) == 0), "per-root margin"
            mn = min(vals)
            if worst is None or mn < worst[0]: worst = (mn, x)
            # Delta >= 0
            ZT = [1,30,390,2890,13515,41736,86610,120690,111225,66090,24948,6420,1370,240,30,2]
            MT = [k*c for k,c in enumerate(ZT)]
            assert n*ev(Z,x)*ev(MT,x) - 30*ev(ZT,x)*ev(M,x) >= 0, ("Delta<0", x)
    print(" min per-root local sum over samples:", float(worst[0]), "at x =", worst[1],
          "| Delta >= 0 at all samples, transport identity exact")
