"""Independent finite audit: free masks first, direct short-path checks,
rooted generating functions, deletion and homogeneous Horner signs.
"""
import json
from functools import cache
from itertools import combinations, permutations, product
from math import comb
import sys

if not __debug__:
    raise RuntimeError("enable assertions")

V = range(12)
ALL = (1<<12)-1
X = (0,1)
bits = [1<<i for i in V]


def cage():
    # Duads and synthemes. Choose arbitrary duads, then choose among
    # the partitions disjoint from them.
    duads = list(combinations(range(6),2))
    lines = [sum(1<<duads.index(e) for e in trip)
             for trip in combinations(duads,3) if len(set().union(*trip)) == 6]
    assert len(lines) == 15
    z = [0]*31
    for m in range(1<<15):
        k = sum(not m&b for b in lines)
        for i in range(k+1):
            z[m.bit_count()+i] += comb(k,i)
    assert not any(z[16:])
    return z[:16]


def graph():
    # ordinary heap numbering below each first-level vertex
    adj = [set() for _ in range(22)]
    for i in range(21):
        j = 21 if i >= 18 else 12+i//2 if i<12 else 18+(i-12)//2
        adj[i].add(j)
        adj[j].add(i)
    return adj


def reaches(adj, a, length):
    s = {a}
    for _ in range(length):
        s = s.union(*(adj[i] for i in s))
    return s


def complete(adj):
    # No arm labels assumed in this backtrack. Fill the first unfinished
    # leaf. New neighbours incident to this leaf are added in order.
    if len(adj) == 30:
        yield [set(v) for v in adj[22:]]
        return
    i = next(i for i in V if len(adj[i])<3)
    candidates = [j for j in V if j>i and len(adj[j])<3 and j not in reaches(adj,i,4)]
    for j,k in combinations(candidates,2):
        if k in reaches(adj,j,4):
            continue
        triple = {i,j,k}
        if len(adj[i])==2 and sorted(adj[max(adj[i])]) >= sorted(triple):
            continue
        u = len(adj)
        adj.append(triple)
        for a in triple:
            adj[a].add(u)
        yield from complete(adj)
        adj.pop()
        for a in triple:
            adj[a].remove(u)


def group():
    # Independent construction by transpositions at internal nodes.
    g = [tuple(V)]
    for h in [1,2]:
        for a in range(0,12,2*h):
            g += [p[:a]+p[a+h:a+2*h]+p[a:a+h]+p[a+2*h:] for p in g]
    for p in g:
        for t in permutations([p[:4],p[4:8],p[8:]]):
            yield sum(t,())


def orbit_views():
    # Pick a mask before growing chords. At each size we must try every
    # legal augmentation, even if appending in increasing order fails.
    g = list(group())
    taken = set()
    for m in range(4096):
        if m in taken:
            continue
        f = [i for i in V if m&bits[i]]
        stab = []
        for p in g:
            b = sum(bits[p[i]] for i in f)
            taken.add(b)
            if m == b:
                stab.append(p)
        orb = set()
        stack = [()]
        while stack:
            e = stack.pop()
            yield m,e
            a = graph()
            for i,j in e:
                a[i].add(j)
                a[j].add(i)
            for i in f:
                if len(a[i]) == 3:
                    continue
                forbidden = reaches(a,i,5)
                for j in f:
                    if j<=i or j in forbidden or len(a[j]) == 3:
                        continue
                    sub = e+((i,j),)
                    key = min(tuple(sorted((min(p[x],p[y]),max(p[x],p[y]))
                                           for x,y in sub)) for p in stab)
                    if key not in orb:
                        orb.add(key)
                        stack.append(sub)
    assert len(taken)==4096


def plus(*ps):
    a = [0]*max(map(len,ps))
    for p in ps:
        for j,v in enumerate(p):
            a[j] += v
    return tuple(a)


def times(*ps):
    v = (1,)
    for p in ps:
        w = [0]*(len(p)+len(v)-1)
        for i,x in enumerate(v):
            if x:
                for j,y in enumerate(p):
                    w[i+j] += x*y
        v = tuple(w)
    return v


def neg(p):
    return tuple(-x for x in p)


def sign(p, l, r, strict=False):
    # (1+s)^n p((l+r*s)/(132+132*s)) scaled by 132^n.
    y = [p[-1]]
    for d,c in enumerate(p[-2::-1],1):
        y = [l*x + r*z + c*132**d*comb(d,j)
             for j,(x,z) in enumerate(zip(y+[0],[0]+y))]
    assert all(v>=0 for v in y), ("Bernstein failure",l,r)
    if strict:
        assert y[-1]>0 and (not l or y[0]>0)


@cache
def profile(m):
    z = [(m>>i&3).bit_count() for i in range(0,12,2)]
    return tuple(sorted(tuple(sorted(z[i:i+2])) for i in (0,2,4)))


def verify(keys, piece, l, r, cases, sat, z):
    A,*F,G,B = map(tuple,piece)
    assert len(F)==15 and all(p and all(type(i)==int for i in p) for p in piece)
    assert not any(
        plus(times((30,),A,z),neg(times(B,tuple(i*v for i,v in enumerate(z))))))
    sign(B,l,r,True)
    sign(G,l,r)
    phi = {}
    for (u,v),p in zip(keys,F):
        phi[u,v] = p
        phi[v,u] = neg(p)
    minus = times((-4,),G,X,X,(2,1),(2,1))

    @cache
    def fixed(t):
        # Number of vertices at distance 2 still available per arm
        b = [pair.count(0) for pair in t]
        occupied = times(X,*([(1,1)]*sum(b)))
        unoccupied = times(*[plus(times(*([(1,1)]*n)),X) for n in b])
        terms = [times((3,),A,plus(occupied,unoccupied)),times((-3,),B,occupied)]
        for i,pair in enumerate(t):
            right = 4*pair[0]+pair[1]
            j,k = [a for a in range(3) if a!=i]
            for x in range(b[j]+1):
                for y in range(b[k]+1):
                    left = 4*min(x,y)+max(x,y)
                    if left != right:
                        terms.append(times((comb(b[j],x)*comb(b[k],y),),phi[left,right],
                                           (0,)*(x+y)+(1,)))
        return (0,)*sum(map(sum,t))+plus(*terms)

    @cache
    def value(m,e):
        if not e:
            u = m
            total = []
            while True:
                total.append(fixed(profile(u)))
                if not u:
                    return plus(*total)
                u = (u-1)&m
        i,j = e[-1]
        def omit(*s):
            return value(m-sum(bits[k] for k in s),
                         tuple((a,b) for a,b in e if a not in s and b not in s))
        return plus(omit(i),omit(j),neg(omit(i,j)))

    for m in sat:
        assert not any(value(m,())), "bad saturated row"

    def slack(m,e):
        p = value(m,e)
        for arm in profile(m):
            if arm == (2,2):
                p = plus(p,minus)
            if arm == (1,1):
                p = plus(p,G)
        return p

    zeros = 0
    for m,e in cases:
        if m==ALL and not e:
            continue
        p = slack(m,e)
        sign(p,l,r)
        zeros += int(not any(p))
    s = times(X,slack(ALL^2048,()))
    d = times(X,(1,1),slack(ALL^2048^8,()))
    cost = times((3,),minus,(1,1),(1,1))
    for p in [plus(s,s,s,cost),plus(s,d,cost),plus(d,d,cost)]:
        sign(p,l,r)
    print(l,r,"zeros",zeros)
    value.cache_clear()


def compare(cases, path):
    # Full orbits of free masks, and the maps to their representatives.
    g = list(group())
    maps = {}
    for m in sorted(set(m for m,e in cases)):
        for p in g:
            b = sum(bits[p[i]] for i in V if m&bits[i])
            inv = tuple(p.index(j) for j in V)
            maps.setdefault(b,[]).append((m,inv))
    def canonical(m,edges):
        return min((b,tuple(sorted(bits[p[i]]+bits[p[j]] for i,j in edges)))
                   for b,p in maps[m])
    wanted = {canonical(m,e) for m,e in cases}
    assert len(wanted)==5195
    with open(path) as f:
        for row in f:
            m,*e = map(int,row.split())
            pairs = [tuple(i for i in V if bits[i]&u) for u in e]
            wanted.remove(canonical(m,pairs))
    assert not wanted, ("missing orbit", min(wanted))


def main():
    with open(sys.argv[1]) as f:
        keys,*pieces = json.load(f)
    assert keys == [[i,j] for i in (0,1,2,5,6,10) for j in (0,1,2,5,6,10) if i<j]
    assert len(pieces)==3
    z = cage()
    print("T",z)
    sat = set()
    n = 0
    for w in complete(graph()):
        n += 1
        for choice in product((0,1),repeat=8):
            sat.add(ALL-sum(bits[i] for i in set().union(*(e for i,e in zip(choice,w) if i))))
    assert n == 64
    cases = list(orbit_views())
    assert len(cases) == 5195, "incomplete cover"
    compare(cases,sys.argv[2])
    print(n,"completions,",len(cases),"views")
    for v,(l,r) in zip(pieces,((0,11),(11,12),(12,132))):
        verify(keys,v,l,r,cases,sat,z)
    print("audit passed")


if __name__ == "__main__":
    main()
