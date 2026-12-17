"""Counterexample probe. Reconnect two cages at one edge or two disjoint edges each."""
from collections import Counter
from itertools import combinations, permutations
from math import comb

# Cambie--Jooken, Theorem 3.1
CJ = [1,38,646,6498,43111,199120,658882,1583954,2777315,3537622,3238356,2097330,
      947518,300924,72142,14802,2660,380,38,2]
T = [1,30,390,2890,13515,41736,86610,120690,111225,66090,24948,6420,1370,240,30,2]
points = list(combinations(range(6),2))
lines = [t for t in combinations(range(15),3) if
         len(set().union(*(points[i] for i in t)))==6]
edges = [(i,j+15) for j,line in enumerate(lines) for i in line]


def margin(z,n):
    # Positive is a counterexample.
    u = [0]*(len(z)+len(T)-1)
    for i,a in enumerate(z):
        for j,b in enumerate(T):
            u[i+j] += (30*i-n*j)*a*b
    return u


def screen(p):
    n = len(p)-1
    return max(sum(c*comb(n-i,k-i) for i,c in enumerate(p[:k+1]))
               for k in range(n+1)) <= 0


def cuts():
    e = edges[0]
    yield e
    stabilizer = []
    for p in permutations(range(6)):
        d = [points.index(tuple(sorted((p[a],p[b])))) for a,b in points]
        q = d + [15+lines.index(tuple(sorted(d[i] for i in line))) for line in lines]
        if (q[e[0]],q[e[1]]) == e:
            stabilizer.append(q)
    for a,b in edges:
        if not set(e)&{a,b} and (a,b)==min((q[a],q[b]) for q in stabilizer):
            yield e+(a,b)


def half(t):
    adj = [set() for _ in range(30)]
    for i,j in edges:
        if (i,j) not in list(zip(t[::2],t[1::2])):
            adj[i].add(j)
            adj[j].add(i)
    dist = {}
    for i in t:
        reach = {i}
        for h in range(5):
            for j in reach:
                dist.setdefault((i,j),h)
            reach |= set().union(*(adj[j] for j in reach))
    # Condition on point shore. Record terminal occupations in t order.
    ban = [sum(1<<i for i in adj[j]) for j in range(15,30)]
    counts = Counter()
    for s in range(1<<15):
        free = sum(1<<(15+i) for i,q in enumerate(ban) if not s&q)
        f = [i for i in t if free>>i&1]
        other = free.bit_count()-len(f)
        for b in range(1<<len(f)):
            m = s | sum(1<<i for j,i in enumerate(f) if b>>j&1)
            state = sum(1<<k for k,i in enumerate(t) if m>>i&1)
            counts[state,m.bit_count(),other] += 1
    out = [Counter() for _ in range(1<<len(t))]
    for (state,k,h),v in counts.items():
        for i in range(h+1):
            out[state][k+i] += v*comb(h,i)
    return dist,out


def main():
    p = margin(CJ,38)
    assert screen(p) and sum(c*17**k for k,c in enumerate(p))>0
    print("CJ control passed at 17 and on [0,1]")
    reps = {t:half(t) for t in cuts()}
    for k in [2,4]:
        n = good = 0
        polys = set()
        for a,(d,f) in reps.items():
            for b,(e,g) in reps.items():
                if len(a)!=k or len(b)!=k or a>b:
                    continue
                for p in permutations(range(k)):
                    n += 1
                    # Four crossings use at least 8 edges since cuts are matchings.
                    if any(d.get((a[i],a[j]),5)+e.get((b[p[i]],b[p[j]]),5)<5
                           for i,j in combinations(range(k),2)):
                        continue
                    good += 1
                    z = [0]*61
                    for i,u in enumerate(f):
                        mask = sum(1<<p[h] for h in range(k) if i>>h&1)
                        for j,v in enumerate(g):
                            if mask&j:
                                continue
                            for x,c in u.items():
                                for y,r in v.items():
                                    z[x+y] += c*r
                    assert z[:3]==[1,60,1680]
                    polys.add(tuple(z))
        assert all(screen(margin(z,60)) for z in polys)
        print(k//2,"cuts per half,",n,"joins,",good,"pass girth,",len(polys),
              "polynomials, 0 reversals")


if __name__=="__main__":
    main()
