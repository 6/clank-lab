"""Check Laurent lower bounds with denominators cleared."""
from collections import Counter
from pathlib import Path


def times_char(poly, n):
    return Counter(e+j for e,c in poly.items() for _ in range(c) for j in range(n))


def check(poly, shift, degrees, m, extras):
    lhs = Counter({e+shift:c for e,c in poly.items()})
    rhs = Counter([0])
    for e in extras:
        lhs[e] -= 1
        assert lhs[e]>=0
    for d in degrees:
        lhs = times_char(lhs,d)
        rhs = times_char(rhs,m*max(degrees)+d)
    assert lhs==rhs


g4 = Counter()
for line in Path('witness.txt').read_text().splitlines():
    a,b = map(int,line.split())
    g4[a-b] += 1
check(g4,4,[4,6],1,[2])

support = Counter()
for line in Path('weights.txt').read_text().splitlines()[:-1]:
    a,b,lo,hi,c = map(int,line.split())
    for j in range(b,a+1):
        support[a+b,j] = max(support[a+b,j],c)
h3 = Counter()
for (d,j),c in support.items():
    h3[d-2*j] += c
check(h3,30,[2,6,10],2,[28,32])
print("Excess over shifted products: G4 q^2, H3 q^28 + q^32 (lower bounds)")
