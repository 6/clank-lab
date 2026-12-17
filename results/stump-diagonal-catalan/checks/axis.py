"""Independent H3 weight verifier via icosahedral products. Python integers."""
from functools import cache
from itertools import product
from math import gcd
from pathlib import Path
from random import Random
import sys


# Pairs encode a+b*sqrt(5). Each triple below is twice an axis vector.
zero,one,phi,inv = (0,0),(2,0),(1,1),(-1,1)


def lines(v):
    for j in range(3):
        w = v[j:]+v[:j]
        for signs in product([1,-1],repeat=3):
            if any(x==zero and s<0 for x,s in zip(w,signs)):
                continue
            if next(s for x,s in zip(w,signs) if x!=zero)<0:
                continue
            yield tuple((i*s,k*s) for (i,k),s in zip(w,signs))


vertices = set(lines([zero,one,phi]))
faces = set(lines([one,one,one])) | set(lines([zero,phi,inv]))
mirrors = set(lines([one,zero,zero])) | set(lines([one,inv,phi]))
assert list(map(len,(vertices,faces,mirrors)))==[6,10,15]


def plus(x,y):
    return x[0]+y[0],x[1]+y[1]


def times(x,y):
    return x[0]*y[0]+5*x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def form(line,p):
    a,b,c = p
    return plus(times(line[0],(a,0)),
                plus(times(line[1],(b,c)),times(line[2],(b,-c))))


def polar(axes,x,y,z):
    # f(x+t y+s z) to first order in s.
    f,g = [(1,0)],[zero]
    for line in sorted(axes):
        u,v,w = (form(line,p) for p in (x,y,z))
        def step(h):
            return [plus(times(i,u),times(j,v)) for i,j in zip(h+[zero],[zero]+h)]
        g = [plus(i,times(j,w)) for i,j in zip(step(g),f+[zero])]
        f = step(f)
    return f,g[:-1]


def rationalize(cols):
    u,v = zip(*cols)
    i = next(i for i,p in enumerate(cols) if p!=zero)
    assert all(x*v[i]==y*u[i] for x,y in cols)
    return u if u[i] else v


def at(x,y):
    z = [k*(x[i-2]*y[i-1]-x[i-1]*y[i-2]) for i,k in enumerate([10,5,1])]
    def q(u,v):
        return sum(i*j*k for i,j,k in zip(u,v,[1,2,10])),0
    f,df = polar(vertices,x,y,z)
    g,dg = polar(faces,x,y,z)
    h,_ = polar(mirrors,x,y,z)
    return [[q(x,x),q(x,y),q(y,y)],f,g,df,dg,h]


rng = Random(129)
data = [at(*[[rng.randrange(-7,8) for _ in range(3)] for j in range(2)]) for _ in range(20)]
B,D = [],[]
for j,degree in enumerate([2,6,10,7,11,15]):
    for b,v in enumerate(zip(*(row[j] for row in data)),int(j in [3,4])):
        (B if j<3 else D).append((degree-b,b,rationalize(v)))


def multiply(u,v):
    return tuple(x*y for x,y in zip(u,v))


def independent(columns):
    pivots = {}
    for f in columns:
        v = list(f)
        for i,r in pivots.items():
            if v[i]:
                v = [x*r[i]-y*v[i] for x,y in zip(v,r)]
                g = gcd(*v) or 1
                v = [x//g for x in v]
        if any(v):
            pivots[next(i for i,c in enumerate(v) if c)] = v
            yield f


def dimension(a,b):
    # Clebsch-Gordan for the rotation group, with Molien numerator
    # 1+t^15 and denominator (1-t^2)(1-t^6)(1-t^10).
    def harmonic(l):
        return sum(1 for k in (0,15) for j in range((l-k)//10+1)
                   if (l-k-10*j)%6==0)
    return sum(harmonic(l) for i in range(a,-1,-2) for j in range(b,-1,-2)
               for l in range(abs(i-j),i+j+1))


@cache
def basis(a,b):
    if a==b==0:
        return [(1,)*len(data)]
    rows = list(independent(multiply(f,g) for i,j,f in (D if (a+b)%2 else B)
                            if i<=a and j<=b for g in basis(a-i,b-j)))
    assert len(rows)==dimension(a,b),(a,b,len(rows),dimension(a,b))
    return rows


def pairs(a,b):
    for i in range(a+1):
        for j in range(b+1):
            if (i+j)%2 and dimension(i,j) and dimension(a-i,b-j):
                for f in basis(i,j):
                    for g in basis(a-i,b-j):
                        yield multiply(f,g)


def denominator(a,b):
    # To avoid assuming algebra generation, span each positive
    # invariant space completely before using it as a multiplier.
    small = list(independent(multiply(f,g) for i in range(a+1) for j in range(b+1)
                             if i+j and (i+j)%2==0 for f in pairs(a-i,b-j)
                             for g in basis(i,j)))
    return small


def ranks(a,b):
    small = denominator(a,b)
    big = list(independent(small+list(pairs(a,b))))
    return len(small),len(big)


def check(path):
    lines = Path(path).read_text().splitlines()
    weights = {}
    for line in lines[:-1]:
        a,b,lo,hi,k = map(int,line.split())
        if not 0<=b<=a<=30 or a+b>30 or (a+b)%2:
            raise ValueError('invalid degrees')
        if ranks(a,b)!=(lo,hi) or k!=hi-lo:
            raise ValueError(f'bad ranks at {a},{b}')
        for i in range(b,a+1):
            key = a+b-i,i
            weights[key] = max(weights.get(key,0),k)
    n = sum(weights.values())
    if n<=143 or lines[-1]!=f'H3, m=2, lower bound {n} Catalan 143':
        raise ValueError('weight sum')
    print('Axes: covered',len(weights),'weights, at least',n,'dimensions')




def highest(i,j,k):
    # Polar families indexed by their GL2 symmetric power.
    # Rationalize only after taking the full transvectant.
    from math import comb, factorial
    def family(n):
        return [row[{5:3,9:4,15:5}[n]] for row in data]
    def coefficient(f,g):
        v = zero
        for s in range(k+1):
            c = (-1)**s * comb(k,s) * factorial(i)//comb(i,s) * factorial(j)//comb(j,k-s)
            p,q = times(f[s],g[k-s])
            v = plus(v,(c*p,c*q))
        return v
    return rationalize([coefficient(f,g) for f,g in zip(family(i),family(j))])


def strings():
    total = 0
    for i,j,k in [(5,5,0),(5,5,2),(5,5,4),(5,9,0),(5,9,1),
                  (5,15,0),(5,15,1),(9,15,0),(15,15,0)]:
        b = k + int(i!=15) + int(j!=15)
        a = b+i+j-2*k
        v = highest(i,j,k)
        den = denominator(a,b)
        assert len(list(independent(den+[v])))==len(den)+1,(i,j,k)
        total += a-b+1
    assert total==145
    print("Highest vectors: nine independent strings of total length",total)


if __name__=='__main__':
    check(sys.argv[1])
    strings()
