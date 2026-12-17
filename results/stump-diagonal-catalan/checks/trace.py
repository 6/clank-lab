"""Verify a lower-bound certificate by characters."""
from functools import cache
from pathlib import Path
import sys


# Represent Eisenstein integers by their coefficients in 1,z.
class E(tuple):
    def __new__(cls, a, b=0):
        return tuple.__new__(cls, (a,b))

    def __add__(self, x):
        return E(self[0]+x[0], self[1]+x[1])

    def __neg__(self):
        return E(-self[0], -self[1])

    def __mul__(self, x):
        a,b = self
        c,d = x
        return E(a*c-b*d, a*d+b*c-b*d)

    def bar(self):
        a,b = self
        return E(a-b,-b)


o, u, z = E(0), E(1), E(0,1)
S, T = (z,u,o,u), (u,o,-z,z)
I = (u,o,o,u)


def compose(g,h):
    a,b,c,d = g
    e,f,k,l = h
    return (a*e+b*k,a*f+b*l,c*e+d*k,c*f+d*l)


def det(g):
    a,b,c,d = g
    return a*d+ -(b*c)


def tr(g):
    return g[0]+g[3]


def require(test,msg):
    if not test:
        raise ValueError(msg)


W = {I}
queue = [I]
for g in queue:
    for r in (S,T):
        h = compose(g,r)
        if h not in W:
            W.add(h)
            queue.append(h)
            require(len(W)<=24, 'too large')
require(len(W)==24, 'group order')
for r in (S,T):
    require(det(r)==z and tr(r)==u+z, 'reflection')
require(compose(S,T)!=compose(T,S), 'reducible possibility')
# Finite implies semisimple. A reducible group here would be abelian.
require(all(det(g)*det(g).bar()==u for g in W), 'nonunit determinant')


@cache
def sym(g,n):
    if n==0:
        return u
    if n==1:
        return tr(g)
    return tr(g)*sym(g,n-1)+ -(det(g)*sym(g,n-2))


@cache
def mult(a,b,chi):
    s = o
    for g in W:
        term = sym(g,a).bar()*sym(g,b)
        s = s + (det(g).bar()*term if chi else term)
    require(s[1]==0 and s[0]%len(W)==0 and s[0]>=0,'character inner product')
    return s[0]//len(W)


# Shephard-Todd-Chevalley gives two polynomial generator degrees.
# The initial Hilbert coefficients force 4 and 6.
require([mult(i,0,False) for i in range(7)]==[1,0,0,0,1,0,1], 'degrees')
pairs = [tuple(map(int,s.split())) for s in Path(sys.argv[1]).read_text().splitlines()]
catalan = (4+6)*(6+6)//(4*6)
require(len(set(pairs))==len(pairs) and len(pairs)>catalan, 'insufficient distinct bidegrees')
for a,b in pairs:
    require(0<=a<=8 and 0<=b<=8,'outside certificate window')
    require(mult(a,b,True)==1, f'wrong determinant multiplicity at {(a,b)}')
    # Reynolds averaging the coefficient of each homogeneous invariant
    # exhausts (I intersect D) in this bidegree if there is anything there.
    for i in range(a+1):
        for j in range(b+1):
            if i+j:
                require(mult(i,j,False)*mult(a-i,b-j,True)==0,
                        f'possible invariant multiple at {(a,b)} via {(i,j)}')
print('Trace: order 24, degrees 4 6, at least',len(pairs),'determinants, Catalan',catalan)


# Upper bound: exhibit enough independent elements of B_+ D in all
# bidegrees of the ordinary coinvariant rectangle. Products of orbit
# sums evaluated at fixed integer points give an exact rank lower bound.
from random import Random
random = Random(71)
points = [[E(random.randrange(-9,10)) for _ in range(4)] for _ in range(12)]


def powers(x):
    out = [u]
    for _ in range(8):
        out.append(out[-1]*x)
    return out


def orbit():
    h,k,l,m = (E(random.randrange(-6,7)) for _ in range(4))
    for g in W:
        a,b,c,d = g
        v = det(g).bar()
        # The first vector transforms by g^{-T}, the second by g.
        r,s = v*(d*h+ -(c*k)),v*(a*k+ -(b*h))
        t,w = a*l+b*m,c*l+d*m
        yield v, [(powers(r*x+s*y),powers(t*p+w*q)) for x,y,p,q in points]


samples = [list(orbit()) for _ in range(9)]


@cache
def column(a,b,chi,h):
    return [sum(((v if chi else u)*data[j][0][a]*data[j][1][b]
                 for v,data in samples[h]),o) for j in range(len(points))]


def extend(rows,col):
    for j in range(len(col)):
        c = col[j]
        if c==o:
            continue
        if j not in rows:
            rows[j] = col
            return
        w = rows[j]
        col = [w[j]*x + -(c*y) for x,y in zip(col,w)]


# Regression: a duplicate with a nonzero trailing entry reduces to zero.
test = {}
extend(test,[u,z])
extend(test,[u,z])
require(len(test)==1,'duplicate erroneously increased rank')
extend(test,[z,z*z])
require(len(test)==1,'scalar multiple erroneously increased rank')
extend(test,[u,u])
require(len(test)==2,'missed independent column')
print('Reynolds regression: duplicate and scalar multiple rejected')


def enough(a,b):
    target = mult(a,b,True)-int((a,b) in pairs)
    if not target:
        return True
    rows = {}
    for i in range(a+1):
        for j in range(b+1):
            if not i+j:
                continue
            r,t = mult(i,j,False),mult(a-i,b-j,True)
            if not r or not t:
                continue
            for h in range(r+1):
                for k in range(t+1):
                    extend(rows,[x*y for x,y in zip(column(i,j,False,h),
                                                   column(a-i,b-j,True,k))])
                    if len(rows)==target:
                        return True
    return False


for a in range(9):
    for b in range(9):
        require(enough(a,b),f'insufficient denominator at {(a,b)}')
print('Reynolds: all 81 bidegrees bounded, G4 exact dimension 6')
