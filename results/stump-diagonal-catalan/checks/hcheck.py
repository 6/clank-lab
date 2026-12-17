"""An independent H3 lower bound by Reynolds sums."""
from functools import cache
from math import gcd
from random import Random

# Integers of Q(phi), phi^2 = phi+1. Pairs in the basis (1,phi).
def mul(x,y):
    a,b = x
    c,d = y
    return a*c+b*d, a*d+b*c+b*d


def sub(x,y):
    return x[0]-y[0],x[1]-y[1]


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def total(seq):
    a,b = 0,0
    for x,y in seq:
        a,b = a+x,b+y
    return a,b


def half(x):
    a,b = x
    assert a%2==b%2==0
    return a//2,b//2


O,U = (0,0),(1,0)
I = tuple(tuple((2*int(i==j),0) for j in range(3)) for i in range(3))
roots = ((I[0]),(I[1]),((0,-1),(-1,0),(-1,1)))
# Store twice the matrix, so a reflection is 2I - root * root^t.
generators = []
for r in roots:
    assert total(mul(x,x) for x in r)==(4,0)
    generators.append(tuple(tuple(sub(I[i][j],mul(r[i],r[j]))
                                  for j in range(3)) for i in range(3)))


def compose(A,B):
    return tuple(tuple(half(total(mul(x,y) for x,y in zip(row,col)))
                       for col in zip(*B)) for row in A)


W = {I:1}
queue = [I]
for A in queue:
    for B in generators:
        C = compose(A,B)
        if C in W:
            assert W[C]==-W[A]
        else:
            W[C] = -W[A]
            queue.append(C)
            assert len(W)<=120
assert len(W)==120 and W[tuple(tuple(sub(O,x) for x in row) for row in I)]==-1
rot = [A for A in W if W[A]==1]
assert len(rot)==60


@cache
def sym(t,n):
    # rotation characteristic polynomial X^3 - t X^2 + t X - 1
    if n<=0:
        return U if n==0 else O
    return add(mul(t,sub(sym(t,n-1),sym(t,n-2))),sym(t,n-3))


traces = [half(total(A[i][i] for i in range(3))) for A in rot]


@cache
def dim(a,b):
    # Every rotation invariant has character det^(a+b) on W.
    x,y = total(mul(sym(t,a),sym(t,b)) for t in traces)
    assert x>=0 and x%60==y==0
    return x//60


assert [dim(a,0) for a in range(0,11,2)]==[1,1,1,2,2,3]


def insert(rows,v):
    # Fraction-free elimination in the real quadratic field.
    for j,c in enumerate(v):
        if c==O:
            continue
        if j not in rows:
            rows[j] = v
            return 1
        w = rows[j]
        v = [sub(mul(w[j],x),mul(c,y)) for x,y in zip(v,w)]
        d = gcd(*(k for x in v for k in x)) or 1
        v = [(p//d,q//d) for p,q in v]
        return insert(rows,v)
    return 0


rng = Random(45)


def seed():
    return [rng.randrange(-9,10) for _ in range(3)]


points = [(seed(),seed()) for _ in range(24)]


def powers(n):
    u = seed()
    cols = []
    for A in rot:
        coeff = [total((k*a,k*b) for k,(a,b) in zip(u,col)) for col in zip(*A)]
        cols.append(coeff)
    def apply(x):
        out = []
        for col in cols:
            t = total((k*a,k*b) for k,(a,b) in zip(x,col))
            z = U
            for _ in range(n):
                z = mul(z,t)
            out.append(z)
        return out
    return apply


@cache
def basis(a,b):
    # A sampled orbit sum is included only when its values prove
    # independence. Stop only upon reaching the exact trace dimension.
    rows = {}
    basis_vectors = []
    for _ in range(64):
        if len(rows)==dim(a,b):
            return basis_vectors
        f,g = powers(a),powers(b)
        v = [total(mul(i,j) for i,j in zip(f(x),g(y))) for x,y in points]
        if insert(rows,v):
            basis_vectors.append(v)
    raise ValueError(('uncertified basis',a,b,dim(a,b),len(rows)))


@cache
def pairs(a,b):
    out = []
    for i in range(a+1):
        for j in range(b+1):
            if (i+j)%2 and (i,j)<=(a-i,b-j) and dim(i,j) and dim(a-i,b-j):
                for f in basis(i,j):
                    for g in basis(a-i,b-j):
                        out.append(list(map(mul,f,g)))
    return out


def lower(a,b):
    rows = {}
    for i in range(a+1):
        for j in range(b+1):
            if i+j and (i+j)%2==0 and dim(i,j):
                for v in pairs(a-i,b-j):
                    for h in basis(i,j):
                        insert(rows,list(map(mul,v,h)))
    r = len(rows)
    for v in pairs(a,b):
        insert(rows,v)
    print(a,b,r,len(rows),len(rows)-r,flush=True)
    return len(rows)-r


# SL2 weight multiplicities are symmetric and nondecreasing to the middle.
answer = 0
for d,tests in [(14,[2,4,6]),(18,[2,3]),(22,[1,2]),(26,[1]),(30,[0])]:
    previous = 0
    for b in tests:
        h = lower(d-b,b)
        assert h>=previous
        answer += (h-previous)*(d-2*b+1)
        previous = h
print('H3, m=2, lower bound',answer,'Catalan',22*26*30//120)
assert answer>143
