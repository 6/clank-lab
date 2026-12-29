"""Check the ray list against Checked in Audit.lean using exact integer arithmetic."""
import sys
from math import gcd, isqrt

H = 30000
ORDERS = ((0,1), (1,0), (0,2), (2,0), (1,2), (2,1))


def cube(x):
    """Greatest nonnegative b with b^3 <= x."""
    b = 0
    for i in reversed(range((x.bit_length()+2)//3)):
        if (b+(1 << i))**3 <= x:
            b += 1 << i
    assert b**3 <= x < (b+1)**3
    return b


def segment(b, a, d):
    """Representatives of a mod d between -b and b, inclusive."""
    return range(a-d*((a+b)//d), b+1, d)


def moments(c, d, n, mass, dual):
    """Yield (y,P,Q) covering every InBox vector, possibly with extras."""
    D = 3*(n-1)**2*mass
    K = n+7
    W = cube(K*K*D)//(n-5)
    B = cube(4*K*D)//(n-5)
    Y = cube((K*K+14*K+12)*D)//((n-6)*(n-1))
    assert ((n-6)*(n-1)*(Y+1))**3 > (K*K+14*K+12)*D
    assert ((n-5)*(W+1))**3 > K*K*D
    assert ((n-5)*(B+1))**3 > 4*K*D
    for P in segment(B,0,1 if dual else d):
        for Q in segment(B,-c*P,d):
            if P or Q:
                yield 0,P,Q
    # Right: coordinates of (P,Q,R) divided by y modulo d.
    # Dual: c P + Q = c(n-c)y mod d. Eliminate the missing moment.
    roots = c,pow(c,-1,d),pow(1-c,-1,d)
    coeff = c,1,0
    if dual:
        equations = []
        for i,j in ORDERS:
            k = 3-i-j
            inv = pow(coeff[j]-coeff[k],-1,d)
            equations.append((i,j,inv*(c*(n-c)-coeff[k]*(n-1)),inv*(coeff[k]-coeff[i])))
    for y in range(-Y,Y+1):
        if not y:
            continue
        S = (n-6)*(n-1)*abs(y)
        a = min(W,(isqrt(3*D//S)+5*W)//n)
        b = min(W,(9*K*D//(S*S)+5*W)//n)
        aa,bb = n*(a+1)-5*W,n*(b+1)-5*W
        assert W <= a or (0 <= aa and aa*aa*S > 3*D)
        assert W <= b or (0 <= bb and bb*S*S > 9*K*D)
        total = (n-1)*y
        if dual:
            for i,j,A,B in equations:
                for u in range(-a,a+1):
                    for v in segment(b,A*y+B*u,d):
                        w = total-u-v
                        if abs(w) <= W:
                            z = [w,w,w]
                            z[i],z[j] = u,v
                            yield y,z[0],z[1]
        else:
            for i,j in ORDERS:
                for u in segment(a,roots[i]*y,d):
                    for v in segment(b,roots[j]*y,d):
                        w = total-u-v
                        if abs(w) <= W:
                            z = [w,w,w]
                            z[i],z[j] = u,v
                            yield y,z[0],z[1]


def bezout(a,b):
    u,v,x,y = 1,0,0,1
    while b:
        q,r = divmod(a,b)
        a,b,u,v,x,y = b,r,x,y,u-q*x,v-q*y
    return (a,u,v) if a >= 0 else (-a,-u,-v)


def witness(F):
    """Any admissible residue must give this value on a Bezout vector."""
    a,b,c = F
    d,x,y = bezout(a,b)
    g,u,v = bezout(d,c)
    assert g == 1 and u*x*a+u*y*b+v*c == 1
    return u*x,u*y,v


def exclude(r,j,n,g):
    bound = 4 if g == 1 else 1
    assert j > bound**2
    roots = r,pow(r,-1,j),pow(1-r,-1,j)
    for y in range(-bound,bound+1):
        if not y:
            continue
        for k in range(-(bound//abs(y)),bound//abs(y)+1):
            if not k:
                continue
            for i,l,m,h,t in ((1,2,y,y,k*j+y*y), (0,2,y,0,k*j-y*y), (0,1,0,0,k*j+y*y)):
                # (moment[i]-m)*(moment[l]-h) = t, t nonzero.
                radius = isqrt(abs(t))
                for a,b,s,z in ((i,l,m,h),(l,i,h,m)):
                    for x in segment(radius,roots[a]*y-s,j):
                        if x and t%x == 0 and (t//x+z-roots[b]*y)%j == 0:
                            assert g == 3, ('mark',r,j,y,k)
                            w = (n-1)*y-(x+s)-(t//x+z)
                            M = [w,w,w]
                            M[a],M[b] = x+s,t//x+z
                            P,Q,R = M
                            I = (Q-y)*(R-y)-y*y
                            J = (P-y)*R+y*y
                            K = P*Q-y*y
                            assert (I*J+J*K+K*I)%(3*j*j), ('three',r,j,n,M)


def partner(r,d):
    s = pow(r-1,-1,d)%d+1
    assert 1 <= s <= d and ((s-1)*(r-1)-1)%d == 0
    return s


def cell(f,d,t,rays):
    n = max(t,5-t)
    assert 70 <= n <= H
    c = f if n == t else partner(f,d)
    b = (c-1)*(n-c-1)
    a,rem = divmod(1+b*c,d)
    assert rem == 0

    def A(x,y,z):
        return a*y+b*z, c*y+d*z, x+(n-c)*z

    def T(x,y,z):
        return z, a*x+c*y, b*x+d*y+(n-c)*z

    q = 41*(n+165)//100
    for y,P,Q in moments(c,d,n,d*q,True):
        v,m = divmod(Q+c*P-c*(n-c)*y,d)
        assert m == 0
        x1,y1,z1 = T(y,v,P)
        x2,y2,z2 = T(x1,y1,z1)
        e = y*(y1*z2-y2*z1)-v*(x1*z2-x2*z1)+P*(x1*y2-x2*y1)
        assert abs(e) > q, ('dual',c,d,n,y,P,Q)
    limit = (900 if n < 200 else 500 if n < 1000 else 300 if n < 10000 else 230)*n//100
    cap = max(H+n-5, limit)
    seen = set()
    for y,P,Q in moments(c,d,n,d*d*cap,False):
        x,h = divmod(Q+b*y,d)
        z,k = divmod(P-c*y,d)
        assert h == k == 0
        X,Y,Z = A(x,y,z)
        I,J,K = y*Z-z*Y,z*X-x*Z,x*Y-y*X
        U,V,W = A(X,Y,Z)
        e = abs(I*U+J*V+K*W)
        if not 0 < e <= cap:
            continue
        g = gcd(I,J,K)
        assert g > 0
        F = I//g,J//g,K//g
        assert (I,J,K) == tuple(g*x for x in F)
        u,v,w = witness(F)
        j,rem = divmod(e,g*g)
        if rem or g not in (1,3):
            continue
        p,q,r = T(*F)
        r = (p*u+q*v+r*w-1)%j+1
        if (r,j,g) in seen:
            continue
        seen.add((r,j,g))
        if g == 1 and j <= H+n-5:
            s = r if n == t else partner(r,j)
            assert (s,j) in rays, ('missing',f,d,t,s,j)
        if e <= limit:
            exclude(r,j,n,g)
    assert (c,d,1) in seen


def verify(path):
    with open(path) as stream:
        rays = {tuple(map(int,line.split())) for line in stream}
    assert (104,141) in rays
    count = 0
    for c,d in sorted(rays):
        assert 1 <= c <= d
        base = c+1-pow(c*(c-1),-1,d)
        for t in segment(H,base,d):
            if t >= 5-H:
                cell(c,d,t,rays)
                count += 1
    print('Checked',len(rays),'rays,',count,'cells')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    verify(sys.argv[1])
