"""Check a finite closed set of rays without importing the search.

Each input pair fixes the allowed trace modulo its step. Check every trace
in the interval separately. No use of a spanning tree or a class identifier.
"""
from math import gcd, isqrt
from sys import argv

H = 30000


def cubeceil(x):
    lo, hi = 0, 1
    while hi**3 < x:
        hi *= 2
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**3 >= x:
            hi = mid
        else:
            lo = mid
    return hi


def coset(r, d, b):
    return range(-b+(b+r)%d, b+1, d)


def action(c, d, n):
    b = (c-1)*(n-c-1)
    a, rem = divmod(1+b*c,d)
    assert not rem

    def a_col(v):
        x,y,z = v
        return a*y+b*z, c*y+d*z, x+(n-c)*z

    def a_row(v):
        x,y,z = v
        return z, a*x+c*y, b*x+d*y+(n-c)*z
    return a_col, a_row


def det(u, v, w):
    a,b,c = u
    d,e,f = v
    g,h,i = w
    return a*(e*i-f*h)-d*(b*i-c*h)+g*(b*f-c*e)


def residue(F, row, j):
    """Recover the eigenvalue by splitting j among invertible entries."""
    rest = j
    ans = 0
    P = row(F)
    for x,y in zip(F,P):
        m = rest
        while gcd(m,x) > 1:
            m //= gcd(m,x)
        rest //= m
        ans += (j//m)*y*pow(x*(j//m),-1,m)
    r = ans%j or j
    assert rest == 1 and all((r*x-y)%j == 0 for x,y in zip(F,P))
    return r


def dual(c, d, n, disc, row):
    """Use signed linear coefficient, then the constant term in its coset."""
    mass = d*(41*(n+165)//100)
    den = (n+3)*disc
    num = (n+5)**3*mass
    z = 0
    while z**3*den <= num:
        lim = cubeceil((n**3*(16*(n+3)*mass if not z else num)//
                        (disc if not z else den))+1)
        for b in range(-lim if z else 0,lim+1):
            for a in coset(-c*b+c*(n-c)*z,d,lim):
                if not (z or b or a):
                    continue
                v = z, (a+c*b-c*(n-c)*z)//d, b
                w = row(v)
                q = abs(det(v,w,row(w)))
                assert 100*q > 41*(n+165), ('transpose',c,d,n,v,q)
        z += 1


def right(c, d, n, disc, limit):
    """Enumerate with the two smallest *absolute moments*, ignoring their signs."""
    # When y=0 the largest weight is exactly half the sum.
    bound = cubeceil(16*(n+3)*limit*n**3//(disc*d)+1)
    for x in range(bound+1):
        for z in range(-bound if x else 1,bound+1):
            yield x,0,z
    mass = d*d*limit
    Y = cubeceil((n+5)**3*mass//((n+3)*disc)+1)
    err = 2*Y
    for y in range(1,Y+1):
        # With the largest weight at least y/3, bound the next two.
        bc = 3*n*n*mass//(disc*y)
        low = min(n*Y,isqrt(bc)+err)
        mid = min(n*Y,9*n*(n+3)*mass//(disc*y*y)+err)
        roots = (c*y,pow(c,-1,d)*y,pow(1-c,-1,d)*y)
        for i,ri in enumerate(roots):
            for u in coset(ri,d,low):
                for j,rj in enumerate(roots):
                    if i == j:
                        continue
                    for v in coset(rj,d,mid):
                        w = (n-1)*y-u-v
                        if abs(u) <= abs(v) <= abs(w):
                            a = [w]*3
                            a[i],a[j] = u,v
                            yield (a[1]-(c*c-c*n+n-1)*y)//d,y,(a[0]-c*y)//d


def exclude(r, j, g, n):
    """Search both signs of y implicitly and both signs of k explicitly."""
    step = 4//g
    assert j > step*step
    for y in range(1,step+1):
        # Store two factors as moment index, constant subtracted in units of y.
        roots = (r,pow(r,-1,j),pow(1-r,-1,j))
        for a,b,i,l,s in [(1,2,1,1,1),(0,2,1,0,-1),(0,1,0,0,1)]:
            u,v = y*(roots[a]-i),y*(roots[b]-l)
            # The smaller factor lies in one of two known cosets.
            radius = isqrt((step//y)*j+y*y)
            for x in coset(u,j,radius):
                for k in range(-(step//y),step//y+1):
                    t = k*j+s*y*y
                    if not k or not x or t%x or (t//x-v)%j:
                        continue
                    check_mark(g,j,n,y,a,b,x+i*y,t//x+l*y)
            for z in coset(v,j,radius):
                for k in range(-(step//y),step//y+1):
                    t = k*j+s*y*y
                    if not k or not z or t%z or (t//z-u)%j:
                        continue
                    check_mark(g,j,n,y,a,b,t//z+i*y,z+l*y)


def check_mark(g,j,n,y,a,b,u,v):
    assert g == 3, ('marked',j,n,y,a,b,u,v)
    p = [(n-1)*y-u-v]*3
    p[a],p[b] = u,v
    P,Q,R = p
    # y=1. Evaluate the reverse determinant in standard form.
    assert y == 1
    r = P%j or j
    act,_ = action(r,j,n)
    w = (Q-(r*r-r*n+n-1))//j,y,(P-r)//j
    assert det(w,act(w),act(act(w)))%3


def check_case(initial, d, t, rays):
    n = max(t,5-t)
    assert 70 <= n <= H
    c = initial if t == n else (1+pow(initial-1,-1,d))%d or d
    col,row = action(c,d,n)
    disc = n**4-10*n**3+31*n**2-30*n-23
    dual(c,d,n,disc,row)
    limit = n*(900 if n<200 else 500 if n<1000 else 300 if n<10000 else 230)//100
    cap = max(H+n-5,limit)
    seen = set()
    for v in right(c,d,n,disc,cap):
        w = col(v)
        e = abs(det(v,w,col(w)))
        if e > cap:
            continue
        x,y,z = v
        X,Y,Z = w
        F = (y*Z-z*Y,z*X-x*Z,x*Y-y*X)
        g = gcd(*F)
        if g not in (1,3):
            continue
        assert e > 0 and e%(g*g) == 0
        j = e//(g*g)
        r = residue(tuple(z//g for z in F),row,j)
        if t != n:
            r = (1+pow(r-1,-1,j))%j or j
        if (r,j,g) in seen:
            continue
        seen.add((r,j,g))
        if g == 1 and j <= H+n-5:
            assert (r,j) in rays, ('gap',initial,d,t,r,j)
        if e <= limit:
            exclude(r,j,g,t)
    assert (initial,d,1) in seen


def verify(name):
    with open(name) as stream:
        rays = {tuple(map(int,line.split())) for line in stream}
    assert (104,141) in rays
    total = 0
    for c,d in sorted(rays):
        assert 1 <= c <= d <= 2*H-5
        base = c+1-pow(c*(c-1),-1,d)
        for t in range(5-H+(base-5+H)%d,H+1,d):
            check_case(c,d,t,rays)
            total += 1
    print(len(rays),'rays cover',total,'bounded triples')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    verify(argv[1])
