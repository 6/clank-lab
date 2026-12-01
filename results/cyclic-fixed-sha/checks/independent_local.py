"""Independent finite-group check, E=11a1: y^2+y=x^3-x^2-10x-20, p=3, a=2.
Written without reference to the builder's checker. Different model (v^2=u^3-4u^2-160u-1264
via u=4x, v=4(2y+1)... see below), different point count (Euler criterion), and the
Sylow-3 structure obtained from kernel sizes |S[3^j]| and image sizes |9S|, from randomly
sampled points (without the supplied point witnesses). Usage: independent_local.py [--witness523]"""
import sys, random
from math import isqrt
# 16(2y+1)^2 = 16(4x^3-4x^2-40x-79). With u=4x, v=4(2y+1): v^2=u^3-4u^2-160u-1264.
A2, A4, A6 = -4, -160, -1264
def isprime(n): return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def curve_ok(q,P):
    if P is None: return True
    u,v=P; return (v*v-(u**3+A2*u*u+A4*u+A6))%q==0
def add(q,P,Q):
    if P is None: return Q
    if Q is None: return P
    (u1,v1),(u2,v2)=P,Q
    if u1==u2:
        if (v1+v2)%q==0: return None
        l=(3*u1*u1+2*A2*u1+A4)*pow(2*v1,-1,q)%q
    else: l=(v2-v1)*pow(u2-u1,-1,q)%q
    u3=(l*l-A2-u1-u2)%q
    return (u3,(l*(u1-u3)-v1)%q)
def mul(q,k,P):
    R=None
    while k:
        if k&1: R=add(q,R,P)
        P=add(q,P,P); k>>=1
    return R
def count(q):
    # affine solutions of v^2=f(u) over F_q via quadratic character; +1 for infinity
    n=1
    for u in range(q):
        f=(u**3+A2*u*u+A4*u+A6)%q
        n+= 1 if f==0 else (2 if pow(f,(q-1)//2,q)==1 else 0)
    return n
def disc_ok(q):  # nonsingular: disc of cubic nonzero mod q
    a,b,c=A2,A4,A6
    D=a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    return D%q!=0
def sylow3(q,N,rng):
    k=0; m=N
    while m%3==0: m//=3; k+=1
    S={None}; gens=[]
    while len(S)<3**k:
        while True:
            u=rng.randrange(q); f=(u**3+A2*u*u+A4*u+A6)%q
            if f and pow(f,(q-1)//2,q)==1: break
        # sqrt via Tonelli-lite: q%4 may be 1; brute Cipolla avoided: find v by search of small q? use Tonelli
        v=sqrt_mod(f,q); P=mul(q,m,(u,v))
        if P in S: continue
        gens.append(P); T=set(S); c=P
        while c is not None:
            T|={add(q,s,c) for s in S}; c=add(q,c,P)
        S=T
    return k,S
def sqrt_mod(a,p):
    if p%4==3: return pow(a,(p+1)//4,p)
    s,e=p-1,0
    while s%2==0: s//=2; e+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    M,c,t,R=e,pow(z,s,p),pow(a,s,p),pow(a,(s+1)//2,p)
    while t!=1:
        i,t2=0,t
        while t2!=1: t2=t2*t2%p; i+=1
        b=pow(c,1<<(M-i-1),p); M,c,t,R=i,b*b%p,t*b*b%p,R*b%p
    return R
def invariants(q,S,k):
    # |S[3^j]| = 3^(sum_i min(j,e_i)); recover partition e from kernel sizes
    ker=[sum(1 for P in S if mul(q,3**j,P) is None) for j in range(k+1)]
    lg=[0]*(k+1)
    for j in range(k+1):
        x=ker[j]; c=0
        while x>1: x//=3; c+=1
        lg[j]=c
    cnt=[lg[j]-lg[j-1] for j in range(1,k+1)]  # cnt[j-1]=#{e_i>=j}
    parts=[]
    for j in range(k,0,-1):
        n_ge=cnt[j-1]; n_gt=cnt[j] if j<k else 0
        parts+= [j]*(n_ge-n_gt)
    # cross-check via image: |9S| = 3^(sum max(e-2,0)) so |S/9S|=|S|/|9S|
    img={mul(q,9,P) for P in S}
    return parts, len(S)//len(img)
def main():
    rng=random.Random(20260101)
    cases=[(523,(2,1),540),(613,(2,),630),(62497,(2,2),62370)]
    ok=True
    for q,exp,N in cases:
        assert isprime(q) and q%9==1 and disc_ok(q)
        n=count(q); assert n==N,(q,n)
        k,S=sylow3(q,n,rng); parts,quo=invariants(q,S,k)
        qexp=tuple(min(2,e) for e in parts); qsize=3**sum(qexp)
        good=tuple(parts)==exp and quo==qsize
        ok&=good
        print(f"q={q} #E={n} Sylow3 invariant exps={tuple(parts)} |S/9S|={quo} E/9E=" + " x ".join(f"C{3**e}" for e in qexp)+f" match={good}")
    # a_3: #E(F_3) via same method (curve nonsingular mod 3 for 11a1; use original model)
    c3=1+sum(1 for x in range(3) for y in range(3) if (y*y+y-(x**3-x*x-10*x-20))%3==0)
    print("#E(F_3)=",c3,"a_3=",3+1-c3)
    if "--witness523" in sys.argv:
        q=523
        # map the original x,y -> u=4x, v=4(2y+1); reconstruct the SAME witnesses from the stated coordinates
        W=lambda x,y:(4*x%q,4*(2*y+1)%q)
        P,Q=W(50,61),W(23,71)
        assert curve_ok(q,P) and curve_ok(q,Q)
        def gen(*pts):
            S={None}
            for X in pts:
                c=None; cyc=set()
                while True:
                    cyc.add(c); c=add(q,c,X)
                    if c is None: break
                S={add(q,s,t) for s in S for t in cyc}
            return S
        ordr=lambda X:next(n for n in range(1,10**4) if mul(q,n,X) is None)
        print("orders:",ordr(P),ordr(Q),"<P,Q> size",len(gen(P,Q)))
        D=mul(q,3,P); print("dependent witness 3P=",D,"order",ordr(D),"<P,3P> size",len(gen(P,D)),"expected 27")
        print("3P in <P>:",True,"-> <P,3P>=<P> cyclic of order 9, not C9xC3")
        return 1 if len(gen(P,D))!=27 else 0
    return 0 if ok else 1
sys.exit(main())
