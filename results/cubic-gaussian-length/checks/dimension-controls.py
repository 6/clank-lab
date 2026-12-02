# Symbolic and finite-field dimension checks. Requires SymPy and NumPy.
# Independent dimension controls: (14) identity, cutoff K, and raw-moment Jacobian ranks mod p.
import sympy as sp, itertools, random, sys
import numpy as np
from math import comb
fails=0
def check(name, ok):
    global fails
    print(("PASS " if ok else "FAIL ")+name); fails += (not ok)
n,k=sp.symbols('n k')
ars=k*(k**2-3*(n+4)*k+3*n*(n+6)+23)/6-(n+2)
m=n-k+1; N=n+n*(n+1)/2+n*(n+1)*(n+2)/6
mine=N-m*(m+1)*(m+2)/6+(k-1)*m
check("(14) == N - C(m+2,3) + (k-1)m identically", sp.expand(ars-mine)==0)
def true_dim(nn,kk):
    r=min(nn,kk-1); mm=nn-r; NN=nn+comb(nn+1,2)+comb(nn+2,3)
    return NN-max(0,comb(mm+2,3)-r*mm)
def ars_val(nn,kk): return sp.Rational(kk*(kk*kk-3*(nn+4)*kk+3*nn*(nn+6)+23),6)-(nn+2)
bad=[]
for nn in range(2,101):
    NN=comb(nn+3,3)-1; K=None
    for kk in range(1,10000):
        if ars_val(nn,kk)>NN: K=kk-1; break
    for kk in range(1,K+1):
        if ars_val(nn,kk) != true_dim(nn,kk):
            bad.append((nn,kk))
    # beyond K: true dim is N up to K+50
    if any(true_dim(nn,kk)!=NN for kk in range(K+1,K+50)): bad.append((nn,'fill'))
check("Conjecture 18 literal holds for 3<=n<=100", all(b[0]==2 for b in bad))
print("  literal failures:", sorted(set(b for b in bad))[:12])
check("n=2: cutoff K=13 and (14) gives 6 at k=4", [ars_val(2,kk) for kk in range(1,7)]==[5,9,9,6,1,-5])
table=[(5,3,51),(6,3,71),(6,4,82),(7,3,94),(7,4,111),(8,3,120),(8,4,144),(8,5,160),(9,3,149),(9,4,181),(9,5,204),(10,3,181),(10,4,222),(10,5,253),(10,6,275)]
check("ARS Table 1 dims", all(true_dim(a,b)==c for a,b,c in table))
# raw moment Jacobian mod p at random integer parameters
p=1000003
def jac_rank(nn,kk,seed,dup=False):
    rng=random.Random(seed)
    mons=[a for d in (1,2,3) for a in itertools.combinations_with_replacement(range(nn),d)]
    pairs=[(a,b) for a in range(nn) for b in range(a,nn)]
    lam=[rng.randrange(p) for _ in range(kk-1)]; lam.append((1-sum(lam))%p)
    mu=[[rng.randrange(p) for _ in range(nn)] for _ in range(kk)]
    S=[{}for _ in range(kk)]
    for j in range(kk):
        for (a,b) in pairs: S[j][(a,b)]=S[j][(b,a)]=rng.randrange(p)
    if dup: mu[1]=list(mu[0]); S[1]=dict(S[0])
    def mom(j,mo):
        u=mu[j]; s=S[j]
        if len(mo)==1: return u[mo[0]]
        if len(mo)==2: a,b=mo; return u[a]*u[b]+s[(a,b)]
        a,b,c=mo; return u[a]*u[b]*u[c]+u[a]*s[(b,c)]+u[b]*s[(a,c)]+u[c]*s[(a,b)]
    def dmu(j,mo,i):  # d/d mu_j[i]
        s=S[j]; u=mu[j]
        if len(mo)==1: return int(mo[0]==i)
        if len(mo)==2: a,b=mo; return (a==i)*u[b]+(b==i)*u[a]
        a,b,c=mo
        return (a==i)*(u[b]*u[c]+s[(b,c)])+(b==i)*(u[a]*u[c]+s[(a,c)])+(c==i)*(u[a]*u[b]+s[(a,b)])
    def dS(j,mo,pr):  # d/d Sigma_j[pr] (symmetric entry)
        a0,b0=pr; u=mu[j]
        if len(mo)==1: return 0
        if len(mo)==2: return int(tuple(sorted(mo))==pr)
        a,b,c=mo; r=0
        for (x,(y,z)) in ((a,(b,c)),(b,(a,c)),(c,(a,b))):
            if tuple(sorted((y,z)))==pr: r+=u[x]
        return r
    cols=[]
    for j in range(kk-1):  # lambda_j with lambda_k = 1 - sum
        cols.append([(mom(j,mo)-mom(kk-1,mo))%p for mo in mons])
    for j in range(kk):
        for i in range(nn): cols.append([lam[j]*dmu(j,mo,i)%p for mo in mons])
        for pr in pairs: cols.append([lam[j]*dS(j,mo,pr)%p for mo in mons])
    M=np.array(cols,dtype=np.int64).T % p
    return rank_mod(M,p)
def rank_mod(M,p):
    M=M.copy(); r=0; rows,cols=M.shape
    for c in range(cols):
        piv=np.nonzero(M[r:,c])[0]
        if len(piv)==0: continue
        pr=r+piv[0]; M[[r,pr]]=M[[pr,r]]
        inv=pow(int(M[r,c]),p-2,p); M[r]=(M[r]*inv)%p
        nz=np.nonzero(M[:,c])[0]; nz=nz[nz!=r]
        if len(nz): M[nz]=(M[nz]-np.outer(M[nz,c],M[r]))%p
        r+=1
        if r==rows: break
    return r
cells=[(2,2),(2,4),(3,2),(3,3),(4,4),(6,3),(6,4),(10,6),(16,3),(17,4),(18,6),(12,9),(20,5)]
for (nn,kk) in cells:
    rk=jac_rank(nn,kk,1000*nn+kk)
    check(f"Jacobian rank n={nn} k={kk}: {rk} == formula {true_dim(nn,kk)}", rk==true_dim(nn,kk))
# negative control: two equal components collapse the rank to dim G_{n,3}
for (nn,kk) in [(6,4),(10,6)]:
    rk=jac_rank(nn,kk,7,dup=True)
    check(f"NEG: duplicated component n={nn} k={kk} rank {rk} < formula {true_dim(nn,kk)}", rk<true_dim(nn,kk))
print("FAILS",fails); sys.exit(1 if fails else 0)
