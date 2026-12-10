"""Exact proportions of fixed-module types of g in SL_2(Z/p^k), the equidistribution
prediction of the paper, Appendix D. Standard library only. Usage: sl2_types.py P K, e.g. 7 1."""
import sys, collections, itertools
p,k=int(sys.argv[1]),int(sys.argv[2]); m=p**k
def vp(n):
    if n%m==0: return k
    v=0
    while n%p==0: n//=p; v+=1
    return v
cnt=collections.Counter(); tot=0
for a,b,c,d in itertools.product(range(m),repeat=4):
    if (a*d-b*c)%m!=1: continue
    tot+=1
    # Smith form of g-1 over Z/p^k: first divisor = min valuation of entries; product = det(g-1)
    e=[(a-1)%m,b,c,(d-1)%m]; s1=min(vp(x) for x in e)
    D=(a-1)*(d-1)-b*c; cap=k+s1; vd=cap if D%p**cap==0 else next(i for i in range(cap) if D%p**(i+1))
    s2=min(vd-s1,k)
    cnt[(s2,s1)] += 1   # kernel of g-1 on (Z/p^k)^2 is C_{p^s2} x C_{p^s1}
print(p,k,tot,{t:(c,round(c/tot,5)) for t,c in sorted(cnt.items(),reverse=True)})
