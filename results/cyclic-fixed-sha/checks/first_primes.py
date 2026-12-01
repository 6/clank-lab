"""Smallest good primes q giving each local type in the paper, Appendix C. Usage: first_primes.py"""
import cypari2; pari=cypari2.Pari(); pari.allocatemem(10**9, silent=True)
def vp(n,p):
    v=0
    while n%p==0: n//=p; v+=1
    return v
def first(ainv,p,k,want,X=3*10**7):
    E=pari.ellinit(ainv); N=int(pari.ellglobalred(E)[0])
    for q in pari.primes([2,X]):
        q=int(q)
        if N%q==0 or (q-1)%p**k: continue
        g=[int(d) for d in pari.ellgroup(E,q)]+[1]
        t=tuple(sorted((min(vp(d,p),k) for d in g[:2]),reverse=True))
        if t==want: return q,int(pari.ellcard(E,q)),g[:2]
for ainv,p,k,want in [([1,1,0,-2,-7],7,1,(1,1)),([1,1,0,-2,-7],7,1,(1,0)),([1,1,0,-2,-7],7,2,(2,1)),([1,1,0,-2,-7],7,2,(2,0)),([1,1,0,-2,-7],7,2,(2,2)),
                      ([0,0,0,-1,0],5,1,(1,1)),([0,0,0,-1,0],5,2,(2,2)),([0,0,0,-1,0],5,2,(1,1))]:
    print(ainv,p,k,want,first(ainv,p,k,want))
E=pari.ellinit([1,1,0,-2,-7]); print("121 curve: j",E[12],"N",pari.ellglobalred(E)[0],"rank",pari.ellanalyticrank(E)[0],"tors",pari.elltors(E)[0])
