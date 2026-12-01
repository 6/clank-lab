"""Types of E(F_q)/p^k E(F_q) for good primes q = 1 mod p^k (paper, Appendix B).
Illustrates local terms only, below the theorem's range. Usage: frobenius_types.py [X], default X = 2000000."""
import sys, collections, cypari2
pari = cypari2.Pari()
def vp(n,p):
    v=0
    while n%p==0: n//=p; v+=1
    return v
def typ(group,p,k):  # exponents of (C_d1 x C_d2)/p^k, sorted decreasing
    return tuple(sorted((min(vp(int(d),p),k) for d in group), reverse=True)) + ((0,) if len(group)<2 else ())
def run(name, ainv, p, X, K):
    E = pari.ellinit(ainv); N = int(pari.ellglobalred(E)[0])
    ap = int(pari.ellap(E,p)); assert N%p and ap%p and (ap-1)%p, (name,p,ap)
    stats = {k: collections.Counter() for k in range(1,K+1)}
    nonsq = 0; total = 0
    for q in pari.primes([2,X]):
        q=int(q)
        if N%q==0 or q==p or (q-1)%p: continue
        g = [int(d) for d in pari.ellgroup(E,q)]
        for k in range(1, min(vp(q-1,p),K)+1):
            t = typ(g,p,k); stats[k][t]+=1; total+=1
            if t[0]!=t[1]: nonsq+=1
    print(f"{name} N={N} p={p} a_p={ap} q<={X}: {total} (q,k) cases, non-square {nonsq}")
    for k in stats:
        n=sum(stats[k].values()); print(f"  k={k}: n={n} " + " ".join(f"{t}:{c}({c/n:.4f})" for t,c in sorted(stats[k].items(),reverse=True)))
    return stats
X=int(sys.argv[1]) if len(sys.argv)>1 else 2*10**6
run("noncm-121 [1,1,0,-2,-7]", [1,1,0,-2,-7], 7, X, 2)
run("cm-32 y^2=x^3-x", [0,0,0,-1,0], 5, X, 2)
run("cm-32 y^2=x^3-x", [0,0,0,-1,0], 13, X, 2)
