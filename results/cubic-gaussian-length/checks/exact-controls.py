# Exact directional moment, construction and positivity checks.
import sympy as sp, itertools, random, sys
from fractions import Fraction as Fr
random.seed(20261202)
fails=0
def check(name, ok):
    global fails
    print(("PASS " if ok else "FAIL ")+name); fails += (not ok)

# 1. Gaussian raw moments from the MGF vs the directional identities, n=3, mixture k=3
n=3; x=sp.symbols('x0:3'); t=sp.symbols('t0:3')
def gauss_dir_moments(mu, S):
    # directional moments E[(t.X)^d] for d=1,2,3 from the MGF exp(t.mu + t'St/2)
    s=sp.Symbol('s'); tv=sp.Matrix(t)
    mgf=sp.exp(s*(tv.T*mu)[0]+s**2*(tv.T*S*tv)[0]/2)
    return [sp.expand(sp.diff(mgf,s,d).subs(s,0)) for d in (1,2,3)]
def rnd(): return sp.Rational(random.randint(-9,9),random.randint(1,5))
k=3; w=[sp.Rational(1,6),sp.Rational(1,3),sp.Rational(1,2)]
mus=[sp.Matrix([rnd() for _ in range(n)]) for _ in range(k)]
Ss=[]
for _ in range(k):
    M=sp.Matrix(n,n,lambda i,j:rnd()); Ss.append(M+M.T)
mom=[sum(w[j]*gauss_dir_moments(mus[j],Ss[j])[d] for j in range(k)) for d in range(3)]
tv=sp.Matrix(t); mu=sum((w[j]*mus[j] for j in range(k)),sp.zeros(n,1)); L=(tv.T*mu)[0]
# centered directional moments from raw ones
C2=sp.expand(mom[1]-L**2); T3=sp.expand(mom[2]-3*L*mom[1]+2*L**3)
l=[(tv.T*(mus[j]-mu))[0] for j in range(k)]; A=[(tv.T*Ss[j]*tv)[0] for j in range(k)]
check("centered second moment = sum w(A+l^2)", sp.expand(C2-sum(w[j]*(A[j]+l[j]**2) for j in range(k)))==0)
check("centered third moment = sum w(l^3+3lA)", sp.expand(T3-sum(w[j]*(l[j]**3+3*l[j]*A[j]) for j in range(k)))==0)
check("sum w l = 0", sp.expand(sum(w[j]*l[j] for j in range(k)))==0)
# negative: a non-Gaussian third moment term (2lA) must fail
check("NEG: 2lA variant rejected", sp.expand(T3-sum(w[j]*(l[j]**3+2*l[j]*A[j]) for j in range(k)))!=0)

# 2. equal-weight construction, random instances, all k >= s+1
def randlin(): return sum(rnd()*v for v in t)
def randquad(): return sum(rnd()*t[a]*t[b] for a in range(n) for b in range(a,n))
def realize(ws,ls,As):
    return (sp.expand(sum(ws)-1), sp.expand(sum(a*b for a,b in zip(ws,ls))),
            sp.expand(sum(a*(c+b**2) for a,b,c in zip(ws,ls,As))), sp.expand(sum(a*(b**3+3*b*c) for a,b,c in zip(ws,ls,As))))
for trial in range(6):
    s=random.randint(0,3); u=[randlin() for _ in range(s)]; B=[randquad() for _ in range(s)]
    T=sp.expand(sum(a*b for a,b in zip(u,B))); C=randquad()
    for kk in range(s+1,s+4):
        ustar=-sum(u) if s else sp.Integer(0)
        ls=list(u)+[ustar]+[sp.Integer(0)]*(kk-s-1)
        As=[sp.expand((kk*B[i]-u[i]**2+ustar**2)/3) for i in range(s)]+[sp.Integer(0)]*(kk-s)
        ws=[sp.Rational(1,kk)]*kk
        D=sp.expand(C-sum(a*(c+b**2) for a,b,c in zip(ws,ls,As)))
        As=[sp.expand(a+D) for a in As]
        nrm,cen,c2,c3=realize(ws,ls,As)
        check(f"construction s={s} k={kk}", nrm==0 and cen==0 and sp.expand(c2-C)==0 and sp.expand(c3-T)==0)
        if s>0 and kk==s+1:
            bad=[sp.expand(a) for a in As]; bad[0]=sp.expand(bad[0]+(2*ustar**2)/3)  # perturb the u*^2 term
            check("NEG: perturbed u*^2 term rejected", sp.expand(realize(ws,ls,bad)[3]-T)!=0)

# 3. positive real rare-component construction with exact rationals
def qmat(q):
    return sp.Matrix(n,n,lambda i,j: sp.diff(q,t[i],t[j])/2)
def is_pd(M):
    return all(M[:i,:i].det()>0 for i in range(1,M.shape[0]+1))
for trial in range(3):
    s=random.randint(1,3); u=[randlin() for _ in range(s)]; B=[randquad() for _ in range(s)]
    T=sp.expand(sum(a*b for a,b in zip(u,B))); Cm=sp.eye(n)*sp.Rational(1,2)+sp.diag(*[rnd()**2 for _ in range(n)])
    ustar=-sum(u)
    for R in [10,100,1000]:
        R=sp.Integer(R); w0=R**-4
        Ds=[sp.expand(B[i]/(3*w0*R)-R**2*(u[i]**2-ustar**2)/3) for i in range(s)]
        opb=max(sum(abs(e) for e in qmat(d)) for d in Ds)  # Frobenius-type L1 bound >= operator norm
        Astar=(1+opb)*sp.eye(n); Am=[Astar+qmat(d) for d in Ds]+[Astar]
        lm=[R*(sp.Matrix([sp.diff(ui,v) for v in t])) for ui in u]+[R*sp.Matrix([sp.diff(ustar,v) for v in t])]
        rare=sum((w0*(Am[j]+lm[j]*lm[j].T) for j in range(s+1)),sp.zeros(n))
        beta=1-(s+1)*w0; bulk=(Cm-rare)/beta
        ok = beta>0 and all(is_pd(a) for a in Am) and is_pd(bulk)
        if ok:
            ws=[w0]*(s+1)+[beta]; ls=[(tv.T*v)[0] for v in lm]+[sp.Integer(0)]; As=[(tv.T*a*tv)[0] for a in Am]+[(tv.T*bulk*tv)[0]]
            nrm,cen,c2,c3=realize(ws,ls,As)
            ok = nrm==0 and cen==0 and sp.expand(c2-(tv.T*Cm*tv)[0])==0 and sp.expand(c3-T)==0
            check(f"positive rare construction s={s} R={R} (k={s+2})", ok); break
    else:
        check(f"positive rare construction s={s}: no R<=1000 worked", False)

# 4. 12xyz witness and its perturbations
X,Y,Z=t
w3=[sp.Rational(1,64),sp.Rational(1,64),sp.Rational(31,32)]
A1=sp.Matrix([[1,0,0],[0,17,16],[0,16,17]]); A2=sp.Matrix([[1,0,0],[0,17,-16],[0,-16,17]]); A3=sp.Rational(15,31)*sp.eye(3)
def wit(A1,A2,A3,m=4):
    ls=[m*X,-m*X,sp.Integer(0)]; As=[(tv.T*a*tv)[0] for a in (A1,A2,A3)]
    nrm,cen,c2,c3=realize(w3,ls,As)
    return nrm==0 and cen==0 and sp.expand(c2-(X**2+Y**2+Z**2))==0 and sp.expand(c3-12*X*Y*Z)==0 and all(is_pd(a) for a in (A1,A2,A3))
check("12xyz witness: moments exact, all covariances PD", wit(A1,A2,A3))
A1b=A1.copy(); A1b[1,2]=A1b[2,1]=15
check("NEG: witness with off-diagonal 15 rejected", not wit(A1b,A2,A3))
check("NEG: witness with means +-3 rejected", not wit(A1,A2,A3,m=3))
A1c=sp.Matrix([[1,0,0],[0,16,16],[0,16,16]])  # singular rare covariance, second moment off
check("NEG: singular rare covariance rejected", not wit(A1c,A2,A3))

# Two weights with a common within-component variance.
for weight, between_variance, total_variance in [
    (sp.Rational(1, 3), sp.Rational(1, 2), 2),
    (sp.Rational(9, 10), sp.Rational(1, 4), 1),
]:
    other_weight = 1 - weight
    separation = sp.sqrt(between_variance / (weight * other_weight))
    first_mean, second_mean = other_weight * separation, -weight * separation
    common_variance = total_variance - between_variance
    third_moment = (
        weight * (first_mean**3 + 3 * first_mean * common_variance)
        + other_weight * (second_mean**3 + 3 * second_mean * common_variance)
    )
    predicted = between_variance**sp.Rational(3, 2) * (other_weight - weight)
    predicted /= sp.sqrt(weight * other_weight)
    check(f"univariate third moment at weight {weight}", sp.simplify(third_moment - predicted) == 0)
print("FAILS", fails); sys.exit(1 if fails else 0)
