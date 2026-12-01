"""Exact modular-symbol check of the whole-Sha formula (the paper, Section 6 and the appendix of numerical examples).

For L_n cut out by chi = psi_n * prod eta_q (psi_n of conductor p^(n+1) and order p^n,
eta_q of conductor q and order p^k_q), and each orbit s (chi^(p^s) with eta^(p^s) != 1),
compute theta_s = sum_a chi^(p^s)(a) * lambda(a/m_s) over the primitive conductor m_s in
Z[zeta_{p^(n-s)}], and print v_pi(theta_s) = v_p(Norm theta_s).  Theorem 9 of the paper predicts
sum_s v_pi(theta_s) = sum_q 2 k_q p^(v_q-1) [E(F_q)[p] != 0] for large n.
Also prints the local inputs: places above q in Q_4 and v_p #E(F_{q^(p^i)}).

Usage: python3 -I whole_sha_theta.py [quick]   (needs cypari2==2.2.4, PARI/GP 2.17.2)
"""
import sys, time
import cypari2

pari = cypari2.Pari()
pari.allocatemem(4 * 10**9)

GP = r'''
thetavalm(p,n,s,qs,ks,sc)={
  my(N=n-s+1, P=p^N, r=p^(n-s), A=vector(r), act=[], m, mods, gens, cnt, a, e, res);
  for(t=1,#qs, if(ks[t]>s, act=concat(act,t)));
  m=P*prod(t=1,#act,qs[act[t]]);
  mods=concat([P],vector(#act,t,qs[act[t]]));
  gens=vector(#mods,t,znprimroot(mods[t]));
  cnt=concat([eulerphi(P)],vector(#act,t,qs[act[t]]-1));
  forvec(I=vector(#mods,t,[0,cnt[t]-1]),
    res=Mod(0,1); for(t=1,#mods, res=chinese(res, gens[t]^I[t]));
    a=lift(res);
    e=I[1]; for(t=1,#act, e+=p^(n-ks[act[t]])*I[t+1]);
    A[(e%r)+1]+=sc*mseval(M,xpm,[oo,a/m]));
  valuation(polresultant(sum(e=0,r-1,A[e+1]*x^e),polcyclo(r)),p)
}
'''
pari(GP.replace('\n', ' '))

CURVES = {'11a1': '[0,-1,1,-10,-20]', 'x3-x': '[0,0,0,-1,0]'}
# (curve, p, qs, ks, ns)
ROWS = [
    ('11a1', 7, [113], [1], [1, 2, 3, 4]),
    ('11a1', 7, [2521], [1], [2, 3]),
    ('11a1', 7, [29], [1], [1, 2, 3]),
    ('11a1', 7, [197], [1], [2, 3]),
    ('11a1', 7, [5881], [1], [2, 3, 4]),
    ('11a1', 7, [5881], [2], [2, 3, 4]),
    ('11a1', 7, [10487], [2], [2, 3, 4]),
    ('11a1', 7, [113, 379], [1, 1], [2, 3]),
    ('11a1', 7, [113, 29], [1, 1], [2, 3]),
    ('x3-x', 13, [1301], [1], [1, 2, 3]),
    ('x3-x', 13, [53], [1], [1, 2]),
]
quick = len(sys.argv) > 1 and sys.argv[1] == 'quick'


def vp(x, p):
    x = abs(int(x)); v = 0
    while x and x % p == 0:
        x //= p; v += 1
    return v


def setup(name):
    pari(f'E=ellinit({CURVES[name]}); [M,xpm]=msfromell(E,1);')
    sc = int(pari('denominator(concat(vector(200,a,mseval(M,xpm,[oo,a/997])),[mseval(M,xpm,[oo,0])]))'))
    return sc


def threshold(p, qs, ks):
    """n_1 = t + max(1, b + e) of Theorem 9 of the paper."""
    contrib = [(q, k) for q, k in zip(qs, ks) if vp(int(pari(f'ellcard(E,{q})')), p) > 0]
    d = sum(2 * p ** (vp(q - 1, p) - 1) for q, k in contrib)
    b = 0
    while p ** b < d:
        b += 1
    e = max([k for q, k in contrib], default=0)
    return max(ks) + max(1, b + e)


def predicted(p, qs, ks):
    out = []
    for s in range(max(ks)):
        tot = 0
        for q, k in zip(qs, ks):
            if k > s and vp(int(pari(f'ellcard(E,{q})')), p) > 0:
                tot += 2 * p ** (vp(q - 1, p) - 1)
        out.append(tot)
    return out


print('PARI', pari.version())
cur = None
for name, p, qs, ks, ns in ROWS:
    if name != cur:
        sc = setup(name); cur = name
        print(f'# {name} {CURVES[name]}: scale {sc}, lambda(0)={pari(f"{sc}*mseval(M,xpm,[oo,0])")}, '
              f'a_p={pari(f"ellap(E,{p})")}, #E(F_p)={pari(f"ellcard(E,{p})")}, tors={pari("elltors(E)[1]")}, '
              f'Tamagawa={pari("ellglobalred(E)[3]")}')
    if quick:
        ns = [n for n in ns if n <= 2]
    for n in ns:
        t0 = time.process_time()
        vals = [int(pari(f'thetavalm({p},{n},{s},{qs},{ks},{sc})')) for s in range(max(ks))]
        pr = predicted(p, qs, ks)
        n1 = threshold(p, qs, ks)
        t = max(ks)
        where = 'n<=t, outside range' if n <= t else ('n>=n_1, theorem applies' if n >= n1 else 'below n_1')
        print(f'{name} p={p} qs={qs} ks={ks} n={n}: v_pi(theta_s)={vals} total={sum(vals)} '
              f'predicted={pr} total={sum(pr)} {"MATCH" if vals == pr else "differs"} '
              f'[n_1={n1}; {where}] ({time.process_time() - t0:.1f} cpu s)', flush=True)

print('# local inputs')
for name, p, qlist in (('11a1', 7, [29, 113, 197, 379, 2521, 5881, 10487]), ('x3-x', 13, [53, 1301])):
    pari(f'E=ellinit({CURVES[name]})')
    for q in qlist:
        a = int(pari(f'ellap(E,{q})'))
        s = [2, a]
        for f in range(2, p**3 + 1):
            s.append(a * s[-1] - q * s[-2])
        orders = [vp(q**(p**i) + 1 - s[p**i], p) for i in range(4)]
        x = pow(q, p - 1, p**5); y = x; o = 1
        while y != 1:
            y = y * x % p**5; o += 1
        print(f'{name} p={p} q={q} v={vp(q-1,p)} E(F_q)={pari(f"ellgroup(E,{q})")} '
              f'v_p#E(F_(q^(p^i))), i=0..3: {orders}; places over q in Q_4: {p**4 // o}')
