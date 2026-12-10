"""Tame-tower and degree-49 checks for 11a1 and p = 7 (Corollary 12, Remark 13
and the paper's appendix of numerical examples).

Modular symbols come from msym11.c (Manin symbols, independent of PARI; table
from msym11.py).  PARI (cypari2) is used only for cross-checks: polresultant
norms at layers 1..4, and znprimroot to mirror the character normalization of
whole_sha_theta.py.

Part A, tame tower: K_i = subfield of Q(zeta_q) of degree 7^i.  theta_q =
sum_a lambda(a/q)[a] projected to Z[Z/7^v] (basis g^k, g least primitive root).
Prints b_m = sum_k S_k C(k,m) mod 7 (the T-expansion, T = g - 1) and, per layer
i, v_pi(chi_i(theta)) by the T-basis rule and (i <= 4) by PARI's resultant.
Part B, Remark 13: the degree-49 fields L^(u) cut out by the characters
chi(a) = zeta_49^(I1 + u*I2) of conductor 7^3 * 5881 (I1 = log mod 343,
I2 = log mod 5881, PARI's znprimroot generators as in whole_sha_theta.py),
and their degree-7 subfields (characters of order 7, conductor 7^2 * 5881).

Each part compares its results with the values stated in the paper and exits
with status 1 on any difference.

Usage: python3 -I tower_check.py ENGINE [q ...]   (ENGINE = path of compiled msym11)
"""
import sys, os, subprocess, time
import tempfile
from math import comb, gcd

P = 7
ENGINE = sys.argv[1]
QS = [int(x) for x in sys.argv[2:]] or [5881, 3294173]
# The paper's expansions of theta_q mod (7, T^7), coefficients of T^0..T^6.
EXPECTED = {5881: [0, 0, 6, 0, 3, 4, 2], 3294173: [0, 0, 5, 3, 6, 1, 3]}
FAILURES = []


def expect(ok, what):
    if not ok:
        FAILURES.append(what)
        print(f'   DIFFERS FROM THE PAPER: {what}')


def vp(x, p=P):
    x = abs(int(x)); v = 0
    if x == 0:
        return 10**9
    while x % p == 0:
        x //= p; v += 1
    return v


def tame(q):
    v = vp(q - 1)
    r = P ** v
    t0 = time.process_time()
    out = subprocess.run([ENGINE, 'tame', str(q), str(r)], capture_output=True, text=True, check=True).stdout.split()
    g, aq, card = int(out[1]), int(out[3]), int(out[5])
    S = [int(x) for x in out[6:]]
    assert len(S) == r
    print(f'## tame q={q}: v_7(q-1)={v}, least primitive root g={g}, a_q={aq}, #E(F_q)={card}, '
          f'v_7#E(F_q)={vp(card)}')
    # distribution relation: sum_a lambda(a/q) = (a_q - 2) lambda(0), lambda(0) = 2
    print(f'   sum S = {sum(S)}; (a_q-2)*lambda(0) = {(aq - 2) * 2}: {"ok" if sum(S) == (aq - 2) * 2 else "FAIL"}')
    expect(sum(S) == (aq - 2) * 2, f'distribution relation at q={q}')
    expect(vp(card) == 1, f'v_7 #E(F_q) = 1 at q={q}')
    # T-expansion mod 7 in F_7[Z/7^v] = F_7[T]/T^(7^v), T = [g]-1
    b = [sum(S[k] * comb(k, m) for k in range(r)) % P for m in range(7)]
    print(f'   T-expansion mod 7, coefficients of T^0..T^6: {b}')
    ordT = next((m for m in range(7) if b[m]), None)
    print(f'   T-adic order mod 7 (in the order-7 quotient): {ordT}; T^2 coefficient c = {b[2]}')
    if q in EXPECTED:
        expect(b == EXPECTED[q], f'expansion of theta_q at q={q}')
    layers = []
    for i in range(1, v + 1):
        ri = P ** i; phi_i = ri - ri // P
        Si = [0] * ri
        for k in range(r):
            Si[k % ri] += S[k]
        # T-basis rule: v_pi = min_{m<phi} (m + phi*v_7(b_m)) when that min < phi
        bm = []
        for m in range(0, 4):
            bm.append(sum(Si[k] * comb(k, m) for k in range(ri)))
        cand = min(m + phi_i * vp(bm[m]) for m in range(4))
        val = cand if cand < min(4, phi_i) else None
        layers.append((i, val, Si))
        print(f'   layer i={i}: degree 7^{i}, b_0..b_3 v_7 = {[vp(x) for x in bm]}, v_pi(chi_i(theta)) = {val}')
    if q in EXPECTED:
        expect(all(l[1] == 2 for l in layers), f'v_pi(chi_i(theta)) = 2 at every layer, q={q}')
    print(f'   predicted v_7(L-alg(E/K_j)) = sum_(i<=j) v_pi = {[sum(l[1] for l in layers[:j]) for j in range(1, v + 1)]} (j=1..{v})')
    print(f'   [{time.process_time() - t0:.1f} cpu s in this process; engine in child]')
    return S, layers


def pari_crosscheck(layers, maxi=4):
    import cypari2
    pari = cypari2.Pari(); pari.allocatemem(2 * 10**9)
    for i, val, Si in layers:
        if i > maxi:
            break
        pol = pari('Pol(' + str(Si[::-1]).replace(' ', '') + ')')
        res = pari.polresultant(pol, pari.polcyclo(P ** i))
        print(f'   PARI layer i={i}: v_7(Norm chi_i(theta)) = {pari.valuation(res, P)} (T-basis rule gave {val})')
        expect(int(pari.valuation(res, P)) == val, f'PARI norm at layer {i}')


def degree49():
    import cypari2
    pari = cypari2.Pari()
    q = 5881
    g1 = int(pari.znprimroot(343)); g1b = int(pari.znprimroot(49)); g2 = int(pari.znprimroot(q))
    print(f'## degree-49 fields for q={q} (row (5881,2,2), n=2, of the table); PARI generators: mod 343 {g1}, mod 49 {g1b}, mod {q} {g2}')
    # logs
    def logs(g, m, order):
        t = {}; x = 1
        for j in range(order):
            t[x] = j; x = x * g % m
        return t
    L343 = logs(g1, 343, 294); L49 = logs(g1b, 49, 42); Lq = logs(g2, q, q - 1)
    res = {}
    for (Pm, Lp, r) in ((343, L343, 49), (49, L49, 7)):
        m = Pm * q
        fd, fn = tempfile.mkstemp(suffix='.bin'); os.close(fd)
        subprocess.run([ENGINE, 'lam', str(m), fn], check=True)
        import array
        lam = array.array('i'); lam.frombytes(open(fn, 'rb').read()); os.remove(fn)
        # bucket by (I1 mod r, I2 mod r)
        B = [[0] * r for _ in range(r)]
        for a in range(1, m):
            if a % 7 == 0 or a % q == 0:
                continue
            B[Lp[a % Pm] % r][Lq[a % q] % r] += lam[a]
        res[r] = B
    import cypari2
    out = []
    for u in range(1, 49):
        if u % 7 == 0:
            continue
        vals = []
        for r in (49, 7):
            B = res[r]
            A = [0] * r
            for i1 in range(r):
                for i2 in range(r):
                    A[(i1 + u * i2) % r] += B[i1][i2]
            pol = pari('Pol(' + str(A[::-1]).replace(' ', '') + ')')
            vals.append(int(pari.valuation(pari.polresultant(pol, pari.polcyclo(r)), P)))
        out.append((u, vals))
    by = {}
    for u, vals in out:
        by.setdefault(tuple(vals), []).append(u)
    for vals, us in sorted(by.items()):
        print(f'   (v_pi order-49 orbit, v_pi order-7 orbit) = {vals}, total {sum(vals)}: u in {us}')
    print('   u=1 is the field of the table, chi = psi_2*eta (e = I1 + I2).')
    want = {(2, 2): [u for u in range(1, 49) if u % 7 not in (0, 6)],
            (4, 4): [u for u in range(1, 49) if u % 7 == 6]}
    expect(by == want, 'degree-49 valuations (2 unless u = -1 mod 7, then 4)')


if __name__ == '__main__':
    for q in QS:
        S, layers = tame(q)
        pari_crosscheck(layers)
    if 5881 in QS:
        degree49()
    print('all values agree with the paper' if not FAILURES else f'{len(FAILURES)} values differ from the paper')
    sys.exit(1 if FAILURES else 0)
