"""Arithmetic hypotheses of Theorem 11 for 11a1 and p = 7 (Corollary 12), by PARI/GP.

Checks, for E = 11a1: y^2 + y = x^3 - x^2 - 10x - 20 and p = 7,
  * conductor 11, so E is semistable, with split multiplicative reduction and
    Tamagawa number c_11 = 5 at 11;
  * a_7 = -2 (good ordinary reduction at 7) and #E(F_7) = 10;
  * analytic rank 0 and L(E,1)/Omega_E = 1/5, with Omega_E the Neron period
    (here E(R) is connected, so Omega_E is the real period).  The value 1/5 is
    read exactly from the rational plus modular symbol of msfromell, which PARI
    normalizes so that x+([0]-[oo]) = L(E,1)/Omega^+ with Omega^+ = E.omega[1],
    the real period; the floating-point value of lfun is a secondary check;
  * isogeny degrees 1, 5 and 25 in the isogeny class, so no rational 7-isogeny;
and for q = 5881 and q = 3294173 that q is prime, q - 1 = 2^3*3*5*7^2 and 4*7^7,
and #E(F_q) = 7*850 and 7*470965 (so v_7 #E(F_q) = 1).
Exits with status 1 on any difference.  Usage: python3 -I hypotheses.py
"""
import sys

import cypari2

pari = cypari2.Pari()
pari('default(realprecision, 60)')
pari('E = ellinit([0, -1, 1, -10, -20])')
FAILURES = []


def check(name, got, want):
    ok = got == want
    print(f'{name}: {got}' + ('' if ok else f'  (paper: {want})'))
    if not ok:
        FAILURES.append(name)


def gp(expr):
    return pari(expr)


check('conductor N', int(gp('ellglobalred(E)[1]')), 11)
check('discriminant', int(gp('E.disc')), -161051)
check('Tamagawa number c_11', int(gp('elllocalred(E, 11)[4]')), 5)
check('a_11 (+1: split multiplicative)', int(gp('ellap(E, 11)')), 1)
check('a_7', int(gp('ellap(E, 7)')), -2)
check('#E(F_7)', int(gp('ellcard(E, 7)')), 10)
check('torsion order', int(gp('elltors(E)[1]')), 5)
check('analytic rank', int(gp('ellanalyticrank(E)[1]')), 0)
# Omega_E two ways: the real period omega_1 (E(R) is connected as disc < 0), and
# ellbsd(E) = Omega_E * prod c_v / #E(Q)_tors^2.
gp('Om1 = E.omega[1]; Om2 = ellbsd(E) * elltors(E)[1]^2 / ellglobalred(E)[3]')
check('Omega_E agrees two ways (to 1e-30)', bool(gp('abs(Om1 - Om2) < 1e-30')), True)
gp('[Ms, xp] = msfromell(E, 1)')
check('L(E,1)/Omega_E, exact: plus modular symbol on [oo, 0]', str(gp('mseval(Ms, xp, [oo, 0])')), '1/5')
check('E(R) connected (one real component, so Omega^+ = Omega_E)', int(gp('E.disc < 0')), 1)
check('L(E,1)/Omega_E, floating (secondary)', str(gp('bestappr(lfun(E, 1) / Om1, 1000)')), '1/5')
check('|L(E,1)/Omega_E - 1/5| < 1e-30', bool(gp('abs(lfun(E, 1) / Om1 - 1/5) < 1e-30')), True)
gp('M = ellisomat(E)[2]')
n = int(gp('matsize(M)[1]'))
degrees = sorted({int(gp(f'M[{i},{j}]')) for i in range(1, n + 1) for j in range(1, n + 1)})
check('isogeny degrees in the class', degrees, [1, 5, 25])

for q, fac, card in ((5881, '[2, 3; 3, 1; 5, 1; 7, 2]', 7 * 850),
                     (3294173, '[2, 2; 7, 7]', 7 * 470965)):
    check(f'q = {q} prime', bool(gp(f'isprime({q})')), True)
    check(f'factorization of q - 1 = {q - 1}', str(gp(f'factor({q - 1})')), str(gp(f'Mat({fac})')))
    check(f'#E(F_q) at q = {q}', int(gp(f'ellcard(E, {q})')), card)
    check(f'v_7 #E(F_q) at q = {q}', int(gp(f'valuation(ellcard(E, {q}), 7)')), 1)

print('all values agree with the paper' if not FAILURES else f'{len(FAILURES)} values differ from the paper')
sys.exit(1 if FAILURES else 0)
