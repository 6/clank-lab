"""Mazur-Tate functional equation check for 11a1 (Step 8 of the proof of Theorem 11).

For each prime q given, computes lambda(a/q) for all a with the C engine
(`msym11 lam q FILE`), then checks lambda(a/q) = s * lambda(a'/q) for every a
prime to q, where a * a' * 11 = -1 mod q, and reports the signs s seen; Step 8
uses s = +1.  It also checks lambda(-a/q) = lambda(a/q).  With s = +1 the
relation gives iota(theta_q) = sigma_(-11) theta_q in Z[(Z/q)^x], so the T-adic
order r of theta_q mod p is even for every odd p with theta_q nonzero mod p.
Usage: python3 -I fe_check.py ENGINE WORKDIR q [q ...]
"""
import os, subprocess, sys
from array import array

def lam_table(engine, q, workdir):
    path = os.path.join(workdir, "lam_%d.bin" % q)
    subprocess.run([engine, "lam", str(q), path], check=True)
    a = array("i")
    with open(path, "rb") as f:
        a.frombytes(f.read())
    os.remove(path)
    assert len(a) == q
    return a

def main():
    engine, workdir, qs = sys.argv[1], sys.argv[2], [int(x) for x in sys.argv[3:]]
    ok = True
    for q in qs:
        lam = lam_table(engine, q, workdir)
        signs = set()
        bad = 0
        odd = 0
        for a in range(1, q):
            b = pow(-11 * a % q, -1, q)
            x, y = lam[a], lam[b]
            if lam[q - a] != x:
                odd += 1
            if x == 0 and y == 0:
                continue
            if x == y:
                signs.add(1)
            elif x == -y:
                signs.add(-1)
            else:
                bad += 1
        print("q=%d: lambda(a/q) = s*lambda(a'/q) for all a, a*a'*11 = -1 mod q; signs seen %s; "
              "failures %d; lambda(-a/q) != lambda(a/q) for %d values of a" % (q, sorted(signs), bad, odd))
        ok = ok and signs == {1} and bad == 0 and odd == 0
    print("sign +1 at every q, as Step 8 uses" if ok else "the relation of Step 8 fails")
    return 0 if ok else 1

sys.exit(main())
