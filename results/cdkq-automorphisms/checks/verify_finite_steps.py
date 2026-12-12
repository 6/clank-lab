#!/usr/bin/env python3
"""
Independent exact verifier for finite algebraic, group-theoretic,
monomial-rigidity, W_2(q) distance-6, Guralnick, and congruence checks
supporting the paper on the automorphism group of CD(k, q).

Uses Python standard library only. Supports `--tamper` to verify that a
planted corruption fails with non-zero exit code.
"""

import math
import sys


# ---------------------------------------------------------------------------
# 1. Exact finite field arithmetic for F_p and F_{p^2} (e.g. F_9, F_25) and F_27
# ---------------------------------------------------------------------------

class FiniteField:
    """Exact finite field F_q = F_p[t] / (mod_poly)."""

    def __init__(self, p: int, mod_poly=None):
        self.p = p
        if mod_poly is None:
            self.e = 1
            self.q = p
            self.mod = None
            self.elems = list(range(p))
            self.zero = 0
            self.one = 1
        else:
            self.e = len(mod_poly) - 1
            self.q = p ** self.e
            self.mod = [c % p for c in mod_poly]
            # Represent elements as tuples of length e over F_p
            self.elems = []
            for idx in range(self.q):
                x = idx
                v = []
                for _ in range(self.e):
                    v.append(x % p)
                    x //= p
                self.elems.append(tuple(v))
            self.zero = tuple([0] * self.e)
            self.one = tuple([1] + [0] * (self.e - 1))
            # Precompute multiplication and inverse tables for speed
            self._mul = {}
            for a in self.elems:
                for b in self.elems:
                    self._mul[(a, b)] = self._poly_mul(a, b)
            self._inv = {}
            for a in self.elems:
                if a == self.zero:
                    continue
                for b in self.elems:
                    if self._mul[(a, b)] == self.one:
                        self._inv[a] = b
                        break
                assert a in self._inv, f"No inverse for {a}"

    def _poly_mul(self, a, b):
        p, e = self.p, self.e
        res = [0] * (2 * e - 1)
        for i in range(e):
            if a[i]:
                for j in range(e):
                    res[i + j] = (res[i + j] + a[i] * b[j]) % p
        for deg in range(2 * e - 2, e - 1, -1):
            c = res[deg]
            if c:
                for j in range(e):
                    res[deg - e + j] = (res[deg - e + j] - c * self.mod[j]) % p
                res[deg] = 0
        return tuple(res[:e])

    def add(self, a, b):
        if self.e == 1:
            return (a + b) % self.p
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def sub(self, a, b):
        if self.e == 1:
            return (a - b) % self.p
        return tuple((x - y) % self.p for x, y in zip(a, b))

    def neg(self, a):
        if self.e == 1:
            return (-a) % self.p
        return tuple((-x) % self.p for x in a)

    def mul(self, a, b):
        if self.e == 1:
            return (a * b) % self.p
        return self._mul[(a, b)]

    def inv(self, a):
        assert a != self.zero
        if self.e == 1:
            return pow(a, self.p - 2, self.p)
        return self._inv[a]

    def pow(self, a, n):
        res = self.one
        base = a
        while n > 0:
            if n & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            n >>= 1
        return res

    def from_int(self, n):
        c = n % self.p
        if self.e == 1:
            return c
        return tuple([c] + [0] * (self.e - 1))


# ---------------------------------------------------------------------------
# 2. Check 1: commutator structure of P, P_2, Q, Q' and central top translations in Gamma(Omega, q)
# ---------------------------------------------------------------------------

def make_omega(k: int):
    a = (k - 1) // 2
    b = (k - 2) // 2

    def alt(first, length):
        return "".join(str((first + t) % 2) for t in range(length))

    omega = [""]
    for i in range(1, a + 1):
        omega.append(alt(0, i))
    for j in range(1, b + 1):
        omega.append(alt(1, j))
    omega.sort(key=lambda s: (len(s), s))
    return omega


def mat_mul(A, B, F: FiniteField):
    n = len(A)
    C = [[F.zero] * n for _ in range(n)]
    for i in range(n):
        rowA = A[i]
        rowC = C[i]
        for k in range(n):
            aik = rowA[k]
            if aik == F.zero:
                continue
            rowB = B[k]
            for j in range(n):
                if rowB[j] != F.zero:
                    rowC[j] = F.add(rowC[j], F.mul(aik, rowB[j]))
    return C


def mat_inv(A, F: FiniteField):
    n = len(A)
    M = [row[:] + [F.one if i == j else F.zero for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != F.zero)
        M[col], M[piv] = M[piv], M[col]
        inv_p = F.inv(M[col][col])
        M[col] = [F.mul(v, inv_p) for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != F.zero:
                fac = M[r][col]
                M[r] = [F.sub(M[r][j], F.mul(fac, M[col][j])) for j in range(2 * n)]
    return [row[n:] for row in M]


def mat_vec(A, v, F: FiniteField):
    res = []
    for row in A:
        acc = F.zero
        for a, x in zip(row, v):
            if a != F.zero and x != F.zero:
                acc = F.add(acc, F.mul(a, x))
        res.append(acc)
    return res


def fp_rank(vecs, F: FiniteField):
    """Exact rank over the prime field F_p of a list of vectors over F_q."""
    p = F.p
    if not vecs:
        return 0
    # Flatten each F_q coordinate into e F_p coordinates
    rows = []
    for v in vecs:
        if F.e == 1:
            rows.append([x % p for x in v])
        else:
            flat = []
            for x in v:
                flat.extend(x)
            rows.append(flat)
    m = len(rows[0])
    basis = []
    for row in rows:
        r = row[:]
        for b, piv in basis:
            if r[piv]:
                fac = r[piv]
                r = [(r[j] - fac * b[j]) % p for j in range(m)]
        piv = next((j for j in range(m) if r[j] != 0), None)
        if piv is not None:
            inv_p = pow(r[piv], p - 2, p)
            r = [(x * inv_p) % p for x in r]
            basis.append((r, piv))
    return len(basis)


def build_shift_maps(k: int, F: FiniteField):
    omega = make_omega(k)
    om_set = set(omega)
    syms = ["CONST", "*"] + omega
    idx = {s: i for i, s in enumerate(syms)}
    N = len(syms)

    def build_t0(x):
        L = {"CONST": {"CONST": F.one}, "*": {"*": F.one}}
        R = {"CONST": {"CONST": F.one}, "*": {"*": F.one, "CONST": x}}
        for g in omega:
            if g == "":
                L[""] = {"": F.one, "*": x}
                R[""] = {"": F.one}
            elif g[-1] == "0":
                beta = g[:-1]
                Lg, Rg = {}, {}
                for u, c in L[beta].items():
                    if c == F.zero:
                        continue
                    u0 = "" if u == "*" else u + "0"
                    assert u0 in om_set
                    Lg[u0] = F.add(Lg.get(u0, F.zero), c)
                    Rg[u0] = F.add(Rg.get(u0, F.zero), c)
                    Lg[u] = F.add(Lg.get(u, F.zero), F.mul(c, x))
                L[g] = {u: c for u, c in Lg.items() if c != F.zero}
                R[g] = {u: c for u, c in Rg.items() if c != F.zero}
            else:
                beta = g[:-1]
                Lg, Rg = {}, {}
                for u, c in R[beta].items():
                    if c == F.zero:
                        continue
                    if u == "CONST":
                        Lg["*"] = F.add(Lg.get("*", F.zero), c)
                    else:
                        u1 = "" if u == "*" else u + "1"
                        assert u1 in om_set
                        Lg[u1] = F.add(Lg.get(u1, F.zero), c)
                        Rg[u1] = F.add(Rg.get(u1, F.zero), c)
                L[g] = {u: c for u, c in Lg.items() if c != F.zero}
                R[g] = {u: c for u, c in Rg.items() if c != F.zero}
        LM = [[F.zero] * N for _ in range(N)]
        RM = [[F.zero] * N for _ in range(N)]
        for i, s in enumerate(syms):
            for u, c in L[s].items():
                LM[i][idx[u]] = c
            for u, c in R[s].items():
                RM[i][idx[u]] = c
        return LM, RM

    def build_t1(y):
        L = {"CONST": {"CONST": F.one}, "*": {"*": F.one, "CONST": y}}
        R = {"CONST": {"CONST": F.one}, "*": {"*": F.one}}
        for g in omega:
            if g == "":
                L[""] = {"": F.one}
                R[""] = {"": F.one, "*": y}
            elif g[-1] == "1":
                beta = g[:-1]
                Lg, Rg = {}, {}
                for u, c in R[beta].items():
                    if c == F.zero:
                        continue
                    u1 = "" if u == "*" else u + "1"
                    assert u1 in om_set
                    Lg[u1] = F.add(Lg.get(u1, F.zero), c)
                    Rg[u1] = F.add(Rg.get(u1, F.zero), c)
                    Rg[u] = F.add(Rg.get(u, F.zero), F.mul(c, y))
                L[g] = {u: c for u, c in Lg.items() if c != F.zero}
                R[g] = {u: c for u, c in Rg.items() if c != F.zero}
            else:
                beta = g[:-1]
                Lg, Rg = {}, {}
                for u, c in L[beta].items():
                    if c == F.zero:
                        continue
                    if u == "CONST":
                        Rg["*"] = F.add(Rg.get("*", F.zero), c)
                    else:
                        u0 = "" if u == "*" else u + "0"
                        assert u0 in om_set
                        Lg[u0] = F.add(Lg.get(u0, F.zero), c)
                        Rg[u0] = F.add(Rg.get(u0, F.zero), c)
                L[g] = {u: c for u, c in Lg.items() if c != F.zero}
                R[g] = {u: c for u, c in Rg.items() if c != F.zero}
        LM = [[F.zero] * N for _ in range(N)]
        RM = [[F.zero] * N for _ in range(N)]
        for i, s in enumerate(syms):
            for u, c in L[s].items():
                LM[i][idx[u]] = c
            for u, c in R[s].items():
                RM[i][idx[u]] = c
        return LM, RM

    def check_adjacency_preserved(LM, RM):
        # Verify on deterministic sample of adjacent pairs (r, l) in D(k, q)
        for t in range(min(5, F.q)):
            r_vals = {"CONST": F.one, "*": F.elems[t % F.q]}
            for j, g in enumerate(omega):
                r_vals[g] = F.elems[(t * 3 + j + 1) % F.q]
            l_vals = {"CONST": F.one, "*": F.elems[(t * 2 + 1) % F.q]}
            for g in omega:
                if g == "":
                    l_vals[""] = F.sub(F.mul(l_vals["*"], r_vals["*"]), r_vals[""])
                elif g[-1] == "0":
                    l_vals[g] = F.sub(F.mul(r_vals["*"], l_vals[g[:-1]]), r_vals[g])
                else:
                    l_vals[g] = F.sub(F.mul(l_vals["*"], r_vals[g[:-1]]), r_vals[g])
            lv = [l_vals[s] for s in syms]
            rv = [r_vals[s] for s in syms]
            lv2 = mat_vec(LM, lv, F)
            rv2 = mat_vec(RM, rv, F)
            l2 = {s: lv2[i] for i, s in enumerate(syms)}
            r2 = {s: rv2[i] for i, s in enumerate(syms)}
            assert F.add(l2[""], r2[""]) == F.mul(l2["*"], r2["*"])
            for g in omega:
                if g == "":
                    continue
                if g[-1] == "0":
                    assert F.add(l2[g], r2[g]) == F.mul(r2["*"], l2[g[:-1]])
                else:
                    assert F.add(l2[g], r2[g]) == F.mul(l2["*"], r2[g[:-1]])

    return syms, omega, idx, build_t0, build_t1, check_adjacency_preserved


def verify_exact_P_structure(tamper=False):
    print("[Check 1] Commutator structure of P, P_2, Q, Q' and central top translations in Gamma(Omega, q)...")
    test_fields = [
        ("F_3", FiniteField(3), range(3, 13)),
        ("F_5", FiniteField(5), range(3, 13)),
        ("F_7", FiniteField(7), range(3, 11)),
        ("F_9", FiniteField(3, [1, 0, 1]), range(3, 9)),  # t^2 + 1 irreducible over F_3
    ]
    checked = 0
    for fname, F, krange in test_fields:
        e = F.e
        for k in krange:
            syms, omega, idx, build_t0, build_t1, check_adj = build_shift_maps(k, F)
            N = len(syms)
            # Basis of F_q over F_p
            if e == 1:
                basis_q = [F.one]
            else:
                basis_q = [tuple(1 if i == j else 0 for i in range(e)) for j in range(e)]

            t0_gens = [build_t0(b) for b in basis_q]
            t1_gens = [build_t1(b) for b in basis_q]
            for LM, RM in t0_gens + t1_gens:
                check_adj(LM, RM)

            # Verify closed-form general-k formulas for t_{0,x} and t_{1,y} (Lemma 2)
            # against the recursively constructed matrices (LM, RM) for every coordinate in Omega!
            for b, (LM, RM) in zip(basis_q, t0_gens):
                b2 = F.mul(b, b)
                for g in omega:
                    ri = idx[g]
                    # Expected L-row and R-row from closed-form formulas in Lemma 2
                    expL = {g: F.one}
                    expR = {g: F.one}
                    if g == "":
                        expL["*"] = b
                    elif g == "0":
                        expL[""] = F.add(b, b)
                        expL["*"] = b2
                        expR[""] = b
                    elif len(g) % 2 == 1 and g[0] == "1":
                        pass  # (10)^{s-1} 1: identity on both L and R
                    elif len(g) % 2 == 0 and g[0] == "0":
                        # (01)^s: prev = (10)^{s-1} 1
                        prev = ("10" * (len(g) // 2 - 1)) + "1"
                        expL[prev] = b
                        expR[prev] = b
                    elif len(g) % 2 == 0 and g[0] == "1":
                        # (10)^s: prev = (10)^{s-1} 1
                        prev = ("10" * (len(g) // 2 - 1)) + "1"
                        expL[prev] = b
                    elif len(g) % 2 == 1 and g[0] == "0":
                        # (01)^s 0 (s >= 1)
                        s = len(g) // 2
                        p_01 = "01" * s
                        p_10 = "10" * s
                        p_prev = ("10" * (s - 1)) + "1"
                        expL[p_01] = b
                        expL[p_10] = b
                        expL[p_prev] = b2
                        expR[p_10] = b
                    for u_i, u in enumerate(syms):
                        assert LM[ri][u_i] == expL.get(u, F.zero), f"{fname} k={k} t0 L[{g},{u}] mismatch"
                        assert RM[ri][u_i] == expR.get(u, F.zero), f"{fname} k={k} t0 R[{g},{u}] mismatch"

            for b, (LM, RM) in zip(basis_q, t1_gens):
                b2 = F.mul(b, b)
                for g in omega:
                    ri = idx[g]
                    expL = {g: F.one}
                    expR = {g: F.one}
                    if g == "":
                        expR["*"] = b
                    elif g == "1":
                        expL[""] = b
                        expR[""] = F.add(b, b)
                        expR["*"] = b2
                    elif len(g) % 2 == 1 and g[0] == "0":
                        pass  # (01)^{s-1} 0: identity on both L and R
                    elif len(g) % 2 == 0 and g[0] == "1":
                        # (10)^s: prev = (01)^{s-1} 0
                        prev = ("01" * (len(g) // 2 - 1)) + "0"
                        expL[prev] = b
                        expR[prev] = b
                    elif len(g) % 2 == 0 and g[0] == "0":
                        # (01)^s: prev = (01)^{s-1} 0
                        prev = ("01" * (len(g) // 2 - 1)) + "0"
                        expR[prev] = b
                    elif len(g) % 2 == 1 and g[0] == "1":
                        # (10)^s 1 (s >= 1)
                        s = len(g) // 2
                        p_01 = "01" * s
                        p_10 = "10" * s
                        p_prev = ("01" * (s - 1)) + "0"
                        expL[p_01] = b
                        expR[p_01] = b
                        expR[p_10] = b
                        expR[p_prev] = b2
                    for u_i, u in enumerate(syms):
                        assert LM[ri][u_i] == expL.get(u, F.zero), f"{fname} k={k} t1 L[{g},{u}] mismatch"
                        assert RM[ri][u_i] == expR.get(u, F.zero), f"{fname} k={k} t1 R[{g},{u}] mismatch"

            # Build full F_p-span of P2 via iterated commutators of P
            def mul_pair(g1, g2):
                return (mat_mul(g1[0], g2[0], F), mat_mul(g1[1], g2[1], F))

            def inv_pair(g):
                return (mat_inv(g[0], F), mat_inv(g[1], F))

            def comm_pair(g1, g2):
                return mul_pair(mul_pair(g1, g2), mul_pair(inv_pair(g1), inv_pair(g2)))

            e0 = [F.zero] * N
            e0[0] = F.one  # represents vertex (0) or [0]

            def r_img(g):
                # Image of (0) on omega coordinates (indices 2..N-1)
                return mat_vec(g[1], e0, F)[2:]

            def l_img(g):
                return mat_vec(g[0], e0, F)[2:]

            def pow_pair(g, exp):
                res = (
                    [[F.one if i == j else F.zero for j in range(N)] for i in range(N)],
                    [[F.one if i == j else F.zero for j in range(N)] for i in range(N)],
                )
                base = g
                n = exp
                while n > 0:
                    if n & 1:
                        res = mul_pair(res, base)
                    base = mul_pair(base, base)
                    n >>= 1
                return res

            def flatten_fp(vec):
                if F.e == 1:
                    return [x % F.p for x in vec]
                out = []
                for x in vec:
                    out.extend(x)
                return out

            def sift_group_insert(basis, g):
                """Exact triangular unipotent group sifting in P_2 (mod p at each coordinate).
                Returns True if g enlarged the subgroup <basis>, False if g in <basis>."""
                p = F.p
                cur = g
                while True:
                    v = flatten_fp(l_img(cur))
                    piv = next((j for j, c in enumerate(v) if c != 0), None)
                    if piv is None:
                        return False
                    c = v[piv]
                    if piv in basis:
                        b, b_inv = basis[piv]
                        # Multiply cur on the right or left by b^{-c} to cancel leading coordinate piv.
                        # Since P_2 is filtered by string length and leading shifts add, b^{-c} * cur cancels piv!
                        cur = mul_pair(pow_pair(b_inv, c), cur)
                    else:
                        inv_c = pow(c, p - 2, p)
                        b = pow_pair(cur, inv_c)
                        basis[piv] = (b, inv_pair(b))
                        return True

            def close_subgroup(gens):
                """Compute exact group sifting basis of the subgroup generated by gens in P_2."""
                basis = {}
                queue = list(gens)
                while queue:
                    g = queue.pop()
                    if sift_group_insert(basis, g):
                        # Close under commutators with existing basis elements and p-th powers!
                        new_b = [b for b, _ in basis.values()]
                        for b in new_b:
                            queue.append(comm_pair(b, g))
                            queue.append(pow_pair(b, F.p))
                return basis

            # Compute tau(x, y) = [t_{0,-x}, t_{1,y}] over a spanning set of (x, y)
            # Include +/-b for every F_p-basis element b (for parity separation of x vs x^2)
            # plus pairwise sums b_i + b_j for extension fields (so squares span F_q over F_p).
            sample_vals = []
            for b in basis_q:
                sample_vals.append(b)
                sample_vals.append(F.neg(b))
            if len(basis_q) > 1:
                for i in range(len(basis_q)):
                    for j in range(i + 1, len(basis_q)):
                        sample_vals.append(F.add(basis_q[i], basis_q[j]))
            taus = []
            inv2 = F.inv(F.from_int(2))
            for bx in sample_vals:
                t0_neg = build_t0(F.neg(bx))
                for by in sample_vals:
                    t1_pos = build_t1(by)
                    g = comm_pair(t0_neg, t1_pos)
                    taus.append(g)
                    r = r_img(g)
                    l = l_img(g)
                    xy = F.mul(bx, by)
                    x2y = F.mul(bx, xy)
                    xy2 = F.mul(xy, by)
                    x2y2 = F.mul(xy, xy)
                    # Check r_img((0))
                    assert r[0] == xy, f"{fname} k={k}: r_eta mismatch"
                    assert r[1] == F.neg(x2y), f"{fname} k={k}: r_0 mismatch"
                    if k >= 4:
                        assert r[2] == xy2, f"{fname} k={k}: r_1 mismatch"
                    if k >= 5:
                        assert omega[3] == "01"
                        assert r[3] == F.neg(x2y2), f"{fname} k={k}: r_01 mismatch"
                    # Check exact l_img([0]) and abelianization homomorphism phi(tau(x, y))
                    assert l[0] == F.neg(xy), f"{fname} k={k}: l_eta mismatch"
                    assert l[1] == x2y, f"{fname} k={k}: l_0 mismatch"
                    if k >= 4:
                        assert l[2] == F.neg(xy2), f"{fname} k={k}: l_1 mismatch"
                    if k == 5:
                        assert l[3] == x2y2, f"{fname} k={k}: l_01 mismatch at k=5"
                        phi4 = F.sub(l[3], F.mul(inv2, F.mul(l[0], l[0])))
                        assert phi4 == F.mul(inv2, x2y2), f"{fname} k={k}: phi4 mismatch at k=5"
                    if k >= 6:
                        assert omega[3] == "01" and omega[4] == "10"
                        assert l[3] == x2y2 and l[4] == F.zero, f"{fname} k={k}: l_01/l_10 mismatch"
                        phi4 = F.mul(inv2, F.add(l[3], l[4]))
                        assert phi4 == F.mul(inv2, x2y2), f"{fname} k={k}: phi4 mismatch"

            # Verify <tau(x, y)> = P_2 has EXACT order p^{e*(m-1)} (Burnside Basis Theorem check!)
            m = k - (k - 2) // 4
            expected_dim_P2 = e * (m - 1)
            if tamper and fname == "F_5" and k == 5:
                expected_dim_P2 += 1  # planted corruption

            p2_basis = close_subgroup(taus)
            assert len(p2_basis) == expected_dim_P2, (
                f"{fname} k={k}: log_p |<tau>|={len(p2_basis)} != {expected_dim_P2}"
            )
            p2_elems = [b for b, _ in p2_basis.values()]

            # Verify [P2, P2] = P2^{(3)} via exact group sifting!
            p2_comm_gens = []
            for i in range(len(p2_elems)):
                for j in range(i + 1, len(p2_elems)):
                    c = comm_pair(p2_elems[i], p2_elems[j])
                    v = l_img(c)
                    for oi, s in enumerate(omega):
                        if len(s) <= 2:
                            assert v[oi] == F.zero, f"{fname} k={k}: [P2,P2] hit len<=2 ({s})"
                    p2_comm_gens.append(c)
            comm_p2_basis = close_subgroup(p2_comm_gens)
            expected_quot_P2 = e * (2 if k == 3 else (3 if k == 4 else 4))
            assert len(p2_basis) - len(comm_p2_basis) == expected_quot_P2, (
                f"{fname} k={k}: log_p |P2/[P2,P2]|={len(p2_basis) - len(comm_p2_basis)} != {expected_quot_P2}"
            )

            # Verify exact |Q / [Q, Q]| and |Q' / [Q', Q']| via exact group sifting!
            q_comm_gens = list(p2_comm_gens)
            for h in t0_gens:
                for g in p2_elems:
                    q_comm_gens.append(comm_pair(h, g))
            comm_q_basis = close_subgroup(q_comm_gens)
            expected_quot_Q = e * (2 if k == 3 else 3)
            assert e * m - len(comm_q_basis) == expected_quot_Q, (
                f"{fname} k={k}: log_p |Q/[Q,Q]|={e * m - len(comm_q_basis)} != {expected_quot_Q}"
            )

            qp_comm_gens = list(p2_comm_gens)
            for h in t1_gens:
                for g in p2_elems:
                    qp_comm_gens.append(comm_pair(h, g))
            comm_qp_basis = close_subgroup(qp_comm_gens)
            expected_quot_Qp = e * 3
            assert e * m - len(comm_qp_basis) == expected_quot_Qp, (
                f"{fname} k={k}: log_p |Q'/[Q',Q']|={e * m - len(comm_qp_basis)} != {expected_quot_Qp}"
            )

            identity_pair = (
                [[F.one if i == j else F.zero for j in range(N)] for i in range(N)],
                [[F.one if i == j else F.zero for j in range(N)] for i in range(N)],
            )

            def in_subgroup(basis, g):
                """Exact membership test: sift g against the basis and require the residue
                to be the identity map on points and on lines (not just to fix [0])."""
                cur = g
                while True:
                    v = flatten_fp(l_img(cur))
                    piv = next((j for j, c in enumerate(v) if c != 0), None)
                    if piv is None:
                        return cur == identity_pair
                    if piv not in basis:
                        return False
                    b, b_inv = basis[piv]
                    cur = mul_pair(pow_pair(b_inv, v[piv]), cur)

            # Negative control for the membership test: t_{0,x} fixes [0] but is not in P_2.
            assert not in_subgroup(p2_basis, t0_gens[0]), f"{fname} k={k}: membership test accepted t_0,x"

            # For k = 3 (mod 4): check that the top-coordinate translations theta_{b, max_str}
            # (b running over an F_p-basis of F_q) are automorphisms, lie in P (indeed in P_2:
            # sifting against the computed basis of P_2 leaves the identity map), and commute
            # with the generators t_{0,x}, t_{1,y} of P, i.e. lie in Z(P). This tests one
            # inclusion only; the reverse inclusion Z(P) <= {theta_{c, max_str}} is the written
            # argument of the paper (proof of Theorem 1(2)) and is not computed here.
            if k % 4 == 3:
                max_len = max(len(s) for s in omega)
                max_strs = [s for s in omega if len(s) == max_len]
                assert len(max_strs) == 1, f"k={k}: expected unique max string, got {max_strs}"
                z_idx = omega.index(max_strs[0])
                # Verify theta_{b, max_str} commutes with all t0_gens and t1_gens
                for b in basis_q:
                    LM = [[F.one if i == j else F.zero for j in range(N)] for i in range(N)]
                    RM = [[F.one if i == j else F.zero for j in range(N)] for i in range(N)]
                    LM[2 + z_idx][0] = b
                    RM[2 + z_idx][0] = F.neg(b)
                    check_adj(LM, RM)
                    assert in_subgroup(p2_basis, (LM, RM)), f"{fname} k={k}: max_str translation not in P_2"
                    for h in t0_gens + t1_gens:
                        c = comm_pair((LM, RM), h)
                        assert all(x == F.zero for x in l_img(c)), f"{fname} k={k}: max_str not central"
            checked += 1
    print(f"  PASS: Verified the closed forms of t_0,x and t_1,y, |P_2|, |P_2/[P_2,P_2]|, |Q/[Q,Q]|, |Q'/[Q',Q']| and that the top-coordinate translations lie in P_2 and are central in P across {checked} (k, F_q) instances (incl. F_9).")


# ---------------------------------------------------------------------------
# 3. Check 2: Theorem A monomial rigidity (exhaustively over F_q and exponents)
# ---------------------------------------------------------------------------

def verify_monomial_rigidity():
    print("[Check 2] Part (1) monomial rigidity (exponents + exhaustive F_q algebra)...")

    def is_prime(n):
        if n < 2:
            return False
        for d in range(2, int(n ** 0.5) + 1):
            if n % d == 0:
                return False
        return True

    # 2a. Check p^i != 2*p^m (mod q - 1) for all odd prime powers 3 < q <= 2000
    pp_count = 0
    for q in range(5, 2001):
        # Factor q = p^e
        p = next(d for d in range(2, q + 1) if q % d == 0)
        if p == 2:
            continue
        t, e = q, 0
        while t % p == 0:
            t //= p
            e += 1
        if t != 1:
            continue
        pp_count += 1
        mod = q - 1
        for i in range(e):
            for m in range(e):
                assert (pow(p, i, mod)) != ((2 * pow(p, m, mod)) % mod)

    # 2b. Exhaustive polynomial-ring test in F_q[x]/(x^q - x) for q = 5, 7, 9 (and negative controls q = 3, 4)
    def count_valid_alphas(F: FiniteField):
        q, p, e = F.q, F.p, F.e
        allowed_exps = sorted(set([p ** r for r in range(e)] + [2 * (p ** r) for r in range(e)]))
        allowed_exps = [((ex - 1) % (q - 1)) + 1 for ex in allowed_exps]
        allowed_set = set(allowed_exps)
        # Basis functions x^ex evaluated on all F.elems
        basis_vals = [[F.pow(x, ex) for x in F.elems] for ex in allowed_exps]
        # To check membership of alpha^2 in span(basis_vals) over F_q, solve/project via Vandermonde
        # Even simpler: multiply polynomials symbolically in F_q[x]/(x^q - x)!
        # For each coeff tuple (c_0, ..., c_{k-1}) over F_q with sum c_j = 1 (so alpha(1) = 1):
        k = len(allowed_exps)
        sols = 0
        # Enumerate all k-tuples over F_q with sum = 1
        from itertools import product
        for coeffs in product(F.elems, repeat=k - 1):
            s = F.zero
            for c in coeffs:
                s = F.add(s, c)
            last = F.sub(F.one, s)
            full = coeffs + (last,)
            # Compute alpha(x)^2 mod (x^q - x)
            sq = {}
            for i in range(k):
                if full[i] == F.zero:
                    continue
                for j in range(k):
                    if full[j] == F.zero:
                        continue
                    ex = ((allowed_exps[i] + allowed_exps[j] - 1) % (q - 1)) + 1
                    sq[ex] = F.add(sq.get(ex, F.zero), F.mul(full[i], full[j]))
            if all(v == F.zero or ex in allowed_set for ex, v in sq.items()):
                # Check if alpha is a bijection (or just count all solutions with alpha(1)=1)
                sols += 1
        return sols

    for name, F, expected in [
        ("F_5", FiniteField(5), 1),
        ("F_7", FiniteField(7), 1),
        ("F_9", FiniteField(3, [1, 0, 1]), 2),  # x and x^3
    ]:
        got = count_valid_alphas(F)
        assert got == expected, f"{name}: expected {expected} solutions, got {got}"

    # Negative controls: F_3 and F_4 must have EXTRA solutions!
    f3_sols = count_valid_alphas(FiniteField(3))
    f4_sols = count_valid_alphas(FiniteField(2, [1, 1, 1]))
    assert f3_sols > 1, f"Expected F_3 control to have extra solutions, got {f3_sols}"
    assert f4_sols > 2, f"Expected F_4 control to have extra solutions, got {f4_sols}"
    print(f"  PASS: Checked {pp_count} odd prime powers <= 2000; exhaustive F_5(1), F_7(1), F_9(2); controls F_3({f3_sols}), F_4({f4_sols}).")


# ---------------------------------------------------------------------------
# 4. Check 3: Lemma 8 complement of the sums V_y1 + V_y2 (points at distance >= 6 in the quotient)
# ---------------------------------------------------------------------------

def verify_w2q_distance6():
    print("[Check 3] Lemma 8: points of F_q^3 outside every V_y1 + V_y2 (y1 != y2)...")

    def count_dist6(F: FiniteField):
        # Compute V_y1 + V_y2 for all y1 != y2 directly by explicit vector addition in F^3!
        # V_y = {t * (1, y, y^2) : t in F}
        reach = set()
        ys = F.elems
        lines = []
        for y in ys:
            y2 = F.mul(y, y)
            lines.append([(t, F.mul(t, y), F.mul(t, y2)) for t in ys])
        for i in range(len(ys)):
            for j in range(i + 1, len(ys)):
                for u1 in lines[i]:
                    for u2 in lines[j]:
                        reach.add((F.add(u1[0], u2[0]), F.add(u1[1], u2[1]), F.add(u1[2], u2[2])))
        # Points not in reach are precisely distance >= 6 from (0,0,0)
        dist6 = []
        for a in ys:
            for b in ys:
                for c in ys:
                    if (a, b, c) not in reach:
                        dist6.append((a, b, c))
        return dist6

    test_fields = [
        ("F_5", FiniteField(5)),
        ("F_7", FiniteField(7)),
        ("F_9", FiniteField(3, [1, 0, 1])),
        ("F_11", FiniteField(11)),
        ("F_13", FiniteField(13)),
        ("F_17", FiniteField(17)),
        ("F_19", FiniteField(19)),
        ("F_23", FiniteField(23)),
        ("F_25", FiniteField(5, [2, 0, 1])),      # t^2 + 2 irreducible over F_5
        ("F_27", FiniteField(3, [1, 2, 0, 1])),   # t^3 + 2t + 1 irreducible over F_3
    ]
    for name, F in test_fields:
        d6 = count_dist6(F)
        expected = [(F.zero, F.zero, c) for c in F.elems if c != F.zero]
        assert set(d6) == set(expected), f"{name}: dist6 mismatch ({len(d6)} vs {len(expected)})"

    # Negative control at q = 3: must have MORE than q - 1 = 2 such points!
    d6_3 = count_dist6(FiniteField(3))
    assert len(d6_3) > 2, f"Expected F_3 control to have >2 dist-6 points, got {len(d6_3)}"
    print(f"  PASS: complement of the union of V_y1 + V_y2 is exactly F_q^* (0,0,1) for all 10 odd prime powers q with 5 <= q <= 27; control F_3 has {len(d6_3)} > 2 such points.")


# ---------------------------------------------------------------------------
# 5. Check 4: Lemma 7 (Guralnick finite cases, LTE, Lucas) & Theorem B congruence
# ---------------------------------------------------------------------------

def verify_arithmetic_obstructions():
    print("[Check 4] Lemma 9 / Proposition 10 finite cases (Guralnick/LTE/Lucas) and the Part (2) congruence...")

    # Guralnick finite cases (c), (d), (e)
    assert math.gcd(60, 11) == 1             # PSL(2,11): |A_5| = 60
    assert math.gcd(720, 11) == 1            # M_11: |M_10| = 720
    assert math.gcd(443520, 23) == 1         # M_23: |M_22| = 443520
    assert math.gcd(12, 5) == 1              # A_5: |A_4| = 12
    assert math.gcd(360, 7) == 1             # A_7: |A_6| = 360

    # Lucas: p does not divide C(p^a - 1, k) for odd prime powers p^a <= 200
    for q in range(3, 201):
        p = next(d for d in range(2, q + 1) if q % d == 0)
        if p == 2:
            continue
        t = q
        while t % p == 0:
            t //= p
        if t != 1:
            continue
        for k in range(1, q):
            assert math.comb(q - 1, k) % p != 0

    # LTE: for odd prime p <= 50 and r0 <= 1000 with p | (r0 - 1), (r0^p - 1)/(r0 - 1) is never a p-power
    odd_primes = [p for p in range(3, 51) if all(p % d != 0 for d in range(2, int(p ** 0.5) + 1))]
    for p in odd_primes:
        for r0 in range(1 + p, 1001, p):
            val = (pow(r0, p) - 1) // (r0 - 1)
            assert val % (p * p) == p
            assert val > p * p

    # Theorem B: (q - 1) never divides (p^d + 1) for odd prime powers 3 < q <= 100000
    checked_q = 0
    for q in range(5, 100001):
        # Quick prime-power check
        if q % 2 == 0:
            continue
        p = None
        for d in range(3, int(q ** 0.5) + 1, 2):
            if q % d == 0:
                p = d
                break
        if p is None:
            p, e = q, 1
        else:
            t, e = q, 0
            while t % p == 0:
                t //= p
                e += 1
            if t != 1:
                continue
        checked_q += 1
        for d in range(e):
            assert (pow(p, d) + 1) % (q - 1) != 0

    # Negative control at q = 3: (3^0 + 1) % (3 - 1) == 0
    assert (3 ** 0 + 1) % (3 - 1) == 0
    print(f"  PASS: Verified Guralnick finite cases, Lucas (<=200), LTE (p<=50, r0<=1000), and the Part (2) congruence ({checked_q} odd q <= 10^5; F_3 control fails as expected).")


def main():
    tamper = "--tamper" in sys.argv
    verify_exact_P_structure(tamper=tamper)
    verify_monomial_rigidity()
    verify_w2q_distance6()
    verify_arithmetic_obstructions()
    print("ALL FINITE-STEP VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
