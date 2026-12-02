#!/usr/bin/env python3
"""Check rational inscribing quadrics by construction and by search.

Two independent routes produce candidates for exact verification:

  construct  re-implements the written proof (rank 0, 1, 2 Gale forms,
             the F + eps*H quadric, the pyramid extension) from the text.
  search     ignores the proof: it computes the exact space W of quadrics
             through the vertices and looks numerically (SDP) for a member
             and a positive chart, then rounds to rationals.

A certificate is a rational symmetric Q on homogeneous (1, x) and a
rational chart l. verify() enumerates the vertices of A x <= b itself and
accepts only if every vertex ray v has Q(v) = 0 and l(v) > 0 and -Q is
positive definite on ker l (exact pivots). Then {Q >= 0} in the chart
l = 1 is a solid ellipsoid with every vertex on its boundary, so the
input is projectively equivalent to an inscribed polytope.

A negative result is exact when W = 0 (no quadric at all passes through
the vertices) or when W is one-dimensional and neither sign of its
generator has signature (1, d) with all vertex rays on one nappe.

Usage: python3 -I accept_check.py [seed] > cases.jsonl
"""
import itertools
import json
import random
import sys
from fractions import Fraction as Fr

import numpy as np
import cvxpy as cp

SEARCH_RNG = random.Random()
MUTATION = None   # 'no-H' (eps = 0) or 'flip-cross' (sign of D(p,q)); controls only


# ----------------------------------------------------------------- exact LA
def nullspace(rows, ncols):
    """Exact basis of {x : rows x = 0}."""
    M = [list(map(Fr, r)) for r in rows]
    piv, r = [], 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        v = [Fr(0)] * ncols
        v[f] = Fr(1)
        for i, c in enumerate(piv):
            v[c] = -M[i][f]
        basis.append(v)
    return basis


def solve(M, rhs):
    """Exact solution of square M x = rhs, or None if singular."""
    n = len(M)
    T = [list(map(Fr, M[i])) + [Fr(rhs[i])] for i in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if T[i][c] != 0), None)
        if p is None:
            return None
        T[c], T[p] = T[p], T[c]
        for i in range(n):
            if i != c and T[i][c] != 0:
                f = T[i][c] / T[c][c]
                T[i] = [a - f * b for a, b in zip(T[i], T[c])]
    return [T[i][n] / T[i][i] for i in range(n)]


def posdef(S):
    """Exact test: symmetric S positive definite (all elimination pivots > 0)."""
    S = [list(r) for r in S]
    n = len(S)
    for k in range(n):
        if S[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            f = S[i][k] / S[k][k]
            for j in range(k, n):
                S[i][j] -= f * S[k][j]
    return True


def rank(rows, ncols):
    return ncols - len(nullspace(rows, ncols))


def quad(Q, v):
    return sum(Q[i][j] * v[i] * v[j] for i in range(len(v)) for j in range(len(v)))


def matmul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))]
            for i in range(len(X))]


def transpose(X):
    return [list(r) for r in zip(*X)]


# ----------------------------------------------------------------- polytope
def vertices(A, b):
    n, d = len(A), len(A[0])
    V = set()
    for S in itertools.combinations(range(n), d):
        x = solve([A[i] for i in S], [b[i] for i in S])
        if x is None:
            continue
        if all(sum(A[i][j] * x[j] for j in range(d)) <= b[i] for i in range(n)):
            V.add(tuple(x))
    return sorted(V)


def describe(A, b, V):
    """Exact sanity: full-dimensional, every row a facet; simple or not."""
    n, d = len(A), len(A[0])
    if rank([[1] + list(v) for v in V], d + 1) != d + 1:
        return None
    tight = [[i for i in range(n) if sum(A[i][j] * v[j] for j in range(d)) == b[i]] for v in V]
    for i in range(n):
        on = [[1] + list(v) for v, t in zip(V, tight) if i in t]
        if not on or rank(on, d + 1) != d:
            return None
    return {"simple": all(len(t) == d for t in tight), "nverts": len(V)}


# ------------------------------------------------------------- verification
def verify(A, b, Q, l):
    V = vertices(A, b)
    d = len(A[0])
    if len(V) < 2:
        return False
    for v in V:
        h = [Fr(1)] + list(v)
        if quad(Q, h) != 0 or sum(li * hi for li, hi in zip(l, h)) <= 0:
            return False
    Z = transpose(nullspace([l], d + 1))
    T = matmul(matmul(transpose(Z), Q), Z)
    return posdef([[-x for x in r] for r in T])


def quadric_space(V, d):
    idx = [(i, j) for i in range(d + 1) for j in range(i, d + 1)]
    rows = []
    for v in V:
        h = [Fr(1)] + list(v)
        rows.append([h[i] * h[j] for i, j in idx])
    out = []
    for c in nullspace(rows, len(idx)):
        Q = [[Fr(0)] * (d + 1) for _ in range(d + 1)]
        for (i, j), cij in zip(idx, c):
            if i == j:
                Q[i][i] = cij
            else:
                Q[i][j] = Q[j][i] = cij / 2
        out.append(Q)
    return out


def one_nappe_lorentz(Q, V, d):
    """Exact: Q has exactly one positive eigenvalue, is nondegenerate, and all
    vertex rays (null for Q) satisfy B(v_i, v_j) > 0 pairwise."""
    H = [[Fr(1)] + list(v) for v in V]
    for a, c in itertools.combinations(H, 2):
        if sum(Q[i][j] * a[i] * c[j] for i in range(d + 1) for j in range(d + 1)) <= 0:
            return False
    w = [sum(h[i] for h in H) for i in range(d + 1)]
    l = [sum(Q[i][j] * w[j] for j in range(d + 1)) for i in range(d + 1)]
    Z = transpose(nullspace([l], d + 1))
    T = matmul(matmul(transpose(Z), Q), Z)
    return quad(Q, w) > 0 and posdef([[-x for x in r] for r in T])


# --------------------------------------------------------------- the proof
def slack_matrix(A, b):
    return [[Fr(b[i])] + [-Fr(a) for a in A[i]] for i in range(len(A))]


def construct(A, b):
    """Certificate built exactly as the written proof prescribes."""
    n, d = len(A), len(A[0])
    L = slack_matrix(A, b)                      # y = L (s, x)
    G = nullspace(transpose(L), n)              # rows g with g^T L = 0
    r = len(G)
    if r > 2:
        return None
    zero = [i for i in range(n) if all(g[i] == 0 for g in G)]
    nz = [i for i in range(n) if i not in zero]
    scale = [Fr(1)] * n                         # y'_i = scale_i * y_i
    sign = [0] * n
    Phi = [[Fr(0)] * n for _ in range(n)]       # quadric in y' on base coords
    m = [Fr(0)] * n                             # base chart in y'
    if r == 0:
        pass
    elif r == 1:
        for i in nz:
            scale[i] = abs(G[0][i])
            sign[i] = 1 if G[0][i] > 0 else -1
        for i in nz:
            if sign[i] > 0:
                m[i] = Fr(1)
        # 2 m^2 - |y'|^2
        for i in nz:
            for j in nz:
                Phi[i][j] += 2 * m[i] * m[j]
            Phi[i][i] -= 1
    else:
        k = 0
        while True:
            u = [G[0][i] + k * G[1][i] for i in range(n)]
            if all(u[i] != 0 for i in nz):
                break
            k += 1
        vrow = G[1] if k == 0 else G[0]
        t = {}
        for i in nz:
            scale[i] = abs(u[i])
            sign[i] = 1 if u[i] > 0 else -1
            t[i] = vrow[i] / u[i]
            if sign[i] > 0:
                m[i] = Fr(1)
        pos = sorted(set(t.values()))
        eps = min(b2 - a2 for a2, b2 in zip(pos, pos[1:])) / 4
        if MUTATION == 'no-H':
            eps = Fr(0)
        cross = -1 if MUTATION == 'flip-cross' else 1
        P = [i for i in nz if sign[i] > 0]
        Qn = [i for i in nz if sign[i] < 0]
        # F = D(p,p) + D(q,q) - D(p,q), D(u,v) = sum |t_i - t_j| u_i v_j
        for I in (P, Qn):
            for i in I:
                for j in I:
                    Phi[i][j] += abs(t[i] - t[j])
        for i in P:
            for j in Qn:
                Phi[i][j] -= cross * abs(t[i] - t[j]) / 2
                Phi[j][i] -= cross * abs(t[i] - t[j]) / 2
        # eps * H, H = sum over same (position, sign) bins of x_i x_j, i<j
        for i in nz:
            for j in nz:
                if i != j and sign[i] == sign[j] and t[i] == t[j]:
                    Phi[i][j] += eps / 2
    # base cone lives in coordinates nz (or is trivial when r == 0)
    if r == 0:
        base_is_ray = False
        Phi_full = [[Fr(0) if i == j else Fr(1, 2) for j in range(n)] for i in range(n)]
        chart = [Fr(1)] * n
    else:
        Gp = [[g[i] / scale[i] for i in nz] for g in G]   # Gale in y' coords
        N = nullspace(Gp + [[m[i] for i in nz]], len(nz))  # tangent of slice
        y0 = None
        # particular point on the slice m = 1 within ker G'
        K = nullspace(Gp, len(nz))
        for kv in K:
            mk = sum(m[i] * x for i, x in zip(nz, kv))
            if mk != 0:
                y0 = [x / mk for x in kv]
                break
        Pn = [[Phi[i][j] for j in nz] for i in nz]
        base_is_ray = len(N) == 0
        if base_is_ray:
            Rmax = None
        else:
            Hm = [[quad_bil(Pn, N[a], N[c]) for c in range(len(N))] for a in range(len(N))]
            g = [quad_bil(Pn, N[a], y0) for a in range(len(N))]
            tau = solve(Hm, [-x for x in g])
            if tau is None:
                return None
            ystar = [y0[i] + sum(tau[a] * N[a][i] for a in range(len(N))) for i in range(len(nz))]
            Rmax = quad(Pn, ystar)
            if Rmax <= 0:
                return None
        # assemble on all n coordinates (y'), zero columns are z_i
        Phi_full = [[Fr(0)] * n for _ in range(n)]
        chart = [m[i] if i in nz else Fr(1) for i in range(n)]
        if base_is_ray:
            # cone = ray x orthant: simplex quadric on (m, z_1..z_k)
            coords = [[m[i] if i in nz else Fr(0) for i in range(n)]] + \
                     [[Fr(1) if i == z else Fr(0) for i in range(n)] for z in zero]
            for a, c in itertools.combinations(range(len(coords)), 2):
                for i in range(n):
                    for j in range(n):
                        val = coords[a][i] * coords[c][j] / 2
                        Phi_full[i][j] += val
                        Phi_full[j][i] += val
        else:
            for a, i in enumerate(nz):
                for c, j in enumerate(nz):
                    Phi_full[i][j] = Pn[a][c]
            # + R (2 m S + S^2 - sum z^2), S = sum of zero-column coords
            for i in nz:
                for z in zero:
                    Phi_full[i][z] += Rmax * m[i]
                    Phi_full[z][i] += Rmax * m[i]
            for z1 in zero:
                for z2 in zero:
                    if z1 != z2:
                        Phi_full[z1][z2] += Rmax
    # pull back: y'_i = scale_i * (L (s,x))_i
    Ls = [[scale[i] * L[i][j] for j in range(d + 1)] for i in range(n)]
    Q = matmul(matmul(transpose(Ls), Phi_full), Ls)
    l = [sum(chart[i] * Ls[i][j] for i in range(n)) for j in range(d + 1)]
    return Q, l


def quad_bil(M, a, c):
    return sum(M[i][j] * a[i] * c[j] for i in range(len(a)) for j in range(len(c)))


# ------------------------------------------------------------- the search
def search(A, b, V, W, rng, tries=25):
    n, d = len(A), len(A[0])
    if not W:
        return None, "W=0"
    L = slack_matrix(A, b)
    Wn = [np.array(Wj, dtype=float) for Wj in W]
    best = -1.0
    for attempt in range(tries):
        if attempt == 0:
            om = [Fr(1)] * n
        else:
            om = [Fr(rng.randint(1, 1000), 100) for _ in range(n)]
        l = [sum(om[i] * L[i][j] for i in range(n)) for j in range(d + 1)]
        Z = transpose(nullspace([l], d + 1))
        Zn = np.array(Z, dtype=float)
        Zq, _ = np.linalg.qr(Zn)
        mats = [Zq.T @ Wj @ Zq for Wj in Wn]
        c = cp.Variable(len(W))
        tvar = cp.Variable()
        Mexpr = sum(c[j] * mats[j] for j in range(len(W)))
        Mexpr = (Mexpr + Mexpr.T) / 2
        prob = cp.Problem(cp.Maximize(tvar), [-Mexpr - tvar * np.eye(d) >> 0,
                                             cp.abs(c) <= 1])
        try:
            prob.solve(solver=cp.CLARABEL)
        except cp.error.SolverError:
            continue
        if tvar.value is None:
            continue
        best = max(best, float(tvar.value))
        if tvar.value > 1e-7:
            for den in (10 ** 4, 10 ** 6, 10 ** 9):
                cr = [Fr(float(x)).limit_denominator(den) for x in c.value]
                Q = [[sum(cr[k] * W[k][i][j] for k in range(len(W))) for j in range(d + 1)]
                     for i in range(d + 1)]
                if verify(A, b, Q, l):
                    return (Q, l), "found"
    return None, f"not found (best margin {best:.2e})"


def exact_negative(V, W, d):
    if not W:
        return "certified: no quadric through the vertices"
    if len(W) == 1:
        if not (one_nappe_lorentz(W[0], V, d) or
                one_nappe_lorentz([[-x for x in r] for r in W[0]], V, d)):
            return "certified: unique quadric through the vertices is not a one-nappe Lorentz form"
    return None


# --------------------------------------------------------------- generators
def from_gale(cols, w):
    """H-polytope from a Gale configuration (list of r-vectors) and section w > 0."""
    n = len(cols)
    r = len(cols[0]) if cols else 0
    G = [[Fr(c[k]) for c in cols] for k in range(r)]
    M = nullspace(G + [list(map(Fr, w))], n)
    K = nullspace(G, n) if G else [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    y0 = None
    for kv in K:
        s = sum(wi * x for wi, x in zip(w, kv))
        if s != 0:
            y0 = [x / s for x in kv]
            break
    A = [[-M[a][i] for a in range(len(M))] for i in range(n)]
    return A, y0


def rand_gale(rng, rank_, nnz, nzero, posset):
    while True:
        cols = []
        for _ in range(nnz):
            s = rng.choice((1, -1))
            if rank_ == 1:
                cols.append([Fr(s)])
            else:
                cols.append([Fr(s), Fr(s) * rng.choice(posset)])
        cols += [[Fr(0)] * rank_ for _ in range(nzero)]
        if rank_ == 2:
            # random GL2 mixing and positive column scaling: input not in normal form
            a, b_, c, e = (Fr(rng.randint(-4, 4)) for _ in range(4))
            if a * e - b_ * c == 0:
                continue
            cols = [[(a * x + b_ * y) * Fr(rng.randint(1, 5)), (c * x + e * y)] for x, y in cols]
        rng.shuffle(cols)
        w = [Fr(rng.randint(1, 9)) for _ in cols]
        A, b = from_gale(cols, w)
        if not A or not A[0]:
            continue
        V = vertices(A, b)
        if len(V) >= 2 and describe(A, b, V):
            return A, b, V


def rand_h(rng, d, n, lo=-6, hi=6):
    while True:
        A = [[Fr(rng.randint(lo, hi)) for _ in range(d)] for _ in range(n - 1)]
        lam = [Fr(rng.randint(1, 4)) for _ in range(n - 1)]
        A.append([-sum(l * a[j] for l, a in zip(lam, A)) for j in range(d)])
        if rank(A, d) < d:
            continue
        b = [Fr(rng.randint(1, 8)) for _ in range(n)]
        V = vertices(A, b)
        if len(V) >= 2 and describe(A, b, V):
            return A, b, V


def polar_of_points(P):
    """A x <= 1 for points P (origin must be interior of conv P)."""
    return [list(p) for p in P], [Fr(1)] * len(P)


def cyclic_dual(d, k):
    ts = list(range(k))
    P = [[Fr(t) ** (j + 1) for j in range(d)] for t in ts]
    cen = [sum(p[j] for p in P) / k for j in range(d)]
    P = [[p[j] - cen[j] for j in range(d)] for p in P]
    return polar_of_points(P)


def prism_on_circle(perturb=None):
    # five rational points on the unit circle, prism z in [-1, 1]
    pts = [(Fr(1), Fr(0)), (Fr(3, 5), Fr(4, 5)), (Fr(-7, 25), Fr(24, 25)),
           (Fr(-1), Fr(0)), (Fr(0), Fr(-1))]
    A, b = [], []
    for (x1, y1), (x2, y2) in zip(pts, pts[1:] + pts[:1]):
        nx, ny = y2 - y1, x1 - x2           # outward for counterclockwise order
        A.append([nx, ny, Fr(0)])
        b.append(nx * x1 + ny * y1)
    A += [[Fr(0), Fr(0), Fr(1)], [Fr(0), Fr(0), Fr(-1)]]
    b += [Fr(1), Fr(1)]
    if perturb:
        A[0] = [A[0][0], A[0][1] + Fr(1, 9), Fr(1, 5)]   # tilt one lateral facet
    return A, b


def triakis_tetrahedron():
    T = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    T = [tuple(map(Fr, t)) for t in T]
    P = list(T)
    for f in itertools.combinations(T, 3):
        c = [sum(p[j] for p in f) / 3 for j in range(3)]
        P.append(tuple(Fr(6, 5) * x for x in c))   # just above the face
    # facets: each cap vertex with each edge of its face
    A, b = [], []
    for f in itertools.combinations(T, 3):
        c = [sum(p[j] for p in f) / 3 * Fr(6, 5) for j in range(3)]
        for e in itertools.combinations(f, 2):
            pts = [e[0], e[1], tuple(c)]
            u = [pts[1][j] - pts[0][j] for j in range(3)]
            v = [pts[2][j] - pts[0][j] for j in range(3)]
            nrm = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
            off = sum(nrm[j] * pts[0][j] for j in range(3))
            if off < 0:
                nrm, off = [-x for x in nrm], -off
            A.append(nrm)
            b.append(off)
    return A, b


def ngon(rng, k):
    # k rational points in convex position: random angles on a lattice-ish curve, then hull
    while True:
        pts = set()
        while len(pts) < k:
            pts.add((Fr(rng.randint(-30, 30)), Fr(rng.randint(-30, 30))))
        pts = list(pts)
        A, b = [], []
        ok = True
        for p, q in itertools.combinations(pts, 2):
            nx, ny = q[1] - p[1], p[0] - q[0]
            side = [nx * (r[0] - p[0]) + ny * (r[1] - p[1]) for r in pts]
            if all(s <= 0 for s in side) or all(s >= 0 for s in side):
                if all(s >= 0 for s in side):
                    nx, ny = -nx, -ny
                A.append([nx, ny])
                b.append(nx * p[0] + ny * p[1])
        V = vertices(A, b)
        if len(A) == k and len(V) == k and describe(A, b, V):
            return A, b, V


# --------------------------------------------------------------- driver
def gale_stats(A, b):
    """Gale rank, zero columns, same-sign repeated and cross-sign shared positions."""
    n = len(A)
    G = nullspace(transpose(slack_matrix(A, b)), n)
    st = {"rank": len(G), "zero_cols": sum(all(g[i] == 0 for g in G) for i in range(n))}
    if len(G) == 2:
        nz = [i for i in range(n) if G[0][i] != 0 or G[1][i] != 0]
        k = 0
        while not all(G[0][i] + k * G[1][i] != 0 for i in nz):
            k += 1
        u = [G[0][i] + k * G[1][i] for i in range(n)]
        v = G[1] if k == 0 else G[0]
        pts = [((1 if u[i] > 0 else -1), v[i] / u[i]) for i in nz]
        st["same_sign_repeats"] = len(pts) - len(set(pts))
        st["cross_sign_shared"] = len({t for s_, t in pts if s_ > 0} & {t for s_, t in pts if s_ < 0})
    return st


def run_case(kind, A, b, V, rng, expect, out):
    d, n = len(A[0]), len(A)
    info = describe(A, b, V)
    assert info, kind
    rec = {"kind": kind, "d": d, "n": n, "excess": n - d - 1, "nverts": len(V),
           "simple": info["simple"]}
    rec.update(gale_stats(A, b))
    if n <= d + 3:
        cert = construct(A, b)
        rec["construct"] = bool(cert) and verify(A, b, *cert)
        if MUTATION:
            out.write(json.dumps(rec, sort_keys=True) + "\n")
            return rec
    W = quadric_space(V, d)
    rec["dimW"] = len(W)
    cert, status = search(A, b, V, W, SEARCH_RNG)
    rec["search"] = status
    if cert is None:
        neg = exact_negative(V, W, d)
        if neg:
            rec["negative"] = neg
    rec["expect"] = expect
    out.write(json.dumps(rec, sort_keys=True) + "\n")
    out.flush()
    return rec


def main():
    global MUTATION
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261202
    MUTATION = sys.argv[2] if len(sys.argv) > 2 else None
    rng = random.Random(seed)              # generation only
    SEARCH_RNG.seed(seed + 1)              # search draws never shift the cases
    out = sys.stdout
    recs = []
    posset = [Fr(x) for x in (0, 1, 2, 3)]           # few positions -> repeats
    wide = [Fr(x, 7) for x in range(-20, 21)]
    # rank 2 Gale, repeated positions/signs, with and without zero columns
    for d in range(2, 9):
        for _ in range(12):
            nzero = rng.choice((0, 0, 1, 2)) if d >= 3 else 0
            nnz = d + 3 - nzero
            if nnz < 5:            # a rank-2 base needs >= 5 facets (pentagon)
                continue
            A, b, V = rand_gale(rng, 2, nnz, nzero, posset)
            recs.append(run_case("gale2-repeat", A, b, V, rng, "inscribable", out))
        for _ in range(3):
            A, b, V = rand_gale(rng, 2, d + 3, 0, wide)
            recs.append(run_case("gale2-generic", A, b, V, rng, "inscribable", out))
    # rank 1: products of simplices, pyramids over them
    for d in range(2, 7):
        for _ in range(3):
            nzero = rng.choice((0, 1, 2)) if d >= 3 else 0
            nzero = min(nzero, d - 2)   # a rank-1 base needs >= 4 facets (square)
            A, b, V = rand_gale(rng, 1, d + 2 - nzero, nzero, posset)
            recs.append(run_case("gale1", A, b, V, rng, "inscribable", out))
    # random H-polytopes with d+1..d+3 facets
    for d in range(2, 6):
        for n in range(d + 1, d + 4):
            for _ in range(4):
                A, b, V = rand_h(rng, d, n)
                recs.append(run_case(f"randH", A, b, V, rng, "inscribable", out))
    # pentagons (d = 2, n = d + 3)
    for _ in range(6):
        A, b, V = ngon(rng, 5)
        recs.append(run_case("pentagon", A, b, V, rng, "inscribable", out))
    # duals of cyclic polytopes C_d(d+3): includes the DLLSSZ d = 6 search case
    for d in range(2, 8):
        A, b = cyclic_dual(d, d + 3)
        V = vertices(A, b)
        recs.append(run_case(f"cyclic-dual C_{d}({d+3})*", A, b, V, rng, "inscribable", out))
    # ---- controls with d+4 facets or more
    for _ in range(4):
        A, b, V = ngon(rng, 6)
        recs.append(run_case("hexagon (d+4)", A, b, V, rng, "realization may fail", out))
    for d in (3, 4):
        for _ in range(4):
            A, b, V = rand_h(rng, d, d + 4)
            recs.append(run_case("randH (d+4)", A, b, V, rng, "realization may fail", out))
    A, b = prism_on_circle()
    recs.append(run_case("inscribed pentagonal prism (d+4)", A, b, vertices(A, b), rng,
                         "inscribable (positive control)", out))
    A, b = prism_on_circle(perturb=True)
    recs.append(run_case("tilted pentagonal prism (d+4)", A, b, vertices(A, b), rng,
                         "realization should fail", out))
    A, b = cyclic_dual(4, 8)
    recs.append(run_case("cyclic-dual C_4(8)* (DLLSSZ type-level)", A, b, vertices(A, b), rng,
                         "type not inscribable", out))
    A, b = cyclic_dual(4, 9)
    recs.append(run_case("cyclic-dual C_4(9)* (DLLSSZ type-level)", A, b, vertices(A, b), rng,
                         "type not inscribable", out))
    A = [[Fr(int(i == j)) * s_ for j in range(3)] for i in range(3) for s_ in (1, -1)] + \
        [[Fr(-1)] * 3]
    b = [Fr(1)] * 6 + [Fr(15, 8)]
    recs.append(run_case("cube with one corner cut (Firsching on MO 373124: type not inscribable)",
                         A, b, vertices(A, b), rng, "type not inscribable", out))
    A, b = triakis_tetrahedron()
    recs.append(run_case("triakis tetrahedron (stacked, Steinitz/Gonska-Ziegler)", A, b,
                         vertices(A, b), rng, "type not inscribable", out))
    # summary to stderr
    pos = [r for r in recs if r["n"] <= r["d"] + 3]
    neg = [r for r in recs if r["n"] > r["d"] + 3]
    rep2 = [r for r in pos if r.get("same_sign_repeats", 0) > 0]
    sys.stderr.write(f"mutation={MUTATION} <=d+3: {len(pos)} cases (d {min(r['d'] for r in pos)}-"
                     f"{max(r['d'] for r in pos)}), nonsimple {sum(not r['simple'] for r in pos)}, "
                     f"zero-column {sum(r['zero_cols'] > 0 for r in pos)}, same-sign repeats "
                     f"{len(rep2)}, cross-sign shared {sum(r.get('cross_sign_shared', 0) > 0 for r in pos)}\n")
    sys.stderr.write(f"  construct verified {sum(r['construct'] for r in pos)}/{len(pos)}; "
                     f"with same-sign repeats {sum(r['construct'] for r in rep2)}/{len(rep2)}\n")
    if MUTATION:
        return
    sys.stderr.write(f"  search found {sum(r['search'] == 'found' for r in pos)}/{len(pos)}; misses: "
                     f"{[(r['kind'], r['d']) for r in pos if r['search'] != 'found']}\n")
    for r in neg:
        sys.stderr.write(f"  {r['kind']} d={r['d']} n={r['n']} W={r['dimW']}: {r['search']}"
                         f" {r.get('negative', '')}\n")

if __name__ == "__main__":
    main()
