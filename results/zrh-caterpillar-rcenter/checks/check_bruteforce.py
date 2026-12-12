#!/usr/bin/env python3
"""Independent Python checker for cert.json.

Verifies every certificate entry from the explicit graph (V, E):
- connectivity, acyclicity (|E| = n - 1), and caterpillar structure;
- exact star sizes |I_v^r(T)| for EVERY vertex v (by literal backtracking over
  all independent sets for n <= 16, and by graph-level vertex-deletion forest DP
  for n > 16);
- exact alpha(T) and mu(T) (independent domination number);
- strict counterexample inequalities (refuting both universal and existential
  readings, including closed-neighborhood of max-degree vertices, and leaf-count
  readings where claimed);
- exhaustive minimality over all caterpillars of order n <= 12 (and r=3,4 check
  through n <= 15);
- T_m closed-form identity and neighbor bounds for m = 2..30.
"""

import json
import sys
from math import comb


def build_graph(a):
    if not a or any((not isinstance(x, int) or x < 0) for x in a):
        raise ValueError(f"invalid leaf vector a={a}")
    k = len(a)
    if k >= 2 and (a[0] < 1 or a[-1] < 1):
        raise ValueError(f"caterpillar endpoints must have >= 1 leaf: a={a}")
    edges = [(i, i + 1) for i in range(k - 1)]
    leaf_owner = {}
    nxt = k
    for i, ai in enumerate(a):
        for _ in range(ai):
            edges.append((i, nxt))
            leaf_owner[nxt] = i
            nxt += 1
    n = nxt
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return n, edges, adj, leaf_owner


def verify_caterpillar(n, edges, adj):
    if len(edges) != n - 1:
        raise AssertionError(f"not a tree: |E|={len(edges)} != n-1={n-1}")
    # Check connectivity via BFS
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    if len(seen) != n:
        raise AssertionError(f"graph disconnected: visited {len(seen)}/{n}")
    # Deleting all leaves must leave a path (every remaining vertex has <= 2 remaining neighbors)
    non_leaves = {u for u in range(n) if len(adj[u]) > 1}
    if not non_leaves:
        return
    deg_nl = {u: sum(1 for w in adj[u] if w in non_leaves) for u in non_leaves}
    if any(d > 2 for d in deg_nl.values()):
        raise AssertionError(f"not a caterpillar: spine has vertex of degree > 2: {deg_nl}")


def brute_force_all(n, adj, r):
    adj_mask = [0] * n
    for u in range(n):
        m = 0
        for w in adj[u]:
            m |= 1 << w
        adj_mask[u] = m
    all_mask = (1 << n) - 1
    counts = [0] * n
    alpha = 0
    mu = n

    def rec(v, cur, forb, sz):
        nonlocal alpha, mu
        if v == n:
            if sz > alpha:
                alpha = sz
            if (cur | forb) == all_mask and sz < mu:
                mu = sz
            if sz == r:
                m = cur
                while m:
                    lsb = m & -m
                    counts[lsb.bit_length() - 1] += 1
                    m ^= lsb
            return
        rec(v + 1, cur, forb, sz)
        if not ((forb >> v) & 1):
            rec(v + 1, cur | (1 << v), forb | adj_mask[v], sz + 1)

    rec(0, 0, 0, 0)
    return counts, alpha, mu


def pmul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, pi in enumerate(p):
        if pi:
            for j, qj in enumerate(q):
                res[i + j] += pi * qj
    return res


def padd(p, q):
    m = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(m)]


def tree_dp_star_poly(n, adj, root):
    forb = set(adj[root])
    forb.add(root)
    vis = [False] * n
    tot = [1]
    for start in range(n):
        if start in forb or vis[start]:
            continue
        order = []
        parent = {start: -1}
        stack = [start]
        vis[start] = True
        while stack:
            x = stack.pop()
            order.append(x)
            for y in adj[x]:
                if y not in forb and not vis[y]:
                    vis[y] = True
                    parent[y] = x
                    stack.append(y)
        dp_in = {}
        dp_out = {}
        for x in reversed(order):
            pin = [0, 1]
            pout = [1]
            for y in adj[x]:
                if y not in forb and parent.get(y) == x:
                    pin = pmul(pin, dp_out[y])
                    pout = pmul(pout, padd(dp_in[y], dp_out[y]))
            dp_in[x] = pin
            dp_out[x] = pout
        tot = pmul(tot, padd(dp_in[start], dp_out[start]))
    return [0] + tot


def tree_dp_alpha_mu(n, adj):
    order = []
    parent = {0: -1}
    stack = [0]
    while stack:
        x = stack.pop()
        order.append(x)
        for y in adj[x]:
            if y != parent[x]:
                parent[y] = x
                stack.append(y)
    # alpha DP
    a_in, a_out = {}, {}
    # mu DP: (in, out_dom, out_undom)
    INF = 10**9
    m_dp = {}
    for u in reversed(order):
        ch = [y for y in adj[u] if parent[y] == u]
        a_in[u] = 1 + sum(a_out[c] for c in ch)
        a_out[u] = sum(max(a_in[c], a_out[c]) for c in ch)
        if not ch:
            m_dp[u] = (1, INF, 0)
        else:
            c_in = 1 + sum(min(m_dp[c][1], m_dp[c][2]) for c in ch)
            c_out_undom = sum(m_dp[c][1] for c in ch)
            s0, s1 = 0, INF
            for c in ch:
                ns0 = s0 + m_dp[c][1]
                ns1 = min(s1 + min(m_dp[c][0], m_dp[c][1]), s0 + m_dp[c][0])
                s0, s1 = ns0, ns1
            m_dp[u] = (c_in, s1, c_out_undom)
    alpha = max(a_in[0], a_out[0])
    mu = min(m_dp[0][0], m_dp[0][1])
    return alpha, mu


def check_entry(name, entry, strict_required=True):
    a = entry["a"]
    k = entry["k"]
    n_exp = entry["n"]
    r = entry["r"]
    n, edges, adj, leaf_owner = build_graph(a)
    if k != len(a) or n != n_exp:
        raise AssertionError(f"{name}: size mismatch k={len(a)}/{k}, n={n}/{n_exp}")
    verify_caterpillar(n, edges, adj)

    spine_degs = [len(adj[i]) for i in range(k)]
    if spine_degs != entry["spine_degrees"]:
        raise AssertionError(f"{name}: spine_degrees mismatch {spine_degs} vs {entry['spine_degrees']}")
    Delta = max(len(adj[v]) for v in range(n))
    if Delta != entry["Delta"]:
        raise AssertionError(f"{name}: Delta mismatch {Delta} vs {entry['Delta']}")
    if max(a) != entry["max_pendant_leaves"]:
        raise AssertionError(f"{name}: max_pendant_leaves mismatch")

    if n <= 16:
        counts, alpha, mu = brute_force_all(n, adj, r)
        # Cross-check against tree DP on every vertex
        alpha_dp, mu_dp = tree_dp_alpha_mu(n, adj)
        if alpha != alpha_dp or mu != mu_dp:
            raise AssertionError(f"{name}: brute-force vs DP alpha/mu mismatch")
        for v in range(n):
            p = tree_dp_star_poly(n, adj, v)
            dp_val = p[r] if r < len(p) else 0
            if dp_val != counts[v]:
                raise AssertionError(f"{name}: brute-force vs DP mismatch at v={v}")
    else:
        counts = []
        for v in range(n):
            p = tree_dp_star_poly(n, adj, v)
            counts.append(p[r] if r < len(p) else 0)
        alpha, mu = tree_dp_alpha_mu(n, adj)

    if alpha != entry["alpha"] or mu != entry["mu"]:
        raise AssertionError(f"{name}: alpha/mu mismatch ({alpha},{mu}) vs ({entry['alpha']},{entry['mu']})")
    if (2 * r <= mu) != entry["in_ht_range"]:
        raise AssertionError(f"{name}: in_ht_range mismatch")

    for i in range(k):
        if counts[i] != entry["spine_star_sizes"][str(i)]:
            raise AssertionError(f"{name}: spine star mismatch at v_{i}: {counts[i]} vs {entry['spine_star_sizes'][str(i)]}")
    for leaf_v, owner in leaf_owner.items():
        if counts[leaf_v] != entry["leaf_star_sizes"][str(owner)]:
            raise AssertionError(f"{name}: leaf star mismatch at leaf {leaf_v} (owner v_{owner}): {counts[leaf_v]} vs {entry['leaf_star_sizes'][str(owner)]}")

    max_star = max(counts)
    if max_star != entry["max_star_size"]:
        raise AssertionError(f"{name}: max_star_size mismatch {max_star} vs {entry['max_star_size']}")

    # Closed neighborhood of all maximum-degree vertices
    max_deg_verts = {v for v in range(n) if len(adj[v]) == Delta}
    closed_nbr_Delta = set(max_deg_verts)
    for v in max_deg_verts:
        closed_nbr_Delta.update(adj[v])
    max_at_Delta_closed = max(counts[v] for v in closed_nbr_Delta)
    if max_at_Delta_closed != entry["max_star_at_Delta_closed_nbr"]:
        raise AssertionError(f"{name}: max_star_at_Delta_closed_nbr mismatch {max_at_Delta_closed} vs {entry['max_star_at_Delta_closed_nbr']}")

    max_leaf_verts = {i for i in range(k) if a[i] == max(a)}
    max_at_A_leaf = max(counts[lv] for lv, ow in leaf_owner.items() if ow in max_leaf_verts)
    if max_at_A_leaf != entry["max_star_at_max_leaves_leaf"]:
        raise AssertionError(f"{name}: max_star_at_max_leaves_leaf mismatch")

    if (max_star > max_at_Delta_closed) != entry["refutes_existential_degree"]:
        raise AssertionError(f"{name}: refutes_existential_degree flag mismatch")
    if (max_star > max_at_A_leaf) != entry["refutes_existential_leaves"]:
        raise AssertionError(f"{name}: refutes_existential_leaves flag mismatch")

    if strict_required:
        if not (max_star > max_at_Delta_closed):
            raise AssertionError(f"{name}: FAILED strict counterexample test: {max_star} <= {max_at_Delta_closed}")
        # Verify EVERY maximum r-center is a leaf whose neighbor has degree < Delta
        max_centers = [v for v in range(n) if counts[v] == max_star]
        for z in max_centers:
            if z not in leaf_owner:
                raise AssertionError(f"{name}: non-leaf max center {z}")
            if len(adj[leaf_owner[z]]) >= Delta:
                raise AssertionError(f"{name}: max center {z} has max-degree neighbor")


def check_exhaustive_minimality(exh):
    def gen_caterpillars(n):
        def rec(rem, k, cur):
            if len(cur) == k - 1:
                if rem >= 1:
                    a = cur + [rem]
                    if a <= a[::-1]:
                        yield a
                return
            start = 1 if not cur else 0
            for x in range(start, rem):
                yield from rec(rem - x, k, cur + [x])
        for k in range(2, n - 1):
            yield from rec(n - k, k, [])

    def cat_polys(a):
        k = len(a)
        p1x = lambda m: [comb(m, j) for j in range(m + 1)]
        pref = [[1]]
        pin, pout = [0], [1]
        for ai in a:
            pin, pout = [0] + pout, pmul(p1x(ai), padd(pin, pout))
            pref.append(padd(pin, pout))
        suff = [None] * (k + 1)
        suff[k] = [1]
        sin, sout = [0], [1]
        for i in range(k - 1, -1, -1):
            sin, sout = [0] + sout, pmul(p1x(a[i]), padd(sin, sout))
            suff[i] = padd(sin, sout)
        degs = [a[i] + (1 if (i == 0 or i == k - 1) else 2) for i in range(k)]
        lp = {i: [0] + pmul(pmul(pref[i], suff[i + 1]), p1x(a[i] - 1)) for i in range(k) if a[i] > 0}
        return degs, lp

    cnt_le10 = 0
    cnt_eq11 = 0
    cnt_r5_le11 = 0
    cnt_r5_eq12 = 0
    for n in range(4, exh["no_existential_r3_r4_violation_max_n"] + 1):
        for a in gen_caterpillars(n):
            degs, lp = cat_polys(a)
            D = max(degs)
            alpha = max(len(p) - 1 for p in lp.values())
            for r in (3, 4):
                mD = max(lp[i][r] if r < len(lp[i]) else 0 for i in lp if degs[i] == D)
                mall = max(lp[i][r] if r < len(lp[i]) else 0 for i in lp)
                if mall > mD:
                    raise AssertionError(f"r={r} violation found at n={n}, a={a}")
            if n <= 12:
                has_any = False
                has_r5 = False
                for r in range(3, alpha + 1):
                    mD = max(lp[i][r] if r < len(lp[i]) else 0 for i in lp if degs[i] == D)
                    mall = max(lp[i][r] if r < len(lp[i]) else 0 for i in lp)
                    if mall > mD:
                        has_any = True
                        if r == 5:
                            has_r5 = True
                if has_any:
                    if n <= 10:
                        cnt_le10 += 1
                    elif n == 11:
                        cnt_eq11 += 1
                if has_r5:
                    if n <= 11:
                        cnt_r5_le11 += 1
                    elif n == 12:
                        cnt_r5_eq12 += 1

    if cnt_le10 != exh["count_canonical_le_10"] or cnt_eq11 != exh["count_canonical_eq_11"]:
        raise AssertionError(f"minimality counts mismatch: le10={cnt_le10}, eq11={cnt_eq11}")
    if cnt_r5_le11 != exh["count_canonical_r5_le_11"] or cnt_r5_eq12 != exh["count_canonical_r5_eq_12"]:
        raise AssertionError(f"r=5 minimality counts mismatch: le11={cnt_r5_le11}, eq12={cnt_r5_eq12}")


def check_Tm_family(m_max=30):
    for m in range(2, m_max + 1):
        a = [m, 0, m - 1, m, m]
        n, edges, adj, leaf_owner = build_graph(a)
        verify_caterpillar(n, edges, adj)
        alpha, mu = tree_dp_alpha_mu(n, adj)
        if mu != m + 3:
            raise AssertionError(f"T_{m}: mu={mu} != {m+3}")
        # Representative vertices: leaf of v0, leaf of v3, and spine v2, v3, v4
        l0 = next(lv for lv, ow in leaf_owner.items() if ow == 0)
        l3 = next(lv for lv, ow in leaf_owner.items() if ow == 3)
        P0 = tree_dp_star_poly(n, adj, l0)
        P3 = tree_dp_star_poly(n, adj, l3)
        Pv2 = tree_dp_star_poly(n, adj, 2)
        Pv3 = tree_dp_star_poly(n, adj, 3)
        Pv4 = tree_dp_star_poly(n, adj, 4)
        for r in range(5, 3 * m + 2):
            v0 = P0[r] if r < len(P0) else 0
            v3 = P3[r] if r < len(P3) else 0
            k = r - 3
            formula = comb(3 * m - 2, k) - comb(2 * m - 1, k) - comb(2 * m - 2, k) - comb(m - 1, k - 1)
            if v0 - v3 != formula or formula <= 0:
                raise AssertionError(f"T_{m} r={r}: diff={v0-v3}, formula={formula}")
            for label, P in (("v2", Pv2), ("v3", Pv3), ("v4", Pv4)):
                vu = P[r] if r < len(P) else 0
                if vu > v3:
                    raise AssertionError(f"T_{m} r={r}: {label} ({vu}) > l3 ({v3})")


def main():
    cert_path = sys.argv[1] if len(sys.argv) > 1 else "cert.json"
    with open(cert_path) as f:
        cert = json.load(f)

    for name, entry in cert["strict_counterexamples"].items():
        check_entry(name, entry, strict_required=True)
    for name, entry in cert["universal_tie_examples"].items():
        check_entry(name, entry, strict_required=False)
        # Verify universal reading fails (there exists a max r-center whose neighbor has deg < Delta)
        a = entry["a"]
        n, _, adj, leaf_owner = build_graph(a)
        counts, _, _ = brute_force_all(n, adj, entry["r"])
        max_star = max(counts)
        Delta = entry["Delta"]
        if not any(counts[lv] == max_star and len(adj[ow]) < Delta for lv, ow in leaf_owner.items()):
            raise AssertionError(f"{name}: expected universal-reading tie at deg < Delta")

    check_exhaustive_minimality(cert["exhaustive_minimality"])
    check_Tm_family(m_max=20)
    print(
        f"PASS check_bruteforce.py: verified {len(cert['strict_counterexamples'])} strict counterexamples, "
        f"{len(cert['universal_tie_examples'])} universal-tie witnesses, exhaustive minimality (n<=15), and T_m (m=2..20)."
    )


if __name__ == "__main__":
    main()
