#!/usr/bin/env python3
"""Exact checker for the Gaussian DAG toricity criterion.

For every isomorphism class of DAG on 1..N vertices:
  * I_G is computed in Singular as the saturation of the local-Markov minors
    det Sigma_{pa(j)+i, pa(j)+j} (i<j, i not in pa(j)) by prod det Sigma_{pa(j)}
    (exact by the regression argument in the accompanying checker guide; uses neither the
    trek rule nor d-separation), reduced Groebner basis in dp order.
    (D) Cross-check: where it finishes in time, eliminating (omega, lambda)
    from the original Sigma = (I-L)^{-T} D (I-L)^{-1} gives the same ideal.
  * Toric (Misra-Sullivant convention: monomials allowed for structural zeros)
    is decided by binomiality of the reduced Groebner basis (Eisenbud-Sturmfels,
    Binomial ideals, Prop. 1.1 and Cor. 2.6; I_G is prime).
  * The shortest-trek ideal ST_G is computed by elimination when every pair with
    a trek has a unique shortest simple trek, and compared with I_G.
  * Minimal d-separator sizes are computed with the moralized-ancestral-graph
    criterion (not by path enumeration).
Asserts, per DAG:
  (A) toric  <=>  every nonadjacent pair has a d-separator of size <= 1;
  (B) toric  <=>  ST_G is defined and I_G == ST_G        (Conjecture 6.1);
  (C) the degree-one elements of the reduced basis are exactly the sigma_ij
      with no simple trek (structural zeros).
Usage: classification.py SINGULAR_BINARY MAX_VERTICES [ELIM_TIMEOUT_SECONDS [CORRUPTION]]
"""
import itertools, subprocess, sys, re, tempfile, os

SING = sys.argv[1]
NMAX = int(sys.argv[2])
ELIM_TIMEOUT = int(sys.argv[3]) if len(sys.argv) > 3 else 60
# Corruptions (each must make the run fail): 'sep2' accepts separators of size 2;
# 'longest' builds psi from a longest instead of the shortest trek.
CORRUPT = sys.argv[4] if len(sys.argv) > 4 else ''


def iso_classes(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    perms = list(itertools.permutations(range(n)))
    seen, reps = set(), []
    for mask in range(1 << len(pairs)):
        E = [pairs[k] for k in range(len(pairs)) if mask >> k & 1]
        canon = min(tuple(sorted((p[a], p[b]) for a, b in E)) for p in perms)
        if canon not in seen:
            seen.add(canon)
            reps.append(E)
    return reps


def simple_treks(n, E, i, j):
    """All simple collider-free paths i..j, as (top, frozenset(edges))."""
    adj = {v: [] for v in range(n)}
    for a, b in E:
        adj[a].append((b, (a, b), 'out'))  # traverse a->b forwards
        adj[b].append((a, (a, b), 'in'))   # traverse b<-a backwards
    out = []

    def dfs(v, visited, edges, last_dir):
        if v == j:
            out.append(list(edges))
            return
        for w, e, d in adj[v]:
            if w in visited:
                continue
            # last_dir 'out' means we arrived at v along a->v (forward);
            # leaving backwards (w->v) then makes v a collider.
            if last_dir == 'out' and d == 'in':
                continue
            dfs(w, visited | {w}, edges + [e], d)

    if i == j:
        return [(i, frozenset())]
    dfs(i, {i}, [], None)
    res = []
    for edges in out:
        heads = {b for a, b in edges}
        tails = {a for a, b in edges}
        top = [v for v in tails if v not in heads]
        assert len(top) == 1
        res.append((top[0], frozenset(edges)))
    return res


def ancestors(n, E, S):
    par = {v: set() for v in range(n)}
    for a, b in E:
        par[b].add(a)
    res, stack = set(S), list(S)
    while stack:
        v = stack.pop()
        for p in par[v]:
            if p not in res:
                res.add(p)
                stack.append(p)
    return res


def dsep(n, E, i, j, C):
    """Lauritzen's criterion: moralize the ancestral set of {i,j} u C."""
    A = ancestors(n, E, {i, j} | set(C))
    und = {v: set() for v in A}
    par = {v: set() for v in A}
    for a, b in E:
        if a in A and b in A:
            und[a].add(b); und[b].add(a); par[b].add(a)
    for v in A:
        for p, q in itertools.combinations(par[v], 2):
            und[p].add(q); und[q].add(p)
    seen, stack = {i}, [i]
    while stack:
        v = stack.pop()
        if v == j:
            return False
        for w in und[v]:
            if w not in seen and w not in C:
                seen.add(w); stack.append(w)
    return True


def min_sep(n, E, i, j):
    others = [v for v in range(n) if v not in (i, j)]
    for k in range(len(others) + 1):
        for C in itertools.combinations(others, k):
            if dsep(n, E, i, j, C):
                return k
    return None


def sname(i, j):
    i, j = min(i, j), max(i, j)
    return f"s{i+1}{j+1}"


def st_part(n, E, psi):
    lam = [f"l{a+1}{b+1}" for a, b in E]
    sv = [sname(i, j) for i in range(n) for j in range(i, n)]
    par2 = [f"a{v+1}" for v in range(n)] + lam
    return "\n".join(
        [f"ring R2 = 0,({','.join(par2 + sv)}),dp;", "ideal I2;"]
        + [f"I2 = I2 + ({sname(i,j)} - ({psi[(i,j)]}));"
           for i in range(n) for j in range(i, n)]
        + [f"ideal J2 = eliminate(I2, {'*'.join(par2)});",
           "setring S;",
           "ideal H = std(imap(R2,J2));",
           'print("STEQ " + string((size(reduce(H,G))==0) && (size(reduce(G,H))==0)));'])


def sat_part(n, E):
    """I_G = <(|pa j|+1)-minors of Sigma_{pa(j)+i, pa(j)+j}, i<j, i not in pa(j)>
    saturated by prod_j det Sigma_{pa(j),pa(j)}  (regression argument; see README)."""
    sv = [sname(i, j) for i in range(n) for j in range(i, n)]
    pa = {j: sorted(a for a, b in E if b == j) for j in range(n)}

    def det(rows, cols):
        k = len(rows)
        if k == 0:
            return "1"
        ent = ",".join(sname(r, c) for r in rows for c in cols)
        return f"det(matrix(ideal({ent}),{k},{k}))"
    L = [f"ring S = 0,({','.join(sv)}),dp;", "option(redSB); option(redTail);", "ideal J = 0;"]
    for j in range(n):
        for i in range(j):
            if i not in pa[j]:
                L.append(f"J = J + {det(pa[j] + [i], pa[j] + [j])};")
    L.append("J = std(J);")
    for j in range(n):
        if pa[j]:
            L.append(f"J = sat(J, {det(pa[j], pa[j])});")
    L += ["ideal G = std(J);"]
    return "\n".join(L)


def print_part():
    return "\n".join(['print("NGENS " + string(size(G)));',
        "int t; for (t=1; t<=size(G); t++) { print(\"GEN \" + string(size(G[t])) + \" \" + string(G[t])); }"])


def elim_part(n, E):
    """Cross-check: eliminate (omega, lambda) from Sigma = (I-L)^{-T} D (I-L)^{-1}."""
    lam = [f"l{a+1}{b+1}" for a, b in E]
    om = [f"w{v+1}" for v in range(n)]
    sv = [sname(i, j) for i in range(n) for j in range(i, n)]
    par = om + lam
    return "\n".join(
        [f"ring R = 0,({','.join(par + sv)}),dp;",
         f"matrix Lm[{n}][{n}];", f"matrix D[{n}][{n}];"]
        + [f"Lm[{a+1},{b+1}] = l{a+1}{b+1};" for a, b in E]
        + [f"D[{v+1},{v+1}] = w{v+1};" for v in range(n)]
        + [f"matrix Id[{n}][{n}];"]
        + [f"Id[{v+1},{v+1}] = 1;" for v in range(n)]
        + ["matrix M = Id;", "matrix P = Id;"]
        # (I-L)^{-1} = I + L + ... + L^{n-1} for nilpotent L
        + [f"int k; for (k=1; k<{n}; k++) {{ P = P*Lm; M = M + P; }}",
           "matrix Sig = transpose(M)*D*M;",
           "ideal I;"]
        + [f"I = I + ({sname(i,j)} - Sig[{i+1},{j+1}]);"
           for i in range(n) for j in range(i, n)]
        + [f"ideal JE = eliminate(I, {'*'.join(par)});",
           "setring S;",
           "ideal GE = std(imap(R,JE));",
           'print("ELIMEQ " + string((size(reduce(GE,G))==0) && (size(reduce(G,GE))==0)));'])


def run(script, timeout):
    with tempfile.NamedTemporaryFile("w", suffix=".sing", delete=False) as f:
        f.write('LIB "elim.lib";\n' + script + "\nquit;\n")
        fn = f.name
    try:
        r = subprocess.run([SING, "-q", "--no-rc", fn], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    finally:
        os.unlink(fn)
    assert "error" not in r.stdout + r.stderr and r.returncode == 0, (r.stdout, r.stderr)
    return r.stdout


def main():
    total = 0
    toric_count = 0
    elim_ok = 0
    for n in range(1, NMAX + 1):
        for E in iso_classes(n):
            Eset = set(E) | {(b, a) for a, b in E}
            # shortest-trek data
            psi, defined, zeros = {}, True, set()
            for i in range(n):
                for j in range(i, n):
                    T = simple_treks(n, E, i, j)
                    # distinct treks have distinct edge sets
                    assert len({e for _, e in T}) == len(T)
                    if not T:
                        psi[(i, j)] = "0"; zeros.add(sname(i, j)); continue
                    m = min(len(e) for _, e in T)
                    S = [(t, e) for t, e in T if len(e) == m]
                    if CORRUPT == 'longest':
                        S = S + sorted(T, key=lambda x: -len(x[1]))[:1]
                        S = S[-1:] if len(S) == 2 else S
                    if len(S) > 1:
                        defined = False
                    t, e = S[0]
                    psi[(i, j)] = "*".join([f"a{t+1}"] + [f"l{x+1}{y+1}" for x, y in sorted(e)])
            seps = {}
            for i in range(n):
                for j in range(i + 1, n):
                    if (i, j) not in Eset:
                        seps[(i, j)] = min_sep(n, E, i, j)
            crit = all(k <= (2 if CORRUPT == 'sep2' else 1) for k in seps.values())
            out = run(sat_part(n, E) + "\n" + print_part() + "\n"
                      + (st_part(n, E, psi) if defined else ""), 3600)
            assert out is not None, E
            eo = run(sat_part(n, E) + "\n" + elim_part(n, E), ELIM_TIMEOUT)
            if eo is None:
                elim = "timeout"
            else:
                assert re.search(r"^ELIMEQ 1$", eo, re.M), (E, eo)    # (D)
                elim = "agrees"
            gens = re.findall(r"^GEN (\d+) (.*)$", out, re.M)
            count = re.search(r"^NGENS (\d+)$", out, re.M)
            assert count and len(gens) == int(count.group(1)), (E, out)
            if gens == [] or (len(gens) == 1 and gens[0][1] == "0"):
                gens = []
            toric = all(int(s) <= 2 for s, _ in gens)
            mono = {g for s, g in gens if int(s) == 1}
            assert mono == zeros, (E, mono, zeros)               # (C)
            steq = re.search(r"^STEQ (\d)", out, re.M)
            assert not defined or steq is not None, (E, out)
            st_ok = defined and steq.group(1) == "1"
            assert toric == crit, (E, gens, seps)                 # (A)
            assert toric == st_ok, (E, toric, defined, steq)      # (B)
            total += 1
            toric_count += toric
            print(f"n={n} E={[(a+1,b+1) for a,b in E]} gens={len(gens)} "
                  f"toric={int(toric)} sep<=1={int(crit)} st_defined={int(defined)} "
                  f"IG=STG={int(st_ok)} maxsep={max(seps.values(), default=0)} elim={elim}")
            elim_ok += elim == "agrees"
    print(f"TOTAL {total} DAG classes, {toric_count} toric; all assertions (A) (B) (C) passed; "
          f"(D) omega-elimination agreed on {elim_ok}, timed out (limit {ELIM_TIMEOUT}s) on {total-elim_ok}")


main()
