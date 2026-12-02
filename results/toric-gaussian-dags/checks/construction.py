#!/usr/bin/env python3
"""Check the subdivided graph examples for Misra and Sullivant's Conjecture 6.2.

Part 1 (the witnesses).  Builds the subdivided-and-oriented DAG D for
  * the Heawood graph (n=7, offsets 0,1,3; Hamiltonian cycle = offsets 0,1),
  * the 3x3-grid-minor member (n=9, offsets 0,1,3),
  * the Petersen graph with the stated spanning path,
and checks: acyclic; every pair has at most one simple trek (so Misra-Sullivant
Prop. 2.8 gives toricity); every nonadjacent pair has a d-separator of size <= 1
(moralized ancestral graph); D is not complete; no vertex or edge (the only
cliques: the skeleton is triangle-free, checked) separates the skeleton; no set
of sinks separates it (all subsets enumerated); no sink is adjacent to all other
vertices.  For the n=9 member it checks the 3x3 grid minor branch sets.

Part 2 (small graphs).  Reads the classification program's output for all DAG
classes on <= 5 vertices and lists the toric non-complete classes that fail the
same necessary conditions (no clique separator, no sink-set separator, no
universal sink), i.e. smaller counterexamples, if any.
Usage: construction.py [CLASSIFICATION_OUTPUT_FILE | allsource | k33]
(the last two are corruptions that must exit nonzero)
"""
import itertools, sys, ast


def subdivided(base_edges, source_edges):
    """Vertices: old vertices ('o',x) and midpoints ('m',e). Source-edge midpoints
    point to both ends; other midpoints receive from both ends."""
    E = []
    for e in base_edges:
        x, y = e
        m = ('m', frozenset(e))
        if frozenset(e) in source_edges:
            E += [(m, ('o', x)), (m, ('o', y))]
        else:
            E += [(('o', x), m), (('o', y), m)]
    V = sorted({v for a in E for v in a}, key=repr)
    return V, E


def is_acyclic(V, E):
    indeg = {v: 0 for v in V}
    out = {v: [] for v in V}
    for a, b in E:
        indeg[b] += 1; out[a].append(b)
    st = [v for v in V if indeg[v] == 0]; seen = 0
    while st:
        v = st.pop(); seen += 1
        for w in out[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                st.append(w)
    return seen == len(V)


def trek_counts(V, E):
    """Number of simple collider-free paths for every unordered pair."""
    adj = {v: [] for v in V}
    for a, b in E:
        adj[a].append((b, 'fwd')); adj[b].append((a, 'bwd'))
    cnt = {}

    def dfs(s, v, visited, arrived_fwd):
        for w, d in adj[v]:
            if w in visited:
                continue
            if arrived_fwd and d == 'bwd':
                continue  # v would be a collider
            key = frozenset((s, w))
            cnt[key] = cnt.get(key, 0) + 1
            dfs(s, w, visited | {w}, d == 'fwd')
    for s in V:
        dfs(s, s, {s}, False)
    # each path counted once from each end
    return {k: c // 2 for k, c in cnt.items()}


def und(V, E):
    g = {v: set() for v in V}
    for a, b in E:
        g[a].add(b); g[b].add(a)
    return g


def connected(g, removed):
    rest = [v for v in g if v not in removed]
    if not rest:
        return True
    seen, st = {rest[0]}, [rest[0]]
    while st:
        v = st.pop()
        for w in g[v]:
            if w not in removed and w not in seen:
                seen.add(w); st.append(w)
    return len(seen) == len(rest)


def dsep(V, E, i, j, C):
    par = {v: set() for v in V}
    for a, b in E:
        par[b].add(a)
    A, st = set([i, j, *C]), [i, j, *C]
    while st:
        v = st.pop()
        for p in par[v]:
            if p not in A:
                A.add(p); st.append(p)
    g = {v: set() for v in A}
    for a, b in E:
        if a in A and b in A:
            g[a].add(b); g[b].add(a)
    for v in A:
        for p, q in itertools.combinations(par[v] & A, 2):
            g[p].add(q); g[q].add(p)
    seen, st = {i}, [i]
    while st:
        v = st.pop()
        if v == j:
            return False
        for w in g[v]:
            if w not in seen and w not in C:
                seen.add(w); st.append(w)
    return True


def obstruction(V, E):
    """(complete, clique_separator, sink_separator, universal_sink, triangle_free)."""
    g = und(V, E)
    n = len(V)
    complete = all(len(g[v]) == n - 1 for v in V)
    cliques = [frozenset([v]) for v in V] + [frozenset(e) for e in E]
    tri = any(g[a] & g[b] for a, b in E)
    # all cliques (small graphs may have triangles)
    if not tri:
        allcl = cliques  # triangle-free: the cliques are vertices and edges
    else:
        assert n <= 8
        allcl = [frozenset(C) for k in range(1, n + 1) for C in itertools.combinations(V, k)
                 if all(b in g[a] for a, b in itertools.combinations(C, 2))]
    clique_sep = any(not connected(g, C) for C in allcl)
    sinks = [v for v in V if all(b == v for a, b in E if v in (a, b))]
    sink_sep = any(not connected(g, set(S)) and n - len(S) >= 2
                   for k in range(len(sinks) + 1) for S in itertools.combinations(sinks, k))
    universal = any(len(g[s]) == n - 1 for s in sinks)
    return complete, clique_sep, sink_sep, universal, not tri, sinks


def witness(name, base_edges, source_edges, grid=None):
    V, E = subdivided(base_edges, source_edges)
    assert is_acyclic(V, E), name
    tc = trek_counts(V, E)
    assert max(tc.values()) == 1, (name, max(tc.values()))
    g = und(V, E)
    bad = 0
    for i, j in itertools.combinations(V, 2):
        if j in g[i]:
            continue
        if not (dsep(V, E, i, j, ()) or any(dsep(V, E, i, j, (k,)) for k in V if k not in (i, j))):
            bad += 1
    assert bad == 0, (name, bad)
    complete, csep, ssep, univ, trifree, sinks = obstruction(V, E)
    assert trifree and not complete and not csep and not ssep and not univ, (name, complete, csep, ssep, univ)
    print(f"{name}: |V|={len(V)} |E|={len(E)} acyclic=1 max_treks_per_pair=1 "
          f"trek_pairs={len(tc)} sep<=1=1 triangle_free=1 complete=0 clique_sep=0 "
          f"sink_sep=0 (all {2**len(sinks)} sink subsets) universal_sink=0 sinks={len(sinks)}")
    return V, E


def circulant(n, offs):
    base = [(('A', i), ('B', (i + o) % n)) for i in range(n) for o in offs]
    assert len(set(frozenset(e) for e in base)) == len(base)
    cyc = {frozenset(e) for e in base if (e[1][1] - e[0][1]) % n in (offs[0] % n, offs[1] % n)}
    return base, cyc


def corrupt(mode):
    """Each corruption must make the run fail."""
    if mode == "allsource":   # Example 2.9 orientation: every midpoint a source
        b, c = circulant(7, (0, 1, 3)); witness("Heawood, all midpoints sources", b, {frozenset(e) for e in b})
    if mode == "k33":         # girth-4 base: K_{3,3} = circulant(3; 0,1,2)
        b, c = circulant(3, (0, 1, 2)); witness("K33", b, c)


def main():
    if len(sys.argv) > 1 and sys.argv[1] in ("allsource", "k33"):
        corrupt(sys.argv[1]); return
    # Heawood
    b, c = circulant(7, (0, 1, 3)); witness("Heawood n=7 t=3", b, c)
    # grid-minor member k=3: n=9, t=3
    k = 3
    b, c = circulant(k * k, (0, 1, k)); V, E = witness(f"grid member n={k*k} t={k}", b, c)
    g = und(V, E)
    br = {}
    for i in range(k * k):
        s = {('o', ('A', i)), ('o', ('B', i))}
        for o in (0, 1, k):
            s.add(('m', frozenset((('A', i), ('B', (i + o) % (k * k))))))
        br[i] = s
    assert all(not (br[x] & br[y]) for x, y in itertools.combinations(br, 2))
    for i, s in br.items():
        sub = {v: g[v] & s for v in s}
        assert connected(sub, set())
    def touch(x, y):
        return any(w in br[y] for v in br[x] for w in g[v])
    for a in range(k):
        for bb in range(k):
            i = a * k + bb
            if bb + 1 < k: assert touch(i, i + 1)
            if a + 1 < k: assert touch(i, i + k)
    print(f"grid member n={k*k}: {k}x{k} grid minor branch sets disjoint, connected, adjacent: ok")
    # Petersen
    base = [(('u', i), ('u', (i + 1) % 5)) for i in range(5)] + \
           [(('v', i), ('v', (i + 2) % 5)) for i in range(5)] + \
           [(('u', i), ('v', i)) for i in range(5)]
    path = [('u', 0), ('u', 1), ('u', 2), ('u', 3), ('u', 4), ('v', 4), ('v', 2), ('v', 0), ('v', 3), ('v', 1)]
    src = {frozenset(e) for e in zip(path, path[1:])}
    assert src <= {frozenset(e) for e in base} and len(src) == 9
    witness("Petersen", base, src)

    if len(sys.argv) > 1:
        found = 0
        tot = 0
        for line in open(sys.argv[1]):
            if not line.startswith("n=") or "toric=1" not in line:
                continue
            n = int(line.split()[0][2:])
            Es = ast.literal_eval(line.split(" E=")[1].split(" gens=")[0])
            V = list(range(1, n + 1))
            complete, csep, ssep, univ, _, _ = obstruction(V, Es)
            tot += 1
            if not complete and not csep and not ssep and not univ:
                found += 1
                print(f"small toric class with none of the three last steps: n={n} E={Es}")
        assert (tot, found) == (156, 0), (tot, found)
        print(f"small-graph screen: {tot} toric classes on <=5 vertices, {found} fail all three necessary conditions")


main()
