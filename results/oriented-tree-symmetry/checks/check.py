# Standalone exact spot checks for total symmetry on finite oriented trees
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from pathlib import Path

import networkx as nx

from figure import drawing

# Counts are cumulative for the small trees and reset for each branching tree.
cnt = Counter()


def pairs(A, B):
    return product(A, B)


def diag(A):
    return frozenset((x, x) for x in A)


def compose(R, S):
    return frozenset((x, z) for x, y in R for u, z in S if y == u)


def total(A, B, R):
    return {x for x, y in R} == A and {y for x, y in R} == B


def contains(F, R):
    return any(R <= S for S in F)


# inclusion-maximal endpoint relations by extending words on the right
def words(V, steps):
    tab = defaultdict(set)
    Q = deque()
    for A in V:
        tab[A, A].add(diag(A))
        Q.append((A, A, diag(A)))
    out = defaultdict(list)
    for A, B, R in steps:
        out[A].append((B, R))
    while Q:
        A, B, R = Q.popleft()
        if R not in tab[A, B]:
            continue
        for C, S in out[B]:
            P = compose(R, S)
            F = tab[A, C]
            if not contains(F, P):
                F.difference_update({Y for Y in F if Y <= P})
                F.add(P)
                Q.append((A, C, P))
    return tab


def check(G, h, f, L):
    """Compare full and restricted walk relations in order of increasing height."""
    cnt["distinct strong-list systems"] += 1

    def level(A):
        return h[next(iter(A))]

    def closed(A):
        return all(f[x, y] in A for x, y in pairs(A, A))

    def comps(a, b):
        return list(
            nx.connected_components(G.subgraph([x for x in G if a <= h[x] <= b]))
        )

    def band(A):
        return set(map(h.get, A))

    def jumps(V, a, b, k):
        D = comps(a, b)
        I = {A: {i for i, C in enumerate(D) if C & A} for A in V if level(A) == k}
        for A, B in pairs(I, I):
            if (
                len(I[A]) < 2
                or I[A] != I[B]
                or any(not {a, b} <= band(D[i]) for i in I[A])
            ):
                continue
            R = frozenset(
                (x, y)
                for x, y in pairs(A, B)
                if any(x in D[i] and y in D[i] for i in I[A])
            )
            yield A, B, R

    # Keys include both end lists, so the component is implicit.
    tables = {}
    for d in range(max(h.values()) + 1):
        for l in range(max(h.values()) + 1 - d):
            u = l + d
            for K in comps(l, u):
                V = [A for A in L if A <= K]
                if not V:
                    continue
                E = []
                for A, B in pairs(V, V):
                    R = frozenset((x, y) for x, y in pairs(A, B) if G.has_edge(x, y))
                    if total(A, B, R):
                        E.append((A, B, R))
                cnt["ordinary"] += len(E)
                for a, b in combinations(range(l, u + 1), 2):
                    J = list(jumps(V, a, b, a)) + list(jumps(V, a, b, b))
                    if not J:
                        continue
                    W = [A for A in V if a <= level(A) <= b]
                    O = words(
                        W,
                        [
                            (A, B, R)
                            for A, B, R in E
                            if A in W and B in W and abs(level(A) - level(B)) == 1
                        ],
                    )
                    for A, B, R in J:
                        cnt["jump"] += 1
                        cnt["nondiagonal jump"] += R != diag(A)
                        assert total(A, B, R)
                        assert all(
                            (f[x, z], f[y, w]) in R for (x, y), (z, w) in pairs(R, R)
                        )
                        assert any(
                            contains([compose(compose(S, P), T)], R)
                            for C, D, P in J
                            if level(C) != level(A)
                            for S in O[A, C]
                            for T in O[D, B]
                        )
                    E.extend(J)
                F = words(V, E)
                for A in V:
                    # Any valid partition must identify these endpoints.
                    blocks = nx.Graph()
                    blocks.add_nodes_from(A)
                    for R in F[A, A]:
                        blocks.add_edges_from(R)
                    while True:
                        parts = list(nx.connected_components(blocks))
                        for D in parts:
                            blocks.add_edges_from((x, f[x, y]) for x, y in pairs(D, D))
                        if len(parts) == nx.number_connected_components(blocks):
                            break
                    assert len(parts) > 1 and all(map(closed, parts))
                    cnt["return lists"] += 1
                    cnt["nonidentity return lists"] += any(
                        R != diag(A) for R in F[A, A]
                    )
                for (A, B), rels in F.items():
                    tables[l, u, A, B] = rels
                if d == 0 or not {l, u} <= band(K):
                    continue
                for a, b, k in [(l + 1, u, u), (l, u - 1, l)]:
                    for C in comps(a, b):
                        if k not in band(C) or not C <= K:
                            continue
                        small = [A for A in V if A <= C]
                        for A, B in pairs(small, small):
                            for R in F[A, B]:
                                assert contains(tables[a, b, A, B], R)
                                cnt["fold"] += 1
                                cnt["fold different lists"] += A != B
                                cnt["fold nondiagonal"] += R != diag(A)


def strong(A, f):
    for x in A:
        S = {x}
        while True:
            T = S | {f[y, z] for y in S for z in A}
            if not T <= A:
                return False
            if T == S:
                break
            S = T
        if S != A:
            return False
    return True


def systems(G, h, ops):
    """Once the lists are known, only products inside each list matter."""
    levels = [tuple(x for x in G if h[x] == i) for i in range(max(h.values()) + 1)]
    # size 2 cannot be strong by commutativity and idempotence
    cand = [
        frozenset(A)
        for D in levels
        for n in range(3, len(D) + 1)
        for A in combinations(D, n)
    ]
    seen = set()
    for f in ops:
        cnt["maps"] += 1
        L = tuple(A for A in cand if strong(A, f))
        if not L:
            continue
        cnt["nonempty systems"] += 1
        key = tuple(tuple(f[x, y] for x, y in combinations(sorted(A), 2)) for A in L)
        if (L, key) in seen:
            continue
        seen.add((L, key))
        check(G, h, f, L)


def maps(G, h):
    """Enumerate tables, recording signed adjacency requirements in both directions."""
    # Off-level pairs can always output their lower argument.
    e = [(x, y) if h[x] < h[y] else (y, x) for x, y in G.edges]

    def p(x, y):
        return (min(x, y), max(x, y))

    req = defaultdict(set)
    for (x, y), (z, w) in pairs(e, e):
        if h[x] == h[z]:
            req[p(x, z)].add((p(y, w), 1))
            req[p(y, w)].add((p(x, z), -1))
    f = {(x, x): x for x in G}
    L = sorted(
        [q for q in combinations(sorted(G), 2) if h[q[0]] == h[q[1]]],
        key=lambda q: -len(req[q]),
    )

    def dfs(i):
        if i == len(L):
            # Recheck all equal-level arc pairs directly at each leaf.
            assert all(
                (f[x, z], f[y, w]) in e
                for (x, y), (z, w) in pairs(e, e)
                if h[x] == h[z]
            )
            yield f
            return
        a, b = L[i]
        for v in G:
            if all(
                G.has_edge(v, f[r]) and h[f[r]] == h[v] + s
                for r, s in req[a, b]
                if r in f
            ):
                f[a, b] = f[b, a] = v
                yield from dfs(i + 1)
                del f[a, b], f[b, a]

    yield from dfs(0)


def exhaust():
    for n in range(3, 8):
        for G in nx.nonisomorphic_trees(n):
            e = list(nx.bfs_edges(G, 0))
            for t in product([-1, 1], repeat=n - 1):
                h = {0: 0}
                for (x, y), s in zip(e, t):
                    h[y] = h[x] + s
                h = {x: y - min(h.values()) for x, y in h.items()}
                width = max(Counter(h.values()).values())
                if width < 3 or width > (4 if n <= 5 else 3):
                    continue
                cnt["oriented inputs"] += 1
                systems(G, h, maps(G, h))
        print(n, dict(cnt), flush=True)


def sample(heights, branch, *, illustrated=False):
    G = nx.Graph()
    h = {}
    pos = {}
    node = {}
    for j, k in enumerate(heights):
        for word in product(range(3), repeat=sum(i <= j for i in branch)):
            x = len(h)
            node[j, word] = x
            h[x] = k
            pos[x] = j, word
            G.add_node(x)
            if j:
                G.add_edge(x, node[j - 1, word[:-1] if j in branch else word])

    def mult(x, y):
        if h[x] != h[y]:
            return x if h[x] < h[y] else y
        i, w = pos[x]
        j, v = pos[y]
        if i > j:
            return mult(y, x)
        word = tuple(a if (a - b) % 3 in (0, 1) else b for a, b in zip(w, v))
        return node[i, word]

    f = {(x, y): mult(x, y) for x, y in pairs(G, G)}
    e = [(x, y) if h[x] < h[y] else (y, x) for x, y in G.edges]
    assert all(f[x, x] == x and f[x, y] == f[y, x] for x, y in pairs(G, G))
    assert all((f[x, z], f[y, w]) in e for (x, y), (z, w) in pairs(e, e))
    if illustrated:
        assert Path(__file__).with_name("tree.svg").read_text() == drawing(h, e), (
            "figure differs from the computed tree"
        )
    cnt.clear()
    systems(G, h, [f])
    print(len(G), heights, branch, dict(cnt), flush=True)

    return cnt.copy()


def main():
    if not __debug__:
        raise SystemExit("Checks require assertions. Run Python without optimization.")
    exhaust()
    assert (
        cnt["oriented inputs"],
        cnt["maps"],
        cnt["nonempty systems"],
        cnt["distinct strong-list systems"],
        cnt["jump"],
    ) == (480, 43374, 14386, 6050, 24)
    totals = Counter()
    totals.update(sample([0, 1, 2, 3, 4], [1, 3], illustrated=True))
    totals.update(sample([0, 1, 2, 1, 2, 3, 4], [1, 5]))
    totals.update(sample([4, 3, 2, 3, 2, 1, 0], [1, 5]))
    totals.update(sample([0, 1, 2, 3, 2, 1, 0], [1]))
    totals.update(sample([0, 1, 2, 3, 4, 5], [3, 4]))
    totals.update(sample([0, 1, 2, 3, 4, 5], [2, 4]))
    assert (totals["maps"], totals["jump"], totals["fold"], totals["return lists"]) == (
        6,
        2268,
        1887,
        386,
    )
    assert (
        totals["nondiagonal jump"],
        totals["fold different lists"],
        totals["nonidentity return lists"],
    ) == (1717, 1554, 24)
    print("Branching examples:", dict(totals))


if __name__ == "__main__":
    main()
