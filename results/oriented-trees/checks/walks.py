import networkx as nx
from itertools import combinations, product
from collections import Counter

count = Counter()


def paths(g):
    return dict(nx.all_pairs_shortest_path(g))


def test(G, P, z, weak=False):
    count["trees"] += 1
    # For each pair store independent allowed roots, by band component.
    constraints = {(x, y): [] for x in G for y in G if z[x] == z[y]}
    for a, k in combinations(sorted(set(z)), 2):
        for vertices in nx.connected_components(
            G.subgraph(i for i in G if a <= z[i] <= k)
        ):
            if not {a, k} <= {z[i] for i in vertices}:
                continue
            count["band"] += 1
            C = {}
            for side, cut in [(a, k), (k, a)]:
                for comp in nx.connected_components(
                    G.subgraph(i for i in vertices if z[i] != cut)
                ):
                    for v in comp:
                        if z[v] == side:
                            C[v] = (side, min(comp))
            # build incidence via consecutive extreme visits anywhere on paths
            H = nx.Graph()
            words = {}
            for x, y in combinations(C, 2):
                w = []
                for i in P[x][y]:
                    if i in C and (not w or C[i] != w[-1]):
                        w.append(C[i])
                words[x, y] = w
                H.add_edges_from(zip(w, w[1:]))
            assert nx.is_tree(H)
            Q = paths(H)
            for (x, y), word in words.items():
                assert word == Q[C[x]][C[y]]
                count["project"] += 1
                if z[x] == z[y] and C[x] != C[y]:
                    possible = frozenset(
                        o for o in H if len(Q[o][C[x]]) == len(Q[o][C[y]])
                    )
                    for key in [(x, y), (y, x)]:
                        constraints[key].append(((a, k, min(vertices)), possible))

    def extend(d, x, y, v):
        d = d.copy()
        for band, ok in constraints[x, y]:
            if weak and z[v] not in band[:2]:
                continue
            rem = d.get(band, ok) & ok
            if not rem:
                count["conflict"] += 1
                return
            d[band] = rem
        return d

    for v in G:
        for x in G:
            a = z[x]
            if a > z[v]:
                continue
            w = [z[t] for t in P[v][x]]
            hd = max(w[: w.index(a) + 1])
            inside = min(w) >= a
            r = max(w if inside else w[: w.index(a - 1)])
            if hd >= r:
                continue
            for y in G:
                if z[y] != r:
                    continue
                seg = [z[t] for t in P[x][y][1:-1]]
                if a in seg:
                    continue
                # covers any walk avoiding a internally, in either time order
                q = [z[t] for t in P[v][y]]
                assert min(q[: q.index(r) + 1]) == a
                count["move"] += 1
                if r in seg:
                    continue
                low = min(q if max(q) <= r else q[: q.index(r + 1)])
                assert (max(q) <= r and low == a) if inside else low < a
                count["tight_in" if inside else "tight_out"] += 1
        # arbitrary-length paired walks, merging only identical full states
        work = []
        for x, y in combinations(G[v], 2):
            if z[x] != z[y]:
                continue
            count["starts"] += 1
            d = extend({}, x, y, v)
            if d is not None:
                work.append((x, y, d, [(v, v), (x, y)]))
        seen = set()
        while work:
            x, y, d, hist = work.pop()
            key = (x, y, frozenset(d.items()))
            if key in seen:
                continue
            seen.add(key)
            count["states"] += 1
            for i, j in product(G[x], G[y]):
                if z[i] != z[j] or i == j:
                    continue
                e = extend(d, i, j, v)
                if e is None:
                    continue
                if i == v or j == v:
                    if weak:
                        return hist + [(i, j)]
                    raise AssertionError((G.edges, z, hist, i, j))
                work.append((i, j, e, hist + [(i, j)]))


if __name__ == "__main__":
    G = nx.path_graph([3, 2, 1, 0, 4, 5, 6, 7, 8])
    z = [0, 1, 0, -1, 1, 0, -1, 0, 1]
    witness = test(G, paths(G), z, True)
    assert witness
    print("weakened", witness)
    test(G, paths(G), z)
    count.clear()
    for n in range(2, 10):
        for G in nx.nonisomorphic_trees(n):
            P = paths(G)
            E = list(nx.bfs_edges(G, 0))
            for dirs in product([-1, 1], repeat=n - 1):
                z = [0] * n
                for (i, j), d in zip(E, dirs):
                    z[j] = z[i] + d
                test(G, P, z)
        print(n, count, flush=True)
