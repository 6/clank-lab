from itertools import product, combinations_with_replacement
import networkx as nx
from collections import Counter

counts = Counter()
for p in [2, 3, 5]:
    labels = frozenset(product(range(p), repeat=2))
    lines = {
        frozenset((x, y) for x, y in labels if (a * x + b * y - c) % p == 0)
        for a, b, c in product(range(p), repeat=3)
        if a or b
    }
    options = list(lines) + [frozenset([i]) for i in labels]

    def difference(F):
        x, y = next(iter(F))
        return frozenset(((a - x) % p, (b - y) % p) for a, b in F)

    # proper fibres only, because a full fibre forces constant evaluation
    for m in range(2, 5 if p < 5 else 6):
        for fam in combinations_with_replacement(options, m):
            if frozenset.union(*fam) != labels:
                continue
            counts["covers" + str(p)] += 1

            # each triple must admit one output containing the entire sumset
            def admissible(x, y, z):
                vals = frozenset(
                    ((a - c + e) % p, (b - d + f) % p)
                    for (a, b), (c, d), (e, f) in product(x, y, z)
                )
                return any(vals <= w for w in fam)

            # If one fibre is a singleton and a line exists, mixtures might
            # still pass these tests. Minimality requires no proper closed cover.
            if not all(admissible(*t) for t in product(fam, repeat=3)):
                continue
            ds = {difference(x) for x in fam}
            if len(ds) > 1:
                # lines form a compulsory proper closed subcover
                sub = [x for x in fam if len(x) == p]
                assert frozenset.union(*sub) == labels and len(sub) < m
                counts["nonminimal"] += 1
            else:
                counts["uniform"] += 1
# enumerate possible binary trace functions, including asymmetric ones,
# consistent with incidence and excluding opposite arrows
for n in range(2, 7):
    for G in nx.nonisomorphic_trees(n):
        D = dict(nx.all_pairs_shortest_path_length(G))
        maps = {(x, x): x for x in G}
        pairs = sorted(
            (D[x][y], x, y) for x in G for y in G if x != y and D[x][y] % 2 == 0
        )

        def solve(j):
            if j == len(pairs):
                counts["traces"] += 1
                roots = [
                    o for o in G if all(maps[o, x] == o for x in G if D[o][x] == 2)
                ]
                assert roots
                for o in roots:
                    for (x, y), w in maps.items():
                        if D[o][y] <= D[o][x] + 2:
                            assert D[o][w] <= D[o][x]
                        else:
                            assert D[o][w] <= D[o][y] - 2
                return
            d, x, y = pairs[j]
            for w in G:
                if D[x][w] % 2:
                    continue
                if any(
                    maps[a, b] not in G[w]
                    for a, b in product(G[x], G[y])
                    if (a, b) in maps
                ):
                    continue
                if d == 2 and w != x:
                    (c,) = set(G[x]) & set(G[y])
                    if any(maps.get((c, b), c) != c for b in G[x] if b != c):
                        continue
                maps[x, y] = w
                solve(j + 1)
                del maps[x, y]

        if len(pairs) <= 10:
            solve(0)
        else:
            counts["skipped_shapes"] += 1
print(counts)
