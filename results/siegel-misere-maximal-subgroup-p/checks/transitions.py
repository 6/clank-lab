"""Check all misère sums by closing the finite set of transition pairs."""
import json
import sys
from pathlib import Path

# A, B, N, C, D, F, X. Each tuple is an option given as a sum of generators.
A, B, N, C, D, F, X = range(7)
OPTIONS = [
    [()],
    [(), (A,)],
    [(), (A,), (B,)],
    [(B,)],
    [(A,), (C,)],
    [(), (A,), (B,), (N,)],
    [(A,), (B,B,N), (N,D), (A,F), (D,F), (B,F,F), (F,F,F)],
]


def check(path):
    cert = json.loads(path.read_text())
    actions, losing = cert["actions"], set(cert["p"])
    n = len(actions)
    assert n == 56 and all(len(row) == 7 for row in actions)
    assert all(0 <= y < n for row in actions for y in row)
    assert losing <= set(range(n))
    for row in actions:
        for i in range(7):
            for j in range(i):
                assert actions[row[i]][j] == actions[row[j]][i], "generators must commute"

    def apply(x, word):
        for g in word:
            x = actions[x][g]
        return x

    # Commutation and reachability give an exact commutative monoid action.
    words = {0: ()}
    queue = [0]
    for x in queue:
        for i, y in enumerate(actions[x]):
            if y not in words:
                words[y] = words[x] + (i,)
                queue.append(y)
    assert len(words) == n
    table = [[apply(x, words[y]) for y in range(n)] for x in range(n)]
    signatures = {tuple(z in losing for z in row) for row in table}
    assert len(signatures) == n, "indistinguishability reduction failed"

    # Pair for G is (image of G, set of images of its immediate moves).
    # In G + g a move is either in G or in the extra generator.
    moves = [[apply(0, w) for w in options] for options in OPTIONS]
    root = (0, frozenset())
    frontier, seen = [root], {root}
    for x, children in frontier:
        assert (x in losing) == (bool(children) and losing.isdisjoint(children)), "misère recursion failed"
        for i, row in enumerate(moves):
            after = {actions[y][i] for y in children}
            after.update(table[x][z] for z in row)
            pair = actions[x][i], frozenset(after)
            if pair not in seen:
                seen.add(pair)
                frontier.append(pair)

    e = apply(0, (X,X))
    assert table[e][e] == e
    ideals = [frozenset(row) for row in table]
    group = {x for x in range(n) if ideals[e] == ideals[x]}
    assert len(group) == 4 and group.isdisjoint(losing), "subgroup must have four N-positions"
    print(f"transitions={len(seen)} quotient={n} P={len(losing)} e={e} subgroup={sorted(group)}")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
