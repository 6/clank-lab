"""Count cyclic edge orders of K6 by Zixuan He's subset recurrence."""

from functools import lru_cache
from itertools import combinations

vertices = range(1, 7)
edges = frozenset(combinations(vertices, 2))
triangles = [((i, j), (j, k), (i, k)) for i, j, k in combinations(vertices, 3)]


@lru_cache(maxsize=None)
def completions(used):
    """Number of ways to finish any legal prefix with this set of edges."""
    if used == edges:
        return 1
    choices = edges - used
    for triangle in triangles:
        seen = used.intersection(triangle)
        if len(seen) == 1:
            # The cyclic predecessor of the first edge must come third.
            first, = seen
            predecessor = triangle[triangle.index(first) - 1]
            choices = choices.difference([predecessor])
    return sum(completions(used | {edge}) for edge in choices)


if __name__ == "__main__":
    fixed = completions(frozenset({(1, 2)}))
    total = completions(frozenset())
    print(f"f({{12}}) = {fixed:,}")
    print(f"|X_6| = {total:,}")
    if fixed != 281_232 or total != 4_218_480 or total != len(edges) * fixed:
        raise SystemExit("K6 count or rotation check failed")
