"""Check the bounded-decrease recursion against physical permutations."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations


@lru_cache(maxsize=16384)
def west(p):
    if not p:
        return ()
    largest = max(p)
    cut = p.index(largest)
    return west(p[:cut]) + west(p[cut + 1:]) + (largest,)


def avoids_231(p):
    return all(c > a or b < a for a, b, c in combinations(p, 3))


def avoids_4321(p):
    return not any(a > b > c > d for a, b, c, d in combinations(p, 4))


def longest_decrease(p):
    lengths = []
    for i, v in enumerate(p):
        lengths.append(1 + max((lengths[j] for j in range(i) if p[j] > v), default=0))
    return max(lengths, default=0)


def forest_size(p):
    roots = []
    for i, v in enumerate(p):
        if i and p[i - 1] < v:
            if len(roots) < 2 or any(r > v for r in roots[-2:]):
                return 0
            del roots[-2:]
        roots.append(v)
    return len(roots)


def split_counts(n, j, table):
    counts = Counter()
    for l in range(n):
        for h, left in table[j, l].items():
            if l and h < 2:
                continue
            after_max = h - 1 if l else 1
            for k, right in table[j - 1, n - 1 - l].items():
                counts[after_max + k] += left * right
    return counts


def main():
    table = {(j, 0): {0: 1} for j in range(4)}
    # Independent coefficients of t+A=(1+tA)^2, a_0=1.
    a = [1]
    for k in range(1, 26):
        a.append(2 * a[-1] - (k == 1) + sum(a[i]*a[k-2-i] for i in range(k-1)))
    for n in range(1, 52):
        table[0, n] = {}
        for j in range(1, 4):
            table[j, n] = split_counts(n, j, table)
        want = a[(n-1)//2] if n % 2 else 0
        assert table[3, n][1] == want
        if n > 9:
            continue
        alphabet = range(1, n + 1)
        fibers = Counter(map(west, permutations(alphabet)))
        unique = {p for p, size in fibers.items() if size == 1 and avoids_231(p)}
        physical = {p for p in unique if avoids_4321(p)}
        actual = {j: Counter() for j in range(1, 4)}
        accepted = set()
        for p in permutations(alphabet):
            if not avoids_231(p):
                continue
            h = forest_size(p)
            if h:
                depth = longest_decrease(p)
                for j in range(depth, 4):
                    actual[j][h] += 1
                if h == 1 and depth <= 3:
                    accepted.add(p)
        assert accepted == physical
        assert all(actual[j] == table[j, n] for j in actual)
        # The increasing class has just the admissible singleton.
        # Height one in the 321-avoiding neighbor occurs once per odd length.
        assert actual[1][1] == (n == 1)
        assert sum(longest_decrease(p) <= 2 for p in unique) == n % 2
        assert len(physical) == want
        print(n, len(physical), sorted(actual[3].items()))
    print("All bounds and forest heights checked through n=9; equation through n=51.")


if __name__ == "__main__":
    main()
