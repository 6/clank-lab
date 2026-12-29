from itertools import product
from collections import defaultdict, Counter

groups = defaultdict(list)
counts = Counter()
for n in range(1, 11):
    for s in product([-1, 1], repeat=n):
        word = [0]
        for v in s:
            word.append(word[-1] + v)
        if min(word) < 0:
            continue
        k = max(word)
        if k == word[-1]:
            groups[k].append(word)
        if word[-1] == 0:
            groups[0].append(word)


def test(x, y, avoid):
    end = (len(x) - 1, 0 if avoid else len(y) - 1)
    K = y[-1]
    strict = not avoid and all(0 < a < K for a in x[1:-1] + y[1:-1])
    counts["avoid" if avoid else "span"] += 1
    counts["cross"] += strict
    reachable = {(0, 0)}
    q = list(reachable)
    for i, j in q:
        if (i, j) == end:
            break
        for a, b in product([i - 1, i + 1], [j - 1, j + 1]):
            if (
                0 <= a < len(x)
                and 0 <= b < len(y)
                and x[a] == y[b]
                and (a, b) not in reachable
            ):
                if strict and (a, b) != end:
                    assert 0 < x[a] < K
                if avoid:
                    assert x[a] < K
                reachable.add((a, b))
                q.append((a, b))
    assert end in reachable


for k, ys in groups.items():
    if k == 0:
        continue
    for y in ys:
        for x in ys:
            test(x, y, False)
        for x in groups[0]:
            if max(x) < k:
                test(x, y, True)
print(counts)
