"""Compare the square walk and current expansions in powers of beta/2."""
from fractions import Fraction as Q
from math import factorial


def currents(edges, degree, flow, incoming, denom):
    if not edges:
        yield flow, incoming, denom
        return
    x, y = edges[0]
    for k in range(degree+1):
        f, a = flow.copy(), incoming.copy()
        f[x] += k
        f[y] -= k
        a[y] += k
        yield from currents(edges[1:], degree-k, f, a, denom*factorial(k))


def paths(p, remaining):
    yield p
    if remaining:
        for direction in (-1, 1):
            yield from paths(p + [(p[-1]+direction) % 4], remaining-1)


def check():
    if not __debug__:
        raise SystemExit("enable assertions")
    n = 10
    edges = [(i, (i+j) % 4) for i in range(4) for j in (-1, 1)]
    exact = [[Q(0)]*(n+1) for _ in range(4)]
    balanced = []
    for f, a, d in currents(edges, n, [0]*4, [0]*4, 1):
        if not any(f):
            balanced.append((a, d))
        for y in range(4):
            if all(f[i] == (i == 0) - (i == y) for i in range(4)):
                exact[y][sum(a)] += Q(1, d)
    marked = [[Q(0)]*(n+1) for _ in range(4)]
    count = 0
    for p in paths([0], n):
        count += 1
        # Exponents of sqrt(s_i) from later steps and the extra target factors.
        power = [sum((u == x)+(v == x) for u, v in zip(p[i+1:], p[i+2:]))
                 + (i < len(p)-1 and x == p[-1]) for i, x in enumerate(p)]
        for a, d in balanced:
            degree = len(p)-1 + sum(a)
            if degree > n:
                continue
            mass = Q(1, d)
            for x, extra in zip(p, power):
                k = 2*a[x] + extra
                mass *= Q(2, k+2)
                assert Q(k+2, k+3) >= Q(2, 3)  # mean of sqrt(s) in this monomial
            marked[p[-1]][degree] += mass
    assert marked == exact
    print(count, "walks, all 4 endpoints, exact unnormalized coefficients through degree", n)


if __name__ == '__main__':
    check()
