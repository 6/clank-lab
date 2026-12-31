"""Verify a preorder stream of exact nonpositive-subspace certificates.

Usage: python3 -I check.py templates.txt < certificate
No numerical eigenvalue routine or generator code is used.
"""
import sys
import runpy
from itertools import product
from pathlib import Path
from collections import Counter

if not __debug__:
    raise SystemExit("requires assertions")

BITS = list(product("01", repeat=2))
BAD = {1, 7, 15, 21, 25, 27}
counts = Counter()


def determinant(g):
    (a, b, c), (d, e, f), (h, i, j) = g
    return a*(e*j-f*i)-b*(d*j-f*h)+c*(d*i-e*h)


def inner(v, w):
    return sum(x*y for x, y in zip(v, w))


def gram(v):
    return [[inner(x, y) for y in v] for x in v]


def images(word, vectors):
    # T(word)^t v, evaluated as a sum of shifts.
    support = [(i, x) for i, x in enumerate(word) if x]
    out = []
    for v in vectors:
        u = [0]*len(v)
        for i, x in support:
            for j in range(len(v)-i):
                u[j] += x*v[i+j]
        out.append(u)
    return out


def verify(a, b, guard):
    n = len(a)
    assert len(b) == n
    vec = [list(map(int, next(sys.stdin).split())) for _ in range(3)]
    for v in vec:
        assert len(v) == n, "dimension"
        if guard:
            assert v[24]-v[25]+v[27]-v[28] == 0, "guard"
    assert determinant(gram(vec)) > 0, "dependent vectors"
    plus, minus = gram(images(a, vec)), gram(images(b, vec))
    for i, j in product(range(3), repeat=2):
        if i == j:
            assert plus[i][j] <= minus[i][j], "positive vector"
        else:
            assert plus[i][j] == minus[i][j], "nonorthogonal"


def pattern(u, v, d, n):
    def bit(i):
        return int(u[i]) if i < len(u) else int(v[(i-len(u)) % len(v)])
    return ''.join(str(bit(i)+(bit(i-d) if d and i >= d else 0)) for i in range(n))


def node():
    tag = next(sys.stdin).strip()
    assert tag in ('+', '-'), "tree syntax"
    return tag


def base(a, b, language):
    n = len(a)
    tag = node()
    counts['base '+tag] += 1
    if tag == '-':
        verify(list(map(int, a)), list(map(int, b)), False)
        return
    if 21 <= n <= 70 and n % 30 in BAD and a[1:] == b[n-1:0:-1]:
        assert sum((-1)**i*int(x) for i, x in enumerate(a+'1')) <= 0, "short"
    if n == 71:
        assert (a[:56], b[:56]) in language, "initial segment"
        return
    for x, y in BITS:
        base(a+x, b+y, language)


def normalized(u, x, predicted, actual, k, d):
    # A + z^k * (1-z^p) * (actual-predicted) / (1+z^d).
    p = len(x)
    w = list(map(int, pattern(u, x, 0, k)))
    diff = [int(t)-int(v) for t, v in zip(actual, predicted)]
    assert len(diff) == len(actual)
    for i in range(len(diff)):
        if d and i >= d:
            diff[i] -= diff[i-d]
    return [t-(w[i-p] if i >= p else 0) for i, t in enumerate(w)] + [
        t-(diff[i-p] if i >= p else 0) for i, t in enumerate(diff)]


def departures(r, row, k, d):
    u, x, v, y = row[:4]
    a = pattern(u, x, d, k+16)[k:]
    b = pattern(v, y, d, k+16)[k:]

    def visit(s, t):
        tag = node()
        counts['departure '+tag] += 1
        if tag == '-':
            counts['depth', len(s)] += 1
            if r == 15:
                counts['guard', k] += 1
            verify(normalized(u, x, a, s, k, d), normalized(v, y, b, t, k, d), r == 15)
            return
        assert len(s) < 16, ("survivor", r, k, d, s, t)
        for i, j in BITS:
            visit(s+i, t+j)

    allowed = {(a[0], b[0])}
    if r in (0, 1) and d == 0 and k % 2:
        assert allowed == {('0', '0')}
        allowed.add(('1', '1'))
    for i, j in BITS:
        if (i, j) not in allowed:
            visit(i, j)


def cross_check(table):
    # Check the literal List Row of the Lean statement. Reject a changed
    # representation rather than guessing its meaning.
    def lean_digits(text):
        assert text and set(text) <= {'0', '1'}, "row syntax"
        return '['+','.join(text)+']'

    expected = ',\n'.join('  ⟨'+', '.join(map(lean_digits, row[:4]))+'⟩' for row in table)
    source = (Path(__file__).resolve().parents[1] / 'lean' / 'Reduction.lean').read_text()
    assert source.count('def rows : List Row := [') == 1
    assert 'def rows : List Row := [\n'+expected+']\n' in source, "Lean table"
    local = runpy.run_path(str(Path(__file__).with_name('bridge.py')))['local_test']
    for i, row in enumerate(table):
        local(i, ' '.join(row))


def main():
    table = [line.split() for line in Path(sys.argv[1]).read_text().splitlines()]
    assert len(table) == 22
    cross_check(table)
    language = set()
    for r, (u, x, v, y, m, q) in enumerate(table):
        assert 1 <= int(m) <= 30 and len(x) == len(y) and int(m) % len(x) == 0
        assert max(len(u), len(v))+len(x) <= 9
        for d in [0]+(list(range(1, 56, 2)) if r <= 1 else []):
            language.add((pattern(u, x, d, 56), pattern(v, y, d, 56)))
    base('1', '1', language)
    for r, row in enumerate(table):
        for k in range(56, 56+int(row[4])):
            for d in [0]+(list(range(1, 20, 2)) if r <= 1 else []):
                counts['cases'] += 1
                departures(r, row, k, d)
    assert not sys.stdin.read(), "trailing data"
    print(dict(counts))


if __name__ == "__main__":
    main()
