"""Literal sensor failure. Coordinates are pairs (row, column)."""
from itertools import product
from pathlib import Path
import sys


def check(ok, error):
    if not ok:
        sys.exit(error)


def readouts(n):
    # The signatures are sets of surviving sensors. Use one bit per site.
    views = {}
    for r in range(1, n-1):
        for c in range(1, n-1):
            views[2**(r*n+c)] = sum(2**(i*n+j) for i in range(r-1, r+2)
                                     for j in range(c-1, c+2))
    return views


def redundant(board, views):
    failures = board
    removed = 0
    while True:
        live = board - removed
        signatures = set()
        for site, area in views.items():
            if live & site:
                continue
            signal = live & area
            if not signal or signal in signatures:
                return False
            signatures.add(signal)
        if not failures:
            return True
        removed = failures & -failures
        failures -= removed


def encode(a):
    return int(''.join(''.join(line) for line in a)[::-1], 2)


def turn(a):
    return tuple(map(''.join, zip(*a)))


def scan(v, log):
    good = 0
    tight = set()
    views = readouts(4)
    for b in range(2**16):
        if not redundant(b, views):
            print('x', file=log)
            continue
        good += 1
        bits = format(b, '016b')[::-1]
        a = tuple(bits[k:k+4] for k in (0, 4, 8, 12))
        delta = sum(v[encode(q[:-1])] - v[encode(q[1:])] for q in (a, turn(a)))
        slack = (bits.count('1') - 5)*42 - delta
        check(slack >= 0, f'negative slack {b:04x}')
        print(slack, file=log)
        if not slack:
            tight.add(a)
    check(good == 56122 and len(tight) == 176, 'local totals')
    return tight


def down(a, b):
    return a[1:] == b[:-1]


def right(a, b):
    return all(x[1:] == y[:3] for x, y in zip(a, b))


def trim(pool):
    for size in [96, 80, 80]:
        missing = set()
        for a in pool:
            for test in [down, right]:
                if not any(test(a, b) for b in pool) or not any(test(b, a) for b in pool):
                    missing.add(a)
        pool -= missing
        check(len(pool) == size, 'support iteration')
    return pool


def classify(a):
    def profile(q):
        s = ''.join(str(row.count('1')) for row in q)
        if s in '02120212':
            return 'A'
        check(s in '11121112', 'unexpected counts')
        return 'B'
    return profile(a) + profile(turn(a))


def bases(a):
    cells = [(i, j) for i, j in product(range(4), repeat=2) if a[i][j] == '1']
    for r, c in product(range(2), repeat=2):
        extras = [(i, j) for i, j in cells if i % 2 != r or j % 2 != c]
        if len(extras) == 1:
            i, j = extras[0]
            check(i % 2 != r and j % 2 != c, 'mixed parity')
            return r, c
    sys.exit('absent parity')


def stripe(start, step):
    one = {start % 4, (start+1) % 4}
    two = {(x+step) % 4 for x in one}
    middle = set(range(4)) - one - two
    return tuple(''.join('1' if j in row else '0' for j in range(4))
                 for row in (set(), one, middle, two))


def structure(pool):
    kinds = {a: classify(a) for a in pool}
    check(all(turn(a) in pool and ''.join(a).count('1') == 5 for a in pool), 'symmetry')
    aa = {a: bases(a) for a in pool if kinds[a] == 'AA'}
    ab = {a for a in pool if kinds[a] == 'AB'}
    check(len(aa) == 16 and len(ab) == 32 and
          sum(k == 'BA' for k in kinds.values()) == 32, 'family counts')
    for a, b in product(pool, repeat=2):
        if right(a, b) or down(a, b):
            check(kinds[a] == kinds[b], 'families touch')
        if a in aa:
            x, y = aa[a]
            if right(a, b):
                check(aa[b] == (x, y ^ 1), 'base across')
            if down(a, b):
                check(aa[b] == (x ^ 1, y), 'base down')
    for a in ab:
        followers = [b for b in pool if right(a, b)]
        check(followers == [tuple(s[1:]+s[0] for s in a)], 'period four')
        if a[1] == '0000':
            check(all(u != v for u, v in zip(a[0], a[2])), 'successive pairs')
    check({a for a in ab if a[0] == '0000'} ==
          {stripe(i, s) for i in range(4) for s in (1, -1)}, 'first phase')
    for i, j, k in product(range(4), (1, -1), (1, -1)):
        both = stripe(i, j) + stripe(i+j+2, k)
        for offset in range(5):
            check(both[offset:offset+4] in ab, 'band realization')


def extend(pool):
    # The top left fixes 16 bits. Enumerate the other nine without
    # a compatibility graph or any assumption on possible degrees.
    views = readouts(5)
    values = []
    for a in pool:
        for edge in product('01', repeat=9):
            board = tuple(row + x for row, x in zip(a, edge)) + (''.join(edge[4:]),)
            if all(tuple(s[j:j+4] for s in board[i:i+4]) in pool
                   for i, j in [(1, 0), (0, 1), (1, 1)]):
                code = encode(board)
                check(redundant(code, views), 'failed deletion in five-square')
                values.append(code)
    check(len(values) == len(set(values)) == 104, 'extensions')
    return sorted(values)


def main():
    v = [int(i) for line in Path(sys.argv[1]).read_text().splitlines() for i in line.split()]
    check(len(v) == 2**12, 'strip file')
    with open(sys.argv[2], 'w') as log:
        pool = trim(scan(v, log))
        check(max(abs(x) for x in v) == 84, 'potential range')
        check(' '.join('%04x' % x for x in sorted(map(encode, pool))) ==
              Path('equality.txt').read_text().strip(), 'equality witness')
        structure(pool)
        for b in extend(pool):
            print('%07x' % b, file=log)
    print('erasure valid=56122 tight=176 prune=96,80,80 types=16,32,32 five=104')


if __name__ == '__main__':
    main()
