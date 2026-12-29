"""Check the geometry lemma and the five forbidden prefixes of Chart.lean.

Inputs from Bergold and Scheucher, arXiv:2504.02650v1, pp. 2–3:
Figure 1 and Lemma 2.1 give the two drawing types on four vertices.
Proposition 2.2 excludes the first five-vertex obstruction in Figure 2.
The symbol 0 denotes the Lean letter O for no crossing.
"""
from itertools import permutations, combinations, product

# From Figure 2 of arXiv:2504.02650v1, first five-vertex obstruction.
FIRST = ('2345', '1345', '1425', '1532', '1423')
IMAGES = {'AAMA': '51234', 'ZMAM': '15234', 'ZMZZ': '12345',
          'MZMA': '21345', 'ZZAA': '25413'}
LABELS = '12345'
LMR = {'0': (False, True, False), 'A': (False, False, True),
       'M': (True, True, True), 'Z': (True, False, False)}


def rotate(row):
    k = row.index(min(row))
    return row[k:]+row[:k]


def permute(rows, image):
    table = str.maketrans(LABELS, image)
    return tuple(rotate(rows[image.index(i)].translate(table)) for i in LABELS)


def cmp(row, cut, x, y):
    i, j, b = map(row.index, (x, y, cut))
    return (i < j) ^ (i < b) ^ (j < b)


def letter(rows, four):
    signs = [cmp(rows[int(center)-1], *four.replace(center, '')) for center in four]
    values = tuple(v == signs[0] for v in signs[1:])
    return next((c for c, a in LMR.items() if a == values), None)


def crossing(four, c):
    if c == '0':
        return None
    a = four[0]
    b = four['0AMZ'.index(c)]
    return frozenset((frozenset((a,b)), frozenset(four)-{a,b}))


def coordinates(order):
    # Signed areas give an exact counterclockwise order on three rays.
    def area(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def positive(a,b,c,d):
        x,y,z = (area(a,b,c), area(a,c,d), area(a,d,b))
        assert x*y*z
        return sum(v > 0 for v in (x,y,z)) >= 2
    rows = []
    for i in range(4):
        a,b,c = [j for j in range(4) if j != i]
        if not positive(order[i],order[a],order[b],order[c]):
            b,c = c,b
        rows.append(''.join(str(j+1) for j in (a,b,c)))
    return rows


def check_four():
    # Two planarizations, all labels and both orientations.
    seen = set()
    for base in (((0,0),(6,0),(3,6),(3,2)), ((0,0),(4,0),(4,4),(0,4))):
        for perm, mirror in product(permutations(range(4)), (1,-1)):
            rows = coordinates([(mirror*base[j][0],base[j][1]) for j in perm])
            c = letter(rows, '1234')
            seen.add(c)
            if base[-1] == (3,2):
                assert c == '0'
            else:
                j = perm.index((perm[0]+2) % 4)
                assert c == '0AMZ'[j]
    assert seen == set('0AMZ')


def check_five():
    # Relabel around vertex 1 so its rotation reads 2345. Each of the
    # other four cyclic orders has a unique representative starting at 1.
    obstruction = {permute(FIRST, ''.join(p)) for p in permutations(LABELS)}
    choices = [tuple('1'+''.join(p) for p in permutations('2345'.replace(i,'')))
               for i in '2345']
    hit = {}
    valid = 0
    for rest in product(*choices):
        rows = ('2345',)+rest
        letters = [letter(rows,''.join(q)) for q in combinations(LABELS,4)]
        if None in letters:
            continue
        valid += 1
        prefix = ''.join(letters[:4])
        assert prefix not in hit
        hit[prefix] = rows
        # Letter A on axby means ax crosses by. Test every assignment
        # of the five roles, including both orientations of the triple.
        triple = any(letter(rows, a+x+b+y) == letter(rows, a+y+b+z)
                     == letter(rows, a+z+b+x) == 'A'
                     for a,b,x,y,z in permutations(LABELS))
        assert triple == (rows in obstruction)
        # In every order of the four vertices Hit really tests the first pair.
        for q,c in zip(combinations(LABELS,4),letters):
            expected = crossing(''.join(q),c)
            for perm in permutations(q):
                w = ''.join(perm)
                assert crossing(w,letter(rows,w)) == expected
    for prefix, image in IMAGES.items():
        assert hit[prefix] == permute(FIRST, image)
    # All positively ordered choices of center and cut. One forbidden
    # prefix already detects all ten copies of this obstruction.
    clean = 0
    for rows in hit.values():
        prefixes = set()
        for q in permutations(LABELS):
            v = permute(rows, ''.join(q))
            if v[0] == '2345':
                prefixes.add(''.join(letter(v, ''.join(t))
                                     for t in combinations(LABELS,4))[:4])
        forbidden = prefixes.intersection(IMAGES)
        assert not forbidden or forbidden == set(IMAGES)
        assert bool(forbidden) == (rows in obstruction)
        clean += not forbidden
    assert clean == 71 and valid == 81
    print(clean, 'survive the first obstruction alone, at every center and cut')
    # One nonplanar example with a crossing in every four-set.
    convex = tuple(LABELS.replace(i,'') for i in LABELS)
    assert hit['MMMM'] == convex
    for q in permutations(LABELS):
        v = permute(convex,''.join(q))
        if v[0] == '2345':
            s = ''.join(letter(v,''.join(t)) for t in combinations(LABELS,4))
            assert s[:4] not in IMAGES and hit[s[:4]] == v and '0' not in s
    print(valid, 'four-rule systems, before five-point exclusions')
    print('Verified the five forbidden prefixes and all four-vertex orderings.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run Python without optimization so the assertions are checked.")
    check_four()
    check_five()
