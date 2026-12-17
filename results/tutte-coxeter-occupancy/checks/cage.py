"""Emit a proof by deletion and closed-neighbourhood deletion for Cage.lean."""
from ast import literal_eval
from itertools import combinations, zip_longest
from pathlib import Path

source = Path('Cage.lean').read_text()
order = literal_eval(source.splitlines()[3][3:])
assert sorted(order) == list(range(30))
duads = list(combinations(range(6), 2))
lines = [trip for trip in combinations(duads, 3) if len(set().union(*trip)) == 6]
incidence = {frozenset((duads.index(d), 15 + i))
             for i, line in enumerate(lines) for d in line}
adj = [[j for j in range(30) if frozenset((u, order[j])) in incidence] for u in order]
table = source.split('  ([')[1].split(' : List (List V)')[0]
assert adj == literal_eval('[' + table)

print("import Cage\nnamespace Cage")
done = {(): ('empty', [1])}


def prove(s):
    if s not in done:
        a, rest = s[0], s[1:]
        h, p = prove(rest)
        g, q = prove(tuple(j for j in rest if j not in adj[a]))
        r = [x+y for x, y in zip_longest(p, [0]+q, fillvalue=0)]
        name = f'node{len(done)}'
        print(f'private theorem {name} : hist {list(s)} {r} := '
              f'combine {a} {list(rest)} {h} {g}')
        done[s] = name, r
    return done[s]


h, _ = prove(tuple(range(30)))
print('theorem distribution : ∀ k, (sizes tutteCoxeter).count k = coeff tc k :=')
print(f'  {h}')
print('#print axioms distribution\nend Cage')
