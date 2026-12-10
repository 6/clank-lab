"""Independent finite box proof: translates of sufficiently many equal heaps repeat."""
from itertools import product
from pathlib import Path
import json
import sys


def verify(path):
    data = json.loads(path.read_text())
    step = data["actions"]
    p = set(data["p"])
    n = len(step)
    assert n == 56 and all(len(row) == 7 for row in step)
    zero = (0,) * 7
    # A word is given by its pile counts. Derive the preperiod and period
    # simultaneously on ALL input states, separately for every generator.
    powers = []
    cap = []
    for i in range(7):
        orbit = [tuple(range(n))]
        while True:
            f = tuple(step[x][i] for x in orbit[-1])
            if f in orbit:
                break
            orbit.append(f)
        mu = orbit.index(f)
        per = len(orbit) - mu
        powers.append((orbit, mu, per))
        # For a move removing one heap both k and k-1 must be reducible.
        cap.append(mu + per)

    def label(w):
        x = 0
        for k, (orbit, mu, per) in zip(w, powers):
            i = k if k < mu else mu + (k - mu) % per
            x = orbit[i][x]
        return x

    unit = [tuple(int(i == j) for j in range(7)) for i in range(7)]
    a,b,c,h,d,f,x = unit
    def add(*parts):
        return tuple(map(sum,zip(*parts)))
    # Ordinary Nim heaps of sizes 1, 2, 3, 4 are generators 0,1,2,5.
    choices = [[zero], [zero,a], [zero,a,b], [b], [a,h], [zero,a,b,c],
               [a,add(b,b,c),add(c,d),add(a,f),add(d,f),add(b,f,f),add(f,f,f)]]
    tab = {}
    reps = {}
    for w in product(*(range(bound + 1) for bound in cap)):
        state = tab.setdefault(w,label(w))
        reps.setdefault(state,w)
        winning_move = False
        for j,k in enumerate(w):
            if k == 0:
                continue
            u = list(w)
            u[j] -= 1
            assert step[label(u)][j] == state, "adding a heap has wrong image"
            winning_move |= any(label(add(u,v)) in p for v in choices[j])
        assert (state in p) == (w != zero and not winning_move), "outcome recursion failed"
    assert set(reps) == set(range(n))
    mult = [[label(add(reps[i],reps[j])) for j in range(n)] for i in range(n)]
    for i,row in enumerate(mult):
        assert row[0] == i
        for j,v in enumerate(row):
            for g in range(7):
                assert step[v][g] == mult[i][step[j][g]], "translation failed"
    assert len({tuple(z in p for z in row) for row in mult}) == n
    e = label(add(x,x))
    assert mult[e][e] == e
    local = set(mult[e])
    units = {i for i in local if any(mult[i][j] == e for j in local)}
    assert len(units) == 4 and units.isdisjoint(p)
    print(f"box={len(tab)} quotient={n} P={len(p)} e={e} local_units={sorted(units)}")


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
