#!/usr/bin/env python3
"""Independent Checker 1 (transition-pair closure + exact quotient axioms) for
the order-14 unfaithful impartial misere quotient map Phi: cl(D) -> Q.

Pure Python 3, zero external dependencies, does not import any search code.
"""

import argparse
import json
import sys
from collections import deque
from pathlib import Path


def fail(msg: str, code: int = 1) -> None:
    print(f"FAIL: {msg}", file=sys.stderr)
    sys.exit(code)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cert", nargs="?", default=str(Path(__file__).with_name("certificate.json")))
    ap.add_argument("--corrupt-flip-p", type=int, default=None, help="Flip P-membership of given state id")
    ap.add_argument("--corrupt-act", nargs=3, type=int, metavar=("STATE", "GEN", "TARGET"),
                    help="Corrupt actions[STATE][GEN] = TARGET")
    args = ap.parse_args()

    data = json.loads(Path(args.cert).read_text())
    gens = data["generators"]
    opts_map = data["options"]
    act = [list(row) for row in data["actions"]]
    p_set = set(data["p"])
    m = len(gens)
    n = len(act)

    if args.corrupt_flip_p is not None:
        s = args.corrupt_flip_p
        if s in p_set:
            p_set.remove(s)
        else:
            p_set.add(s)

    if args.corrupt_act is not None:
        s, g, tgt = args.corrupt_act
        act[s][g] = tgt

    if n == 0 or any(len(row) != m for row in act):
        fail("Malformed action table", 2)
    for row in act:
        for nxt in row:
            if not (0 <= nxt < n):
                fail(f"Out-of-range action target {nxt}", 2)

    opts = [opts_map[name] for name in gens]

    # 1. Check strict DAG order (each option of generator i uses only generators < i)
    for i in range(m):
        if not opts[i]:
            fail(f"Generator {gens[i]} has no options", 2)
        for ov in opts[i]:
            if len(ov) != m or any(c < 0 for c in ov):
                fail(f"Malformed option vector {ov} for {gens[i]}", 2)
            if any(ov[j] != 0 for j in range(i, m)):
                fail(f"Option {ov} of {gens[i]} is not strictly lower in DAG order", 2)

    # 2. Verify all generators (and 0) are followers of the top generator D, so A = cl({D})
    reachable_pos = set()
    top = tuple(1 if j == m - 1 else 0 for j in range(m))
    fq = deque([top])
    reachable_pos.add(top)
    while fq:
        v = fq.popleft()
        for i in range(m):
            if v[i] == 0:
                continue
            for ov in opts[i]:
                nv = tuple(v[j] - (1 if j == i else 0) + ov[j] for j in range(m))
                if nv not in reachable_pos:
                    reachable_pos.add(nv)
                    fq.append(nv)
    for i in range(m):
        unit = tuple(1 if j == i else 0 for j in range(m))
        if unit not in reachable_pos:
            fail(f"Generator {gens[i]} is not a follower of {gens[-1]}", 3)
    if (0,) * m not in reachable_pos:
        fail("0 is not a follower of D", 3)

    # 3. Check reachability from state 0 and pairwise commutativity of generator actions
    reps = {0: (0,) * m}
    rq = deque([0])
    while rq:
        s = rq.popleft()
        for i in range(m):
            ns = act[s][i]
            if ns not in reps:
                w = list(reps[s])
                w[i] += 1
                reps[ns] = tuple(w)
                rq.append(ns)
    if len(reps) != n:
        fail(f"Only {len(reps)} of {n} states reachable from 0", 4)

    for s in range(n):
        for i in range(m):
            for j in range(i + 1, m):
                if act[act[s][i]][j] != act[act[s][j]][i]:
                    fail(f"Non-commuting actions at state {s} for ({gens[i]}, {gens[j]})", 5)

    def eval_word(start: int, w) -> int:
        s = start
        for i, c in enumerate(w):
            for _ in range(c):
                s = act[s][i]
        return s

    # Build multiplication table and verify commutativity & associativity
    mul = [[eval_word(x, reps[y]) for y in range(n)] for x in range(n)]
    for x in range(n):
        for y in range(n):
            if mul[x][y] != mul[y][x]:
                fail(f"Multiplication not commutative for ({x}, {y})", 6)
            for z in range(n):
                if mul[mul[x][y]][z] != mul[x][mul[y][z]]:
                    fail(f"Multiplication not associative for ({x}, {y}, {z})", 6)

    # 4. Check minimality: all n states have distinct P-translation rows
    rows = {tuple((mul[x][y] in p_set) for y in range(n)) for x in range(n)}
    if len(rows) != n:
        fail(f"Quotient is not minimal: {len(rows)} distinct translation rows for {n} states", 7)

    # 5. Exact all-sums transition-pair closure:
    # Each pair (x, E) represents a reachable game sum with quotient class x and option-class set E.
    # Inductive check: x in P <=> (E nonempty and E disjoint from P).
    gopts = [frozenset(eval_word(0, ov) for ov in opts[i]) for i in range(m)]
    seen = {(0, frozenset())}
    tq = deque([(0, frozenset())])
    while tq:
        x, E = tq.popleft()
        expected_p = (len(E) > 0) and all(e not in p_set for e in E)
        if expected_p != (x in p_set):
            fail(f"Misere outcome recursion violated at pair (x={x}, E={sorted(E)}): "
                 f"expected_p={expected_p}, marked_p={x in p_set}", 8)
        for i in range(m):
            nx = act[x][i]
            nE = frozenset([act[e][i] for e in E] + [mul[x][o] for o in gopts[i]])
            pair = (nx, nE)
            if pair not in seen:
                seen.add(pair)
                tq.append(pair)

    # 6. Compute exact normal-play Grundy values of generators and check witness pair
    gval = []
    for i in range(m):
        opt_g = set()
        for ov in opts[i]:
            val = 0
            for j, c in enumerate(ov):
                if c & 1:
                    val ^= gval[j]
            opt_g.add(val)
        mex = 0
        while mex in opt_g:
            mex += 1
        gval.append(mex)

    def word_g(w) -> int:
        val = 0
        for j, c in enumerate(w):
            if c & 1:
                val ^= gval[j]
        return val

    w = data["witness"]
    g_word, h_word = w["g"], w["h"]
    cls_g = eval_word(0, g_word)
    cls_h = eval_word(0, h_word)
    gg = word_g(g_word)
    gh = word_g(h_word)

    if cls_g != cls_h:
        fail(f"Witness pair classes differ: Phi(G)={cls_g} != Phi(H)={cls_h}", 9)
    if cls_g != w["quotient_class"]:
        fail(f"Witness class {cls_g} != recorded {w['quotient_class']}", 9)
    if gg == gh:
        fail(f"Witness pair has equal Grundy value {gg}", 10)
    if gg != w["grundy_g"] or gh != w["grundy_h"]:
        fail(f"Witness Grundy values ({gg}, {gh}) != recorded ({w['grundy_g']}, {w['grundy_h']})", 10)

    # 7. Compute kernel structure (idempotents, minimal ideal K, normality)
    idems = [x for x in range(n) if mul[x][x] == x]
    z = 0
    for e in idems:
        z = mul[z][e]
    K = sorted({mul[z][x] for x in range(n)})
    KP = [x for x in K if x in p_set]

    # Count all unfaithful classes
    cls_gvals = [set() for _ in range(n)]
    gq = deque([(0, 0)])
    cls_gvals[0].add(0)
    while gq:
        x, gv = gq.popleft()
        for i in range(m):
            nx = act[x][i]
            ng = gv ^ gval[i]
            if ng not in cls_gvals[nx]:
                cls_gvals[nx].add(ng)
                gq.append((nx, ng))
    unfaithful_classes = [x for x in range(n) if len(cls_gvals[x]) > 1]

    print(f"PASS transitions.py: |Q|={n}, |P|={len(p_set)}, |trans|={len(seen)}, "
          f"|K|={len(K)}, z={z}, K∩P={KP}, normal={KP == [z]}, "
          f"gen_G={gval}, Phi(B)=Phi(D)={cls_g}, G(B)={gg}!=G(D)={gh}, "
          f"unfaithful_classes={len(unfaithful_classes)}/{n}, followers_of_D={len(reachable_pos)}")


if __name__ == "__main__":
    main()
