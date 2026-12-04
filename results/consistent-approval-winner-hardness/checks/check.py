"""Independent fixture check of the two-party X3C reduction.

Written from the theorem text only. Exact arithmetic (Fractions).
Rules tested: PAV, Sainte-Lague-Thiele (both satisfy condition 2), and an
abstract 'adversarial consistent' model in which the pooled winners are the
intersection of local winner sets whenever nonempty, else ANY committee.
Controls that must fail are run and must raise/flag.
"""
import itertools, random, sys
from fractions import Fraction as F


def build(k, triples, copies=None, comp=None, dummies=None):
    copies = k if copies is None else copies
    comp = k - 1 if comp is None else comp
    dummies = k if dummies is None else dummies
    cands = [("t", i, j) for i in range(len(triples)) for j in range(copies)]
    cands += [("d", j) for j in range(dummies)]
    C = frozenset(cands)
    blocks = {}
    for e in range(3 * k):
        A = frozenset(c for c in cands if c[0] == "t" and e in triples[c[1]])
        blocks[e] = [((e, 0), A)] + [((e, i), C - A) for i in range(1, comp + 1)]
    return cands, blocks


def thiele(w):
    def score(W, ballots):
        return sum(sum(w(j) for j in range(1, len(W & B) + 1)) for _, B in ballots)
    return score


PAV = thiele(lambda j: F(1, j))
SLT = thiele(lambda j: F(1, 2 * j - 1))
SQ = thiele(lambda j: F(1, j * j))   # violates condition 2 for some k (control)


def winners(rule, comms, ballots):
    s = {W: rule(W, ballots) for W in comms}
    m = max(s.values())
    return {W for W, v in s.items() if v == m}


def exact_covers(k, triples):
    U = set(range(3 * k))
    return [S for S in itertools.combinations(range(len(triples)), k)
            if set().union(*(triples[i] for i in S)) == U
            and sum(len(triples[i]) for i in S) == 3 * k]


def passes(W, blocks):
    return all(len(W & blocks[e][0][1]) == 1 for e in blocks)


def run(k, triples, rule, **kw):
    """Returns (truth, verdicts over all pooled winners, local_ok)."""
    truth = bool(exact_covers(k, triples))
    if any(not any(e in t for t in triples) for e in range(3 * k)):
        return truth, None, None          # direct shortcut, uncovered element
    cands, blocks = build(k, triples, **kw)
    comms = [frozenset(c) for c in itertools.combinations(cands, k)]
    local_ok = True
    for e, bl in blocks.items():
        L = {W for W in comms if len(W & bl[0][1]) == 1}
        if winners(rule, comms, bl) != L:
            local_ok = False
    pooled = [b for e in blocks for b in blocks[e]]
    names = [n for n, _ in pooled]
    assert len(names) == len(set(names))   # voter names disjoint
    Wset = winners(rule, comms, pooled)
    return truth, {passes(W, blocks) for W in Wset}, local_ok


def abstract(k, triples):
    """Consistency-only model: any rule meeting conditions 1 and 2."""
    truth = bool(exact_covers(k, triples))
    if any(not any(e in t for t in triples) for e in range(3 * k)):
        return truth, None
    cands, blocks = build(k, triples)
    comms = [frozenset(c) for c in itertools.combinations(cands, k)]
    inter = {W for W in comms if passes(W, blocks)}
    out = inter if inter else set(comms)   # adversary: any answer when empty
    return truth, {passes(W, blocks) for W in out}


def main():
    rng = random.Random(20261204)
    fixtures = []
    for k in (2, 3):
        for _ in range(40 if k == 2 else 14):
            m = rng.randint(k, 6 if k == 2 else 5)
            T = [tuple(sorted(rng.sample(range(3 * k), 3))) for _ in range(m)]
            if rng.random() < 0.4:   # plant a cover
                p = list(range(3 * k)); rng.shuffle(p)
                T[:k] = [tuple(sorted(p[3 * i:3 * i + 3])) for i in range(k)]
            else:                    # patch coverage so most are not shortcuts
                miss = [e for e in range(3 * k) if not any(e in t for t in T)]
                for e in miss:
                    i = rng.randrange(m); t = list(T[i]); t[0] = e
                    if len(set(t)) == 3: T[i] = tuple(sorted(t))
            rng.shuffle(T)
            fixtures.append((k, T))
    fixtures.append((2, [(0, 1, 2), (0, 1, 2), (3, 4, 5)]))      # duplicate triple
    fixtures.append((2, [(0, 1, 2), (2, 3, 4), (3, 4, 5), (0, 1, 5)]))
    fixtures.append((3, [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6)]))
    fixtures.append((3, [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 8), (0, 7, 8)]))
    stats = {"yes": 0, "no": 0, "shortcut": 0}
    for k, T in fixtures:
        for rule in (PAV, SLT):
            truth, verdicts, local_ok = run(k, T, rule)
            if verdicts is None:
                continue
            assert local_ok, (k, T)
            assert verdicts == {truth}, (k, T, truth, verdicts)
        t2, v2 = abstract(k, T)
        if v2 is None:
            stats["shortcut"] += 1
            continue
        assert v2 == {t2}
        stats["yes" if t2 else "no"] += 1
    print("fixtures", len(fixtures), stats)

    # Controls that must fail.
    fails = {}
    # C1: no complement voters -> local winners not the exactly-once sets (PAV)
    fails["no_complement_local"] = any(
        not run(k, T, PAV, comp=0)[2] for k, T in fixtures[:10]
        if run(k, T, PAV, comp=0)[1] is not None)
    # C2: SQ (1/j^2 Thiele) at k=5 violates condition 2 on a single block
    k = 5
    C = [("a", i) for i in range(5)] + [("b", i) for i in range(5)]
    A = frozenset(C[:5]); B = frozenset(C[5:])
    bl = [(0, A)] + [(i, B) for i in range(1, 5)]
    comms = [frozenset(c) for c in itertools.combinations(C, 5)]
    fails["sq_condition2_k5"] = winners(SQ, comms, bl) != {W for W in comms if len(W & A) == 1}
    # C3: 'at most one' test accepts a no-instance committee (dummies)
    k, T = 2, [(0, 1, 2), (0, 3, 4), (1, 4, 5), (2, 3, 5)]
    assert not exact_covers(k, T)
    cands, blocks = build(k, T)
    dummy = frozenset(c for c in cands if c[0] == "d")
    fails["at_most_one_accepts_no"] = all(len(dummy & blocks[e][0][1]) <= 1 for e in blocks)
    # C4: dropping two element blocks lets a non-cover pass the remaining tests
    T = [(0, 1, 2), (1, 3, 4), (2, 4, 5)]
    assert not exact_covers(2, T)
    cands, blocks = build(2, T)
    W2 = frozenset([("t", 0, 0), ("t", 1, 0)])  # double-hits 1, misses 5
    del blocks[1]; del blocks[5]
    fails["dropped_blocks_accept"] = passes(W2, blocks)
    # C5: one copy per triple (party smaller than k): condition 2 premise fails
    k, T = 3, [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6)]
    cands, blocks = build(k, T, copies=1)
    fails["small_party_premise"] = any(len(blocks[e][0][1]) < k for e in blocks)
    print("controls (each must be True):", fails)
    assert all(fails.values())
    # Size bridge: candidates k(m+1), voters 3k^2, approvals <= 3k^3(m+1)
    for k, T in fixtures:
        cands, blocks = build(k, T)
        nv = sum(len(b) for b in blocks.values())
        na = sum(len(B) for b in blocks.values() for _, B in b)
        assert len(cands) == k * (len(T) + 1) and nv == 3 * k * k
        assert na <= 3 * k ** 3 * (len(T) + 1)
    print("size bounds ok")


if __name__ == "__main__":
    main()
