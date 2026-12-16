"""Check fresh search results, including the two boundary cases of Appendix D."""
from fractions import Fraction
from importlib import import_module
import math
import sys


def refuse(reason):
    raise SystemExit("FAIL: " + reason)


def clean(program, low, high, output, listing):
    """Require a clean summary and the stated number of saddle boxes at each period."""
    counts = {}
    edges = 0
    p1 = program == "P1"
    with open(output) as rows:
        for line in rows:
            r = line.split()
            if not r or r[0] in (("a", "period") if p1 else ("#",)):
                continue
            if p1 and r[0] == "total":
                if r[1:11] != ["found", str(sum(counts.values())), "saddles", str(sum(counts.values())),
                               "sinks", "0", "unproved", "0", "edge", str(edges)]:
                    refuse("inconsistent P1 total")
                continue
            if p1 and len(r) == 19:
                p, found, saddles, sinks, unproved, edge = map(int, r[:6])
                if not 0 <= edge <= found:
                    refuse("invalid P1 edge count")
                if int(r[-1]) != 0:
                    refuse("P1 reports a zero in certified empty leaves")
                edges += edge
                trace_only = 0
            elif not p1 and len(r) == 9 and r[0] == "S":
                p, found, saddles, sinks, trace_only, unproved = map(int, r[1:7])
            else:
                refuse(f"unexpected {program} row: {line.rstrip()}")
            if p in counts or not low <= p <= high:
                refuse(f"{program} duplicate or unexpected period {p}")
            if sinks or unproved or trace_only or found != saddles or found < 0:
                refuse(f"{program} period {p}: {found} zeros, {saddles} saddles, "
                       f"{sinks} sinks, {trace_only} trace-only, {unproved} unproved")
            counts[p] = found
    if len(counts) != high - low + 1:
        refuse(f"missing {program} row for periods {low}..{high}")

    # For this map det(DH^p) = (-3/10)^p. Check the reported trace interval
    # against the strict saddle criterion, even if both lists say SADDLE.
    bound = {p: 1 + Fraction(-3, 10) ** p for p in counts}
    with open(listing) as lines:
        for i, line in enumerate(lines, 1):
            r = line.split()
            if not line.startswith("Z ") or len(r) < 5 or r[2] != "SADDLE":
                refuse(f"{program} list line {i}: expected Z p SADDLE")
            p = int(r[1])
            if p not in counts or len(r) != 5 + 2 * p:
                refuse(f"{program} list line {i}: wrong period or box size")
            a, b = map(float.fromhex, r[3:5])
            if not (math.isfinite(a) and math.isfinite(b) and a <= b and
                    (a > bound[p] or b < -bound[p])):
                refuse(f"{program} list line {i}: trace does not prove a saddle")
            counts[p] -= 1
    for p, remaining in counts.items():
        if remaining:
            refuse(f"{program} period {p}: list count differs from row")
    return edges


def outside(box, cert, k, n):
    """The reported box must reach this part, but its zero must miss it."""
    fifth = import_module("fifth-box")
    lo, hi = ([Fraction(x) for x in side] for side in box[3:])
    try:
        _, _, nl, nh = fifth.narrow(lo, hi)
    except fifth.Refused as e:
        refuse(f"unmatched box: {e}")

    def touches(l, h, ml, mh, zl, zh):
        return l[-1] <= mh and ml <= h[-1] and l[0] <= zh and zl <= h[0]

    # The wrapper pins the certificate. leaves_near rounds outwards, so
    # check the exact closed faces of every candidate in this part.
    size, near = fifth.leaves_near(cert, lo[-1], hi[-1], lo[0], hi[0])
    first, stop = (k - 1) * size // n, k * size // n
    reached = False
    for i, label, rect in near:
        if first <= i < stop and label.startswith("C "):
            if touches(nl, nh, *rect):
                refuse("unmatched zero may belong to this part")
            reached |= touches(lo, hi, *rect)
    if not reached:
        refuse("unmatched box misses this part")


def inside(a, b):
    return all(bl <= al and ah <= bh for al, ah, bl, bh in zip(a[3], a[4], b[3], b[4]))


def part(compare, period, k, n, cert, out1, list1, out2, list2):
    p, k, n = int(period), int(k), int(n)
    if not (59 <= p <= 70 and 1 <= k <= n):
        refuse("invalid part")
    edges = clean("P1", p, p, out1, list1)
    clean("P2", p, p, out2, list2)
    a, b = [compare.read(path).get(p, {}).get("Z", []) for path in (list1, list2)]
    for boxes in (a, b):
        for z in boxes:
            if not all(math.isfinite(x) and math.isfinite(y) and x <= y for x, y in zip(z[3], z[4])):
                refuse("invalid box interval")
    ia, ib = compare.index(a), compare.index(b)
    matched = [[] for _ in b]
    extra = pairs = 0
    for i, z in enumerate(a):
        js = compare.partners(z, b, ib)
        if len(js) > 1:
            refuse("P1 box meets multiple P2 boxes")
        if js:
            matched[js[0]].append(i)
        else:
            outside(z, cert, k, n)
            extra += 1
        # Any P1 overlap must be precisely the pair matched to one P2
        # box. In particular an unmatched box must be isolated.
        for h in compare.partners(z, a, ia):
            if h < i and (not js or h not in matched[js[0]]):
                refuse("unexplained overlap in P1")
    for j, z in enumerate(b):
        if len(compare.partners(z, b, ib)) != 1:
            refuse("overlap in P2")
        group = [a[i] for i in matched[j]]
        if not group:
            outside(z, cert, k, n)
            extra += 1
            continue
        if len(group) > 1:
            pairs += 1
            if len(group) != 2 or 2 * pairs > edges:
                refuse("unexplained multiple match")
            x, y = group
            # The inner box's zero must be the unique zero of the outer.
            if not (inside(x, y) or inside(y, x)):
                refuse("P1 edge boxes are not nested")
        if max(t[1] for t in group + [z]) > min(t[2] for t in group + [z]):
            refuse("matched traces differ")
    print(f"AGREE: {pairs} nested P1 edge pairs, {extra} zeros proved outside the part")
    return 0


if __name__ == "__main__":
    program, low, high, output, listing = sys.argv[1:]
    clean(program, int(low), int(high), output, listing)
