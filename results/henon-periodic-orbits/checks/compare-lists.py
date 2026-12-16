#!/usr/bin/env python3
"""Agreement of two search lists in the format of checks/README.md.

Usage: compare-lists.py A B [PMIN PMAX]
       compare-lists.py --part P K N CERT P1_OUT P1_LIST P2_OUT P2_LIST
The second form checks saddle counts and boundary exceptions (see check_search.py).
With PMIN PMAX only the periods in that range are read and compared (a
list may cover more). Comparing a list with itself tests that its Z boxes
are pairwise disjoint. A and B hold lines  Z p KIND TRLO TRHI LO_0 HI_0 ...,  T p TRLO TRHI LO_0 HI_0 ...
and  U p LO_0 HI_0 ...  with bounds as C99 hexadecimal doubles. Per period:
  - the Z boxes of each file must be pairwise disjoint;
  - every Z box of one file must intersect exactly one Z or T box of the other;
  - a Z box matched to a Z box must have the same KIND and intersecting traces.
All comparisons are exact (doubles compared as doubles). Exit status 0 if
every period agrees and neither file has a U line or an UNDECIDED zero.
"""
import bisect
import sys
from array import array


def read(path, pmin=0, pmax=10 ** 9):
    per = {}
    for line in open(path):
        if line[:1] not in ("Z", "T", "U"):
            continue
        p = int(line.split(None, 2)[1])
        if not pmin <= p <= pmax:
            continue
        f = line.split()
        rec = per.setdefault(p, {"Z": [], "T": [], "U": 0})
        if f[0] == "U":
            rec["U"] += 1
            continue
        kind = f[2] if f[0] == "Z" else "TRACE"
        rest = f[3:] if f[0] == "Z" else f[2:]
        v = [float.fromhex(s) for s in rest]
        if len(v) != 2 + 2 * p:
            raise SystemExit(f"{path}: wrong number of fields in a line of period {p}")
        rec[f[0]].append((kind, v[0], v[1], array("d", v[2::2]), array("d", v[3::2])))      # kind, trlo, trhi, lows, highs
    return per


def meets(a, b):
    return all(al <= bh and bl <= ah for al, ah, bl, bh in zip(a[3], a[4], b[3], b[4]))


def index(boxes):
    """boxes sorted by the lower bound of x_0, with the largest x_0 width"""
    order = sorted(range(len(boxes)), key=lambda i: boxes[i][3][0])
    lows = [boxes[i][3][0] for i in order]
    wmax = max((boxes[i][4][0] - boxes[i][3][0] for i in order), default=0.0)
    return order, lows, wmax


def partners(box, boxes, idx):
    """indices of the boxes that intersect box"""
    order, lows, wmax = idx
    lo0, hi0 = box[3][0], box[4][0]
    out = []
    k = bisect.bisect_left(lows, lo0 - wmax)
    while k < len(order) and lows[k] <= hi0:
        if meets(box, boxes[order[k]]):
            out.append(order[k])
        k += 1
    return out


def periods(path, pmin, pmax):
    out = set()
    for line in open(path):
        if line[:1] in ("Z", "T", "U"):
            p = int(line.split(None, 2)[1])
            if pmin <= p <= pmax:
                out.add(p)
    return out


def main():
    pmin, pmax = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 10 ** 9)
    todo = sorted(periods(sys.argv[1], pmin, pmax) | periods(sys.argv[2], pmin, pmax))
    ok = True
    print("period Z_A T_A U_A Z_B T_B U_B matched overlaps_within_A overlaps_within_B unmatched_A unmatched_B ambiguous kind_or_trace_differs")
    for p in todo:                      # one period at a time, so that long lists fit in memory
        empty = {"Z": [], "T": [], "U": 0}
        a = read(sys.argv[1], p, p).get(p, empty)
        b = read(sys.argv[2], p, p).get(p, empty)
        within = []
        for rec in (a, b):
            idx = index(rec["Z"])
            within.append(sum(len(partners(z, rec["Z"], idx)) - 1 for z in rec["Z"]) // 2)
        matched = differs = 0
        un = [0, 0]
        amb = 0
        for side, (x, y) in enumerate(((a, b), (b, a))):
            allb = y["Z"] + y["T"]
            idx = index(allb)
            for z in x["Z"]:
                ps = partners(z, allb, idx)
                if len(ps) == 0:
                    un[side] += 1
                elif len(ps) > 1:
                    amb += 1
                else:
                    o = allb[ps[0]]
                    if side == 0:
                        matched += 1
                    if o[0] != "TRACE" and (o[0] != z[0] or o[1] > z[2] or z[1] > o[2]):
                        differs += 1
                    if o[0] == "TRACE" and (o[1] > z[2] or z[1] > o[2]):
                        differs += 1
        undecided = sum(z[0] == "UNDECIDED" for z in a["Z"] + b["Z"])
        bad = within[0] or within[1] or un[0] or un[1] or amb or differs or a["U"] or b["U"] or undecided
        ok = ok and not bad
        print(p, len(a["Z"]), len(a["T"]), a["U"], len(b["Z"]), len(b["T"]), b["U"], matched, within[0], within[1], un[0], un[1], amb, differs,
              "" if not bad else "DISAGREE" if (within[0] or within[1] or un[0] or un[1] or amb or differs) else "UNPROVED")
    print("AGREE at every period" if ok else "NOT in agreement (see the rows marked)")
    return 0 if ok else 1


if sys.argv[1:2] == ["--part"]:
    from check_search import part
    sys.exit(part(sys.modules[__name__], *sys.argv[2:]))
sys.exit(main())
