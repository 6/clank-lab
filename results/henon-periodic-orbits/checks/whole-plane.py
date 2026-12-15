#!/usr/bin/env python3
"""The searches of the whole plane (the paper's Appendix E), from their rows.

Usage: whole-plane.py ROWS

ROWS is ../data/whole-plane.txt: blocks "== NAME", "$ COMMAND" and what the
program printed. The script checks, and exits 1 with "FAIL: ..." where one fails:

- P1 (commands "p1 7 5 3 10 P Q [- K N]", slice K of N of x_0): for every
  period 1..36 the slices of its runs are 0..N-1, each once; every row has no
  sink, no undecided box (unproved 0) and no listed enclosure that reaches the
  edge of its cell (edge 0), and every box listed is a saddle. With edge 0
  each listed zero lies in the interior of the cell where it is listed, and
  the cells where a search ends meet only on their boundaries, so no zero is
  listed twice: the number listed is the number Z_p of fixed points of H^p.
- P2 (commands "p2 search 7 5 3 10 P Q LIST DOMAIN"): its search of the whole
  square at periods 1..24 lists Z_p boxes at each, all saddles, nothing
  undecided; its strips at period 31 ("rect X1LO X1HI X0LO X0HI") have
  x_{p-1} in [-10/7, 10/7] and x_0 intervals that tile [-10/7, 10/7]; by
  Lemma 3 every zero lies in [-10/7, 10/7]^p, so every zero is listed by some
  strip, and the sum of the strips' boxes, an upper bound of Z_31 (a zero on a
  line between two strips may be listed twice), must equal P1's Z_31.

It then prints Z_p, the number N_d = (Z_d - sum of e N_e over the divisors
e < d of d) / d of orbits of least period d, which must be a whole number
>= 0, and the totals over d <= 30.
"""
import sys
from fractions import Fraction


def fail(msg):
    print(f"FAIL: {msg}")
    sys.exit(1)


def read_runs(path):
    runs = []
    for line in open(path):
        line = line.rstrip("\n")
        if line.startswith("== "):
            runs.append([line[3:].strip(), None, []])
        elif not runs:
            continue
        elif line.startswith("$ ") and runs[-1][1] is None:
            runs[-1][1] = line[2:].split()
        else:
            runs[-1][2].append(line)
    for name, cmd, _ in runs:
        if not cmd:
            fail(f"run {name} has no command line")
    return runs


def main(argv):
    if len(argv) != 1:
        sys.exit(__doc__)
    runs = read_runs(argv[0])
    R = Fraction(10, 7)
    slices = {}      # p -> {K: found}, with the one N of the period
    nslices = {}
    p2 = {}
    strips = []
    for name, cmd, lines in runs:
        if cmd[0] == "p1":
            if cmd[1:5] != ["7", "5", "3", "10"]:
                fail(f"run {name}: not at a = 7/5, b = 3/10")
            lo, hi = int(cmd[5]), int(cmd[6])
            k, n = (int(cmd[8]), int(cmd[9])) if len(cmd) >= 10 else (0, 1)
            head, got = None, set()
            for line in lines:
                f = line.split()
                if f[:3] == ["period", "found", "saddles"]:
                    head = f
                elif head and len(f) >= len(head) and f[0].isdigit():
                    r = dict(zip(head, f))
                    p = int(r["period"])
                    if not lo <= p <= hi or p in got:
                        fail(f"run {name}: a row for period {p}")
                    got.add(p)
                    if (r["sinks"], r["unproved"], r["edge"]) != ("0", "0", "0") or r["found"] != r["saddles"]:
                        fail(f"run {name}, period {p}: sinks {r['sinks']}, unproved {r['unproved']}, edge {r['edge']}, "
                             f"found {r['found']}, saddles {r['saddles']}")
                    if nslices.setdefault(p, n) != n:
                        fail(f"period {p}: runs in {nslices[p]} and in {n} slices")
                    if k in slices.setdefault(p, {}):
                        fail(f"period {p}: slice {k} of {n} twice")
                    slices[p][k] = int(r["found"])
            if got != set(range(lo, hi + 1)):
                fail(f"run {name}: rows for periods {sorted(got)}, not {lo}..{hi}")
        elif cmd[:2] == ["p2", "search"]:
            if cmd[2:6] != ["7", "5", "3", "10"]:
                fail(f"run {name}: not at a = 7/5, b = 3/10")
            lo, hi, dom = int(cmd[6]), int(cmd[7]), cmd[9:]
            rows = {}
            for line in lines:
                f = line.split()
                if f[:1] == ["S"]:
                    p = int(f[1])
                    s = dict(zip(["zeros", "saddles", "sinks", "trace_only", "unproved"], map(int, f[2:7])))
                    if p in rows or not lo <= p <= hi:
                        fail(f"run {name}: an S line for period {p}")
                    if s["zeros"] != s["saddles"] or s["sinks"] or s["trace_only"] or s["unproved"]:
                        fail(f"run {name}, period {p}: {s}")
                    rows[p] = s["zeros"]
            if set(rows) != set(range(lo, hi + 1)):
                fail(f"run {name}: S lines for periods {sorted(rows)}, not {lo}..{hi}")
            if dom == ["whole"]:
                for p, z in rows.items():
                    if p in p2:
                        fail(f"P2's whole-square search at period {p} twice")
                    p2[p] = z
            elif dom[:1] == ["rect"] and lo == hi == 31:
                x1lo, x1hi, x0lo, x0hi = map(Fraction, dom[1:5])
                if (x1lo, x1hi) != (-R, R):
                    fail(f"run {name}: x_(p-1) is not searched on [-10/7, 10/7]")
                strips.append((x0lo, x0hi, rows[31], name))
            else:
                fail(f"run {name}: a domain this script does not know: {' '.join(dom)}")
        else:
            fail(f"run {name}: a program this script does not know: {cmd[0]}")
    Z = {}
    for p in range(1, 37):
        if p not in slices or sorted(slices[p]) != list(range(nslices[p])):
            fail(f"period {p}: P1's slices {sorted(slices.get(p, {}))} of {nslices.get(p)} are not all of them")
        Z[p] = sum(slices[p].values())
    if sorted(p2) != list(range(1, 25)):
        fail(f"P2's whole-square search covers periods {sorted(p2)}, not 1..24")
    for p in range(1, 25):
        if p2[p] != Z[p]:
            fail(f"period {p}: P2 lists {p2[p]} boxes on the whole square, P1 {Z[p]} zeros")
    strips.sort()
    edge = -R
    for x0lo, x0hi, _, name in strips:
        if x0lo != edge or x0hi <= x0lo:
            fail(f"the strips at period 31 do not tile [-10/7, 10/7] in x_0 (at {name})")
        edge = x0hi
    if edge != R or not strips:
        fail("the strips at period 31 do not reach 10/7")
    total31 = sum(s[2] for s in strips)
    if total31 != Z[31]:
        fail(f"period 31: P2's {len(strips)} strips list {total31} boxes, P1 {Z[31]} zeros")
    N = {}
    for d in range(1, 37):
        rest = Z[d] - sum(e * N[e] for e in range(1, d) if d % e == 0)
        if rest < 0 or rest % d:
            fail(f"period {d}: {rest} points left for orbits of least period {d}")
        N[d] = rest // d
    print("p Z_p N_p")
    for p in range(1, 37):
        print(p, Z[p], N[p])
    print(f"P1: periods 1..36 complete, every zero a saddle, none undecided, none listed at a cell's edge")
    print(f"P2: periods 1..24 on the whole square equal P1's numbers; at period 31 {len(strips)} strips "
          f"tile the square and list {total31} boxes, P1's Z_31")
    print(f"orbits of least period at most 30: {sum(N[d] for d in range(1, 31))}, "
          f"with {sum(d * N[d] for d in range(1, 31))} points")
    print("WHOLE PLANE ROWS PASS")
    return 0


sys.exit(main(sys.argv[1:]))
