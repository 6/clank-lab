#!/usr/bin/env python3
"""Sides of the 1995 patterns, in interval arithmetic (needs mpmath). Side = m-1+s. Notation as in Section 5 of the paper."""
from pathlib import Path
from mpmath import iv, mp
iv.dps = 60; mp.dps = 60
r3 = iv.sqrt(iv.mpf(3))

def ripple(p, s):
    """z_p of the recursion (3)"""
    y = (1 + s) * r3 / 2; z = (1 + s) / 2
    for _ in range(p): z = 2 - iv.sqrt(4 / (1 + (z / y) ** 2) - y * y)
    return z

def meet(p, q, side):
    """the point at distance 1 from p and q, to the left (+1) or right (-1) of the direction from p to q"""
    dx, dy = q[0] - p[0], q[1] - p[1]; h = iv.sqrt(1 / (dx ** 2 + dy ** 2) - iv.mpf(1) / 4)
    return (p[0] + dx / 2 - side * dy * h, p[1] + dy / 2 + side * dx * h)

def cage(s):
    """D(s), the position of A11"""
    C = lambda r, i: ((r + s) / 2 + i, (r + s) * r3 / 2)
    A1 = (iv.mpf(0), iv.mpf(0)); A2 = C(1, 0); A3 = meet(A1, A2, -1)
    A4 = (A3[0] + iv.sqrt(1 - A3[1] ** 2), iv.mpf(0))
    A5 = (A2[0] + A4[0] - A3[0], A2[1] - A3[1])                 # rhombus A2 A3 A4 A5
    A6 = meet(C(2, 0), A5, 1); A7 = meet(C(3, 1), A6, 1); A8 = meet(C(2, 3), A7, 1)
    A10 = meet(A8, (A4[0] + 1, iv.mpf(0)), 1)
    return A10[0] + iv.sqrt(1 - A10[1] ** 2)

def cage_need(s):
    """the value D(s) - 7/2 - s/2 that z_{k-2} must reach"""
    return cage(s) - iv.mpf(7) / 2 - s / 2

def cage_bound(S="0.1548", N=1000):
    """lower bound of cage_need over 0 <= s <= S"""
    S = iv.mpf(S)
    return min(mp.mpf(cage_need(iv.mpf([(S * j / N).a, (S * (j + 1) / N).b])).a) for j in range(N))

def ripple_open(p, s):
    """True if z_p < (3-s)/2 is proved at the excess s (Lemma 10 then covers all smaller s and p)"""
    s = iv.mpf(s); return bool((ripple(p, s) - (3 - s) / 2).b < 0)

def cage_open(k, S):
    """True if z_{k-2}(s) < D(s) - 7/2 - s/2 is proved for all 0 <= s <= S. On [a, b], z_{k-2} is at most its value at b."""
    S = mp.mpf(iv.mpf(S).b); todo = [(mp.mpf(0), S)]
    while todo:
        a, b = todo.pop()
        try: gap = (cage_need(iv.mpf([a, b])) - ripple(k - 2, iv.mpf(b))).a
        except Exception: gap = -1                              # the root of an interval reaching below 0: split it
        if gap > 0: continue
        if b - a < S / 10**7: return False
        todo += [(a, (a + b) / 2), ((a + b) / 2, b)]
    return True

def excess(f, lo, hi):
    """the zero of the increasing function f, by bisection. f is undefined where the row has room to spare."""
    lo, hi = mp.mpf(lo), mp.mpf(hi)
    for _ in range(150):
        m = (lo + hi) / 2
        try: up = mp.mpf(f(iv.mpf(m)).mid) >= 0
        except Exception: up = True
        lo, hi = (lo, m) if up else (m, hi)
    return hi

# printed values of 1/side in the 1995 paper: n, m, steps, value
RIPPLE = [(30, 7, 2, "0.150761500215428"), (37, 8, 4, "0.132739196122383"), (56, 10, 5, "0.105229325597427"), (57, 10, 3, "0.104447019187802"),
          (79, 12, 6, "0.0871159038791759"), (93, 13, 4, "0.07978572868437232"), (106, 14, 7, "0.0742982999063026"), (254, 22, 11, "0.0467170396481042")]
CAGE = [(29, 3, "0.152172645377571"), (46, 4, "0.117208402974392"), (67, 5, "0.0952213722318656"), (92, 6, "0.0801405249366249"), (121, 7, "0.0691630188894699")]

def check_table(source, records):
    """Compare both halves of Table 1 in the paper with the exact input strings."""
    headings = {"1": "$n=T(2k)+1$ and $T(2k+1)+1$", "2": "$n=T(3k+1)+2$"}
    table, label, _ = source.partition(r"\label{tab:layers}")
    halves = table.rsplit(r"\begin{table}", 1)[-1].split(r"\begin{tabular}")[1:]
    if not label or len(halves) != 2:
        raise ValueError("expected both halves of Table 1")
    for (gain, heading), half in zip(headings.items(), halves):
        expected = [r"\multicolumn{4}{c}{" + heading + r"}\\",
                    r"$k$ & $M$ & $R$ & $\varepsilon$\\", r"\midrule"]
        for record in records:
            g, first, last, m, depth, eps, *_ = record.split()
            if g != gain:
                continue
            span = rf"$\ge{first}$" if last == "-" else f"${first}$--${last}$"
            expected.append(rf"{span} & ${m}$ & ${depth}$ & ${eps}$\\")
        body = half.split(r"\toprule", 1)[-1].split(r"\bottomrule", 1)[0]
        if body.strip().splitlines() != expected:
            raise ValueError(f"Table 1 disagrees with layers.txt for gain {gain}")


def check_printed_table():
    here = Path(__file__).resolve().parent
    paper = (here.parent / "paper" / "paper.tex").read_text(encoding="utf-8")
    rows = [line for line in (here / "layers.txt").read_text().splitlines()
            if line and not line.startswith("#")]
    check_table(paper, rows)
    try:
        check_table(paper.replace("$1468$ & $9$", "$1469$ & $9$", 1), rows)
    except ValueError:
        pass
    else:
        raise AssertionError("a changed Table 1 cell went undetected")
    print("Table 1 matches all layer records and a changed cell was rejected", flush=True)

def main():
    check_printed_table()
    b = cage_bound(); print("D(s) - 7/2 - s/2 on [0, 0.1548] is at least", mp.nstr(b, 6)); assert b > 1.37
    for n, m, p, v in RIPPLE:
        d = 1 / (m - 1 + excess(lambda s: ripple(p, s) - (3 - s) / 2, "0.1548", "0.8"))
        assert abs(d - mp.mpf(v)) < 6e-16, n
        print(n, mp.nstr(d, 17), "printed", v)
    for n, k, v in CAGE:
        s0 = 1 / mp.mpf(v) - 2 * k
        d = 1 / (2 * k + excess(lambda s: ripple(k - 2, s) - cage_need(s), s0 - mp.mpf("1e-6"), s0 + mp.mpf("1e-6")))
        assert abs(d - mp.mpf(v)) < 6e-16, n
        print(n, mp.nstr(d, 17), "printed", v)
if __name__ == "__main__": main()
