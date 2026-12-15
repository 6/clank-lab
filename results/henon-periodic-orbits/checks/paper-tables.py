#!/usr/bin/env python3
"""Tables 1 and 2 of the paper, recomputed from the rows in ../data/.

Usage: paper-tables.py PAPER DATA

PAPER is paper.tex; DATA the folder with periods.tsv and sink-tests.txt. Every
cell of the two tables and the numbers in their captions are read from the
LaTeX source and compared with what the rows give; nothing in this script
fixes a value of either table.

Table 1 (label tab:boxes): one cell triple per period 36..70: the period, the
number of boxes P2 listed (column p2_zeros of periods.tsv) and the smallest
|trace| at their zeros (p2_min_abs_trace, itself a lower bound) rounded down
to three significant digits, "--" where P2 listed no box. periods.tsv must
have no box of either program below period 36, and the caption's two sums
are those of p2_zeros over periods 1..58 and 59..70.

Table 2 (label tab:sinks): one row per test: the period, a and b, and the
first program's outcome. The rows of sink-tests.txt for that period give a and
b (the arguments of every run, as exact fractions, must equal the decimals of
the table) and the outcome: "sink certified" when P1's row has a sink and no
undecided box, "N boxes undecided" when it has no sink and N undecided boxes.
The caption's "The second program certifies the sink at all five." requires
that at each test every run of P2 proves a sink and leaves nothing undecided.

Prints one line per table and exits 0 when everything agrees; else prints
"FAIL: ..." for the first difference and exits 1.
"""
import re
import sys
from decimal import Decimal, ROUND_DOWN
from fractions import Fraction


def fail(msg):
    print(f"FAIL: {msg}")
    sys.exit(1)


def table_body(tex, label):
    """The rows between \\midrule and \\bottomrule of the tabular in the table with this label, and the caption."""
    m = re.search(r"\\begin\{table\}(?:(?!\\end\{table\}).)*?\\label\{" + re.escape(label) + r"\}(?:(?!\\begin\{table\}).)*?\\end\{table\}",
                  tex, re.S)
    if not m:
        # the label follows the caption, after the tabular
        m = re.search(r"\\begin\{table\}((?:(?!\\begin\{table\}).)*?)\\label\{" + re.escape(label) + r"\}", tex, re.S)
    if not m:
        fail(f"no table labelled {label}")
    block = m.group(0)
    body = re.search(r"\\midrule(.*?)\\bottomrule", block, re.S)
    cap = re.search(r"\\caption\{(.*)\}\\label\{" + re.escape(label) + r"\}", block, re.S)
    if not body or not cap:
        fail(f"table {label}: no \\midrule ... \\bottomrule or no caption")
    rows = [r.strip() for r in body.group(1).split("\\\\")]
    return [r for r in rows if r], cap.group(1)


def cell(text):
    return text.replace("\\,", "").replace("$", "").strip()


def integer(text, where):
    t = cell(text)
    if not re.fullmatch(r"[0-9]+", t):
        fail(f"{where}: {text.strip()!r} is not a whole number")
    return int(t)


def floor3(value):
    """value > 0 rounded down to three significant digits, as d.dd\\cdot10^{e}"""
    v = Decimal(value)
    e = v.adjusted()
    m = (v.scaleb(-e)).quantize(Decimal("0.01"), rounding=ROUND_DOWN)
    return f"{m}\\cdot10^{{{e}}}"


def read_periods(path):
    rows = {}
    with open(path) as fh:
        head = fh.readline().rstrip("\n").split("\t")
        for line in fh:
            r = dict(zip(head, line.rstrip("\n").split("\t")))
            rows[int(r["period"])] = r
    return rows


def check_table1(tex, periods):
    rows, cap = table_body(tex, "tab:boxes")
    seen = {}
    for r in rows:
        cells = r.split("&")
        if len(cells) % 3:
            fail(f"Table 1: a row without whole groups of three cells: {r!r}")
        for i in range(0, len(cells), 3):
            pc, bc, tc = cells[i:i + 3]
            if not cell(pc) and not cell(bc) and not cell(tc):
                continue
            p = integer(pc, "Table 1, a period")
            if p in seen:
                fail(f"Table 1: period {p} twice")
            seen[p] = (integer(bc, f"Table 1, period {p}, boxes"), cell(tc))
    if sorted(seen) != list(range(36, 71)):
        fail(f"Table 1: the periods are {sorted(seen)}, not 36..70")
    for p in range(1, 36):
        r = periods[p]
        if r["p1_zeros"] != "0" or r["p2_zeros"] != "0":
            fail(f"periods.tsv lists boxes at period {p}, which Table 1 leaves out")
    for p, (boxes, bound) in sorted(seen.items()):
        r = periods[p]
        if boxes != int(r["p2_zeros"]):
            fail(f"Table 1, period {p}: {boxes} boxes, the rows give {r['p2_zeros']}")
        if int(r["p2_zeros"]) == 0:
            want = "--"
        else:
            if int(r["p2_saddles"]) != int(r["p2_zeros"]) or r["p2_min_abs_trace"] == "-":
                fail(f"periods.tsv, period {p}: not every box of P2 a saddle")
            want = floor3(r["p2_min_abs_trace"])
        if bound != want:
            fail(f"Table 1, period {p}: smallest |trace| {bound!r}, the rows give {want!r} "
                 f"(from {r['p2_min_abs_trace']}, rounded down)")
    low = sum(int(periods[p]["p2_zeros"]) for p in range(1, 59))
    high = sum(int(periods[p]["p2_zeros"]) for p in range(59, 71))
    m = re.search(r"\$([0-9\\,]+)\$ for \$p\\le58\$ and \$([0-9\\,]+)\$ for \$59\\le p\\le70\$", cap)
    if not m:
        fail("Table 1: the caption does not give the two sums in the expected form")
    if (integer(m.group(1), "caption"), integer(m.group(2), "caption")) != (low, high):
        fail(f"Table 1, caption: {cell(m.group(1))} and {cell(m.group(2))}, the rows give {low} and {high}")
    print(f"Table 1 equals the rows: periods 36..70, boxes and smallest |trace| rounded down; "
          f"caption {low} and {high}")


def read_runs(path):
    """[(name, command fields, output lines)] from a file of blocks "== NAME", "$ COMMAND", output."""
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
            fail(f"{path}: run {name} has no command line")
    return runs


def p1_row(name, lines, p):
    """P1's row for period p, by the names of its header."""
    head = None
    for line in lines:
        f = line.split()
        if f[:3] == ["period", "found", "saddles"]:
            head = f
        elif head and f and f[0] == str(p) and len(f) == len(head):
            return {k: v for k, v in zip(head, f)}
    fail(f"run {name}: no row of P1 for period {p}")


def p2_row(name, lines, p):
    """P2's S line for period p."""
    s = None
    for line in lines:
        f = line.split()
        if f[:2] == ["S", str(p)]:
            if s:
                fail(f"run {name}: two S lines for period {p}")
            s = dict(zip(["zeros", "saddles", "sinks", "trace_only", "unproved"], map(int, f[2:7])))
    if not s:
        fail(f"run {name}: no S line for period {p}")
    return s


def check_table2(tex, runs):
    rows, cap = table_body(tex, "tab:sinks")
    if "The second program certifies the sink at all five." not in " ".join(cap.split()):
        fail("Table 2: the caption does not say that the second program certifies the sink at all five")
    if len(rows) != 5:
        fail(f"Table 2 has {len(rows)} rows, not five")
    done = []
    for r in rows:
        cells = [cell(c) for c in r.split("&")]
        if len(cells) != 4:
            fail(f"Table 2: a row without four cells: {r!r}")
        p = integer(cells[0], "Table 2, a period")
        a, b = Fraction(Decimal(cells[1])), Fraction(Decimal(cells[2]))
        mine = [x for x in runs if re.fullmatch(rf"p[12]-sink-{p}(-.*)?", x[0])]
        p1 = [x for x in mine if x[0].startswith("p1-")]
        p2 = [x for x in mine if x[0].startswith("p2-")]
        if len(p1) != 1 or not p2:
            fail(f"Table 2, period {p}: sink-tests.txt has {len(p1)} runs of P1 and {len(p2)} of P2")
        name, cmd, lines = p1[0]
        prog = cmd[0].split("/")[-1]
        if prog not in ("p1", "p1arb") or len(cmd) < 7 or cmd[5:7] != [str(p), str(p)]:
            fail(f"run {name}: not a run of P1 at period {p}: {' '.join(cmd)}")
        if (Fraction(int(cmd[1]), int(cmd[2])), Fraction(int(cmd[3]), int(cmd[4]))) != (a, b):
            fail(f"Table 2, period {p}: a = {cells[1]}, b = {cells[2]}, but P1 ran at a = {cmd[1]}/{cmd[2]}, b = {cmd[3]}/{cmd[4]}")
        row = p1_row(name, lines, p)
        sinks, unproved = int(row["sinks"]), int(row["unproved"])
        if sinks > 0 and unproved == 0:
            want = "sink certified"
        elif sinks == 0 and unproved > 0:
            want = f"{unproved} boxes undecided" if unproved > 1 else "1 box undecided"
        else:
            fail(f"run {name}: {sinks} sinks and {unproved} undecided boxes, an outcome Table 2 has no words for")
        if cells[3] != want:
            fail(f"Table 2, period {p}: the first program's outcome is {cells[3]!r}, its row gives {want!r}")
        for name2, cmd2, lines2 in p2:
            if cmd2[:2] != ["p2", "search"] or cmd2[6:8] != [str(p), str(p)]:
                fail(f"run {name2}: not a search of P2 at period {p}: {' '.join(cmd2)}")
            if (Fraction(int(cmd2[2]), int(cmd2[3])), Fraction(int(cmd2[4]), int(cmd2[5]))) != (a, b):
                fail(f"Table 2, period {p}: P2's run {name2} has other parameters than the table")
            s = p2_row(name2, lines2, p)
            if s["sinks"] < 1 or s["unproved"] or s["trace_only"]:
                fail(f"Table 2, period {p}: P2's run {name2} does not certify a sink ({s})")
        done.append(f"{p}: P1 {row['found']} listed, {sinks} sinks, {unproved} undecided; P2 {len(p2)} runs, each a sink")
    print("Table 2 equals the rows: " + "; ".join(done))


def main(argv):
    if len(argv) != 2:
        sys.exit(__doc__)
    tex = open(argv[0], encoding="utf-8").read()
    check_table1(tex, read_periods(f"{argv[1]}/periods.tsv"))
    check_table2(tex, read_runs(f"{argv[1]}/sink-tests.txt"))
    print("TABLES MATCH")
    return 0


sys.exit(main(sys.argv[1:]))
