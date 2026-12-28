#!/usr/bin/env python3
"""Run every computation the paper cites. Needs Python 3 with mpmath, and g++ (or CXX) with 128-bit integers. Uses two processes."""
import os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); f = lambda *p: os.path.join(here, *p); py = sys.executable
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"                       # leave no __pycache__ behind
def run(*a, fail=False):
    r = subprocess.run([str(x) for x in a], capture_output=True, text=True)
    assert (r.returncode != 0) == fail, (a, r.stdout, r.stderr)
    return r.stdout.strip()
def layer(line, d):
    """one row of Table 1: build the layer, check it exactly, check that the 1995 patterns don't close at its excess, and that a changed copy is rejected"""
    g, k0, k1, M, R, eps, a, b, c, core = line.split(); out = os.path.join(d, f"layer_{M}.txt"); tail = k1 == "-"
    if tail: run(py, f("make_layer.py"), M, R, eps, {"10900": "0.228", "17000": "0.225"}[M], c, f("cores", core), out)
    else: run(py, f("make_piece.py"), M, R, eps, a, b, c, f("cores", core), out, "-", 10)
    x = run(py, f("check_layer.py"), out); assert x.startswith(f"PASS M={M} R={R} eps={float(eps)} ") and x.endswith(f"gain={g}"), x
    assert int(M) <= (2 * int(k0) if g == "1" else 3 * int(k0) + 1)
    if tail: assert float(eps) < 0.1547                           # Propositions 8 and 9 give the excess above 2/sqrt(3)-1 for every k
    else:
        code = f"import sides; assert sides.ripple_open({k1}, '{eps}')" + (f"; assert sides.cage_open({k1}, '{eps}')" if g == "1" else "")
        assert subprocess.run([py, "-c", code], cwd=here).returncode == 0, line
    L = open(out).read().split("\n"); i = len(L) // 3; p, q = L[i].split(); L[i] = f"{int(p) + 10**6} {q}"        # one point moved by 1e-6
    open(out, "w").write("\n".join(L)); run(py, f("check_layer.py"), out, fail=True); os.remove(out)
    return f"k = {k0} to {k1}: {x}"
def single(d):
    """k = 720: all points of the packing"""
    exe, pts = os.path.join(d, "check"), os.path.join(d, "points.bin")
    run(os.environ.get("CXX", "g++"), "-O2", "-o", exe, f("check_exact.cpp"))
    run(py, f("make_single.py"), 1440, 9, "0.17843527", 70, 70, f("cores", "middle_1440.txt"), os.path.join(d, "single.txt"), pts)
    x = run(exe, pts); n, S = map(int, re.search(r"PASS n=(\d+) S=(\d+)", x).groups()); assert n == 1440 * 1441 // 2 + 1 and S <= 1439178436800000
    assert subprocess.run([py, "-c", "import sides; assert sides.ripple_open(720, '0.178437')"], cwd=here).returncode == 0
    return "k = 720: " + x
rows = [l for l in open(f("layers.txt")) if l[0] != "#"]
for g, k in (("1", 734), ("2", 759)):                              # the ranges join up and the last one has no end
    for l in rows:
        t = l.split()
        if t[0] == g: assert k is not None and int(t[1]) <= k; k = None if t[2] == "-" else int(t[2]) + 1
    assert k is None
with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(2) as ex:
    jobs = [ex.submit(run, py, f("sides.py")), ex.submit(single, d)] + [ex.submit(layer, l, d) for l in rows]
    for j in jobs: print(j.result(), flush=True)
print("ALL CHECKS PASS")
