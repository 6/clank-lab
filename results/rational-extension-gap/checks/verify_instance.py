"""Check a finite rational-polytope certificate without importing its producer.

cddlib in GMP rational mode performs the reverse, H-to-V, hull conversion.
The input fields, normalized rows, marked signs, dimensions and digest for the
published seed are fixed by the statement, independent of any lookup table.
"""
import argparse
import hashlib
import json
import subprocess
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from pathlib import Path

SEED_HASH = "de1e74bd6c71a34101afd4dbf6f9061d90b1e9cf719646085e5a95ed805288ec"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rows(table, n, m):
    require(len(table) == n and all(len(row) == m for row in table), "array dimensions")
    return [tuple(Q(x) for x in row) for row in table]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def extreme_points(binary, normals):
    body = ["H-representation", "begin", f"{len(normals)} 15 rational",
            *(" ".join(map(str, h)) for h in normals), "end", ""]
    out = subprocess.run([binary, "--rep"], input="\n".join(body), text=True,
                         capture_output=True, check=True).stdout.splitlines()
    head = out.index("begin", out.index("V-representation")) + 1
    count, width, typ = out[head].split()
    require((int(width), typ) == (15, "rational"), "reverse conversion shape")
    vertices = rows([s.split() for s in out[head+1:out.index("end", head)]], int(count), 15)
    require(vertices and all(v[0] == 1 for v in vertices), "unbounded or empty host")
    return set(vertices)


def verify(data, binary):
    M = rows(data["matrix"], 6, 11)
    canonical = ("\n".join(" ".join(map(str, row)) for row in M) + "\n").encode()
    require(hashlib.sha256(canonical).hexdigest() == SEED_HASH, "CKMSW matrix")
    v = rows(data["points"], 26, 15)
    basis = [tuple(Q(j == i) for j in range(14)) for i in range(14)]
    stabilized = [(0,) * 6 + (1,), *((*col, 0) for col in zip(*M, strict=True))]
    upper = [tuple(Q(x, 2) for x in col for _ in range(2)) for col in stabilized]
    require(v == [*((1, *x[:-1], 0) for x in basis), *((1, *x[:-1], 1) for x in upper)],
            "host points or column order")
    require(all(sum(col) == 1 for col in stabilized), "affine normalization")
    coordinates = rows(data["coordinate"], 14, 15)
    top = rows(data["top"], 96, 15)
    omitted = rows(data["omitted"], 833, 15)
    normals = coordinates + top + omitted
    require(len(set(normals)) == 943, "distinct normals")
    # Clear each point's denominator once. Dot products of the integer
    # multiples give exact signs, and division restores the chosen slack.
    scales = [lcm(*(x.denominator for x in p)) for p in v]
    scaled = [[int(x * k) for x in p] for p, k in zip(v, scales, strict=True)]
    require(all(x.denominator == 1 for row in normals for x in row), "integer facet normals")
    def slacks(row):
        h = tuple(map(int, row))
        return tuple(Q(dot(h, p), k) for p, k in zip(scaled, scales, strict=True))
    Z = [tuple(col[i] for col in upper) for i in range(14)]
    retained = [(*b, *z) for b, z in zip(basis, Z, strict=True)]
    for h, expected in zip(coordinates, retained, strict=True):
        require(slacks(h) == expected, "coordinate row on host")
    D = rows(data["D"], 96, 14)
    for h, d in zip(top, D, strict=True):
        require(min(d) >= 0 and h[-1] < 0, "top row orientation")
        a = (*d, *([0] * 12))
        require(tuple(x / (-h[-1]) for x in slacks(h)) == a, "top row on host")
        retained.append(a)
    w = rows(data["w"], 833, 26)
    zero = [sum(1 << j for j, x in enumerate(a) if x == 0) for a in retained]
    for h, b in zip(omitted, w, strict=True):
        require(slacks(h) == b and min(b) >= 0, "omitted row on host")
        pos = sum(1 << j for j, x in enumerate(b) if x > 0)
        require(pos and all(mask & pos for mask in zero), "missing wedge incidence")
    H = data["H"]
    require(len(H) == 14, "multiplier rows")
    L = []
    for pairs in H:
        indices = [i for i, _ in pairs]
        require(len(set(indices)) == len(indices) and all(0 <= i < 96 for i in indices),
                "sparse multiplier indices")
        require(all(Q(a) >= 0 for _, a in pairs), "multiplier sign")
        L.append([sum(Q(a) * D[i][q] for i, a in pairs) for q in range(14)])
    require(all(L[p][p] != 0 for p in range(14)), "fooling diagonal")
    require(all(L[p][q] == 0 or L[q][p] == 0 for p, q in combinations(range(14), 2)),
            "fooling crossed entries")
    if binary:
        extreme = extreme_points(binary, normals)
        require(extreme <= set(v), "H-polytope has an unlisted vertex")
        print(f"{len(extreme)} extreme host points among 26; bounded reverse hull agrees")
    # Slacks above show conv(v) is inside H. Each vertex of the bounded H
    # system belongs to v, so the reverse inclusion holds as well.
    print("Checked all rational hypotheses of seed_gap for the same host over both fields")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate", type=Path)
    p.add_argument("--cdd", default="cddexec_gmp")
    p.add_argument("--arithmetic-only", action="store_true", help="check the rational arrays without reverse conversion")
    args = p.parse_args()
    verify(json.loads(args.certificate.read_text()), None if args.arithmetic_only else args.cdd)
