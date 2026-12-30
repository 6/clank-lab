#!/usr/bin/env python3
"""Recompute the paper tables, TikZ and README diagram from the checked data."""
import json
import re
import sys
from pathlib import Path

from check_lrup import verify_lrat

HERE = Path(__file__).resolve().parent
PUBLIC = HERE.parent


def bounds(cells):
    xs, ys = zip(*cells)
    return min(xs), max(xs) + 1, min(ys), max(ys) + 1


def placement_row(tile, placement):
    """Recover the affine map by matching the actual cell sets."""
    cells = set(map(tuple, placement["cells"]))
    x0, x1, y0, y1 = bounds(cells)
    rotated = tile
    for deg, axes in enumerate((("x", "y"), ("-y", "x"), ("-x", "-y"), ("y", "-x"))):
        left, _, bottom, _ = bounds(rotated)
        dx, dy = x0 - left, y0 - bottom
        if {(x + dx, y + dy) for x, y in rotated} == cells:
            break
        rotated = {(-y, x) for x, y in rotated}
    else:
        raise ValueError("No rotation matches placement")
    if placement["rot_deg"] != 90 * deg or placement["origin"] != [x0, y0]:
        raise ValueError("Incorrect placement metadata")

    def term(axis, shift):
        if axis.startswith("-"):
            return f"{shift} - {axis[1]}"
        return f"{axis} + {shift}" if shift else axis

    return (f"g_{placement['label']}", rf"{90 * deg}^\circ",
            rf"({term(axes[0], dx)},\, {term(axes[1], dy)})",
            rf"[{x0}, {x1}) \times [{y0}, {y1})")


def sat_rows(folder, area):
    rows = []
    for path in folder.glob("*.meta.json"):
        meta = json.loads(path.read_text())
        a, b = meta["width"], meta["height"]
        k, remainder = divmod(a * b, area)
        if remainder:
            raise ValueError("Nonintegral copy count")
        name = f"k{k}_{a}x{b}"
        cnf = folder / (name + ".cnf")
        proof = HERE / "evidence" / (name + ".lrat")
        lines = cnf.read_text().splitlines()
        variables = max(abs(int(lit)) for line in lines[1:] for lit in line.split())
        stats = (len(meta["placements"]), variables, len(lines) - 1,
                 verify_lrat(cnf, proof), proof.stat().st_size)
        rows.append(((k, a, b), stats))
    for case, stats in sorted(rows):
        yield (str(case), *(f"{n:,}".replace(",", "{,}") for n in stats))


def check_table(tex, name, heading, rows):
    tables = re.findall(r"\\begin{table}.*?\\end{table}", tex, re.S)
    table, = [t for t in tables if r"\label{tab:" + name + "}" in t]
    body, = re.findall(r"\\toprule(.*?)\\bottomrule", table, re.S)
    expected = "\n".join(" & ".join(f"${v}$" for v in row) + r" \\" for row in rows)
    expected = heading + r" \\ \midrule " + expected
    if body.split() != expected.split():
        sys.exit(f"Table {name} mismatch. Expected:\n{expected}")


def outline(cells):
    """Trace the single staircase boundary, keeping only its turns."""
    edges = set()
    for x, y in cells:
        corners = [(x, y), (x+1, y), (x+1, y+1), (x, y+1)]
        for a, b in zip(corners, corners[1:] + corners[:1]):
            if (b, a) in edges:
                edges.remove((b, a))
            else:
                edges.add((a, b))
    successor = dict(edges)
    start = min(successor)
    path = [start]
    while successor[path[-1]] != start:
        path.append(successor.pop(path[-1]))
    if len(path) != len(edges):
        raise ValueError("Expected a single boundary")
    return [(x, y) for i, (x, y) in enumerate(path)
            if path[i-1][0] != path[(i+1) % len(path)][0]
            and path[i-1][1] != path[(i+1) % len(path)][1]]


def label_point(cells):
    # Use the interior cell nearest the centroid, with deterministic tie breaking.
    sx, sy = map(sum, zip(*cells))
    inner = [(x, y) for x, y in cells
             if all((x+i, y+j) in cells for i, j in ((0,1),(0,-1),(1,0),(-1,0)))]
    _, x, y = min(((len(cells)*x-sx)**2 + (len(cells)*y-sy)**2, x, y) for x, y in inner)
    return x + 0.5, y + 0.5


def figures(tile, placements):
    _, w, _, h = bounds(tile)
    _, W, _, H = bounds(set.union(*placements.values()))
    heights = [sum(u == x for u, y in tile) for x in range(w)]
    colors = [("blue!22", "#c7dafa"), ("red!20", "#ffcccc"), ("green!22", "#c7f3cc"),
              ("orange!26", "#ffdeb6"), ("violet!20", "#e5ccef"), ("teal!22", "#bce7e4")]
    tikz = [r"\begin{tikzpicture}[scale=0.38]"]
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" '
           f'viewBox="-1 -2 {w+W+6} {H+4}" width="680" font-family="sans-serif" text-anchor="middle">',
           '<rect x="-1" y="-2" width="100%" height="100%" fill="white"/>']
    for offset, bottom, pieces, width, height in [
            (0, (H-h)//2, {"": tile}, w, h), (w+4, 0, placements, W, H)]:
        tikz.append(rf"  \begin{{scope}}[shift={{({offset},{bottom})}}]")
        svg.append(f'  <g transform="translate({offset} {H-bottom})">')
        paths = []
        for (label, cells), (ink, color) in zip(pieces.items(), colors):
            vertices = outline(cells)
            path = " -- ".join(f"({x},{y})" for x, y in vertices) + " -- cycle;"
            paths.append(path)
            tikz.append(rf"    \fill[{ink}] {path}")
            points = " ".join(f"{x},{-y}" for x, y in vertices)
            svg.append(f'    <polygon points="{points}" fill="{color}" stroke="#17233a" stroke-width=".09"/>')
        tikz.append(r"    \begin{scope}")
        if not offset:
            tikz.append(r"      \clip " + paths[0])
        tikz.extend([rf"      \draw[step=1,gray!55,very thin] (0,0) grid ({width},{height});",
                     r"    \end{scope}"])
        tikz.extend(r"    \draw[thick,black] " + path for path in paths)
        grid = " ".join(f"M{x} 0V{-height if offset else -heights[x]}" for x in range(1, width))
        grid += " " + " ".join(f"M0 {-y}H{width if offset else sum(v>y for v in heights)}"
                               for y in range(1, height))
        svg.append(f'    <path d="{grid}" stroke="#334155" opacity=".35" stroke-width=".028"/>')
        if offset:
            for label, cells in pieces.items():
                x, y = label_point(cells)
                tikz.append(rf"    \node[font=\small] at ({x},{y}) {{$g_{label}$}};")
                svg.append(f'    <text x="{x}" y="{-y+.25}" font-size=".72" font-weight="bold">g<tspan dy=".2em" font-size=".55">{label}</tspan></text>')
            caption = rf"(b) {len(pieces)}-copy tiling of $R({W}, {H})$"
            title = f"{len(pieces)} copies · {W} × {H}"
        else:
            for x, v in enumerate(heights):
                tikz.append(rf"    \node[font=\scriptsize,anchor=south] at ({x+.5},{v}+.08) {{${v}$}};")
                svg.append(f'    <text x="{x+.5}" y="{-v-.25}" font-size=".6">{v}</text>')
            caption = rf"(a) $P_{{{len(tile)}}}$ ({len(tile)} cells, ${w} \times {h}$)"
            title = f"{len(tile)} cells · {w} × {h}"
        for axis, size, anchor, point in [("x", width, "north", r"\x+0.5,-0.15"),
                                           ("y", height, "east", r"-0.15,\y+0.5")]:
            ticks = ",".join(map(str, sorted(set(range(0, size-1, 5)) | {size-1})))
            tikz.append(rf"    \foreach \{axis} in {{{ticks}}} "
                        rf"\node[font=\scriptsize,anchor={anchor}] at ({point}) {{\{axis}}};")
        tikz.extend([rf"    \node[font=\small] at ({width//2},-2) {{{caption}}};", r"  \end{scope}"])
        svg.extend([f'    <text x="{width//2}" y="1.25" font-size=".78">{title}</text>', '  </g>'])
    return "\n".join(tikz + [r"\end{tikzpicture}"]), "\n".join(svg + ["</svg>", ""])


def main():
    witness = json.loads((HERE / "witness.json").read_text())
    tile = set(map(tuple, witness["tile"]))
    copies = witness["placements"]
    placements = {p["label"]: set(map(tuple, p["cells"])) for p in copies}
    if list(placements) != list("ABCDEF") or len(copies) != len(placements):
        sys.exit("Expected six distinct placement labels A through F")
    tex = (Path(sys.argv[2]) if len(sys.argv) > 2 else PUBLIC / "paper/paper.tex").read_text()
    w, h = witness["rectangle"]
    check_table(tex, "placements",
                rf"Map & Rotation & Image of $(x, y)$ & Bounding box in $R({w}, {h})$",
                (placement_row(tile, p) for p in copies))
    check_table(tex, "sat",
                r"$(k, a, b)$ & Placements & Variables & Clauses & LRAT additions & LRAT bytes",
                sat_rows(Path(sys.argv[1]), len(tile)))
    tikz, svg = figures(tile, placements)
    if re.findall(r"\\begin{tikzpicture}.*?\\end{tikzpicture}", tex, re.S) != [tikz]:
        sys.exit("TikZ figure mismatch")
    if (PUBLIC / "figure.svg").read_text() != svg:
        sys.exit("SVG figure mismatch")
    print("PASS both paper tables and both witness drawings")


if __name__ == "__main__":
    main()
