"""Draw each autosome's read dosage for cch130, cch158 and the rest of the batch as SVG.

usage: python3 figure.py ../data/batch-windows.tsv OUTPUT.svg
Ratios are odds ratios against the median of the four comparison individuals of the
fixed test (each of those against the other three), reads of mapping quality >= 30.
"""
import csv
import sys
from fractions import Fraction as Q
from statistics import median

W, H = 650, 400
LEFT, RIGHT, TOP, BOTTOM = 70, 20, 50, 60
YMIN, YMAX = 0.8, 1.7
FIXED = ("cch135", "cch146", "cch176", "cch131")
CASES = {"cch130": ("#2c6fbb", -0.18), "cch158": ("#d9822b", 0.18)}


def x(c):
    return LEFT + (c - 0.5) * (W - LEFT - RIGHT) / 22


def y(v):
    return TOP + (YMAX - v) * (H - TOP - BOTTOM) / (YMAX - YMIN)


def ratios(path):
    with open(path) as f:
        rows = csv.DictReader(f, delimiter="\t")
        names = rows.fieldnames[3:]
        n = {s: [0] * 23 for s in names}
        for r in rows:
            c = int(r["chrom"])
            if 1 <= c <= 22:
                for s in names:
                    n[s][c] += int(r[s])

    def odds(s, c):
        return Q(n[s][c], sum(n[s]) - n[s][c])

    return {s: {c: float(odds(s, c) / median(odds(t, c) for t in FIXED if t != s)) for c in range(1, 23)}
            for s in names}


def main(source, output):
    r = ratios(source)
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
           f'viewBox="0 0 {W} {H}" font-family="Helvetica, Arial, sans-serif" font-size="13">',
           f'<rect width="{W}" height="{H}" fill="white"/>']
    for v in (0.8, 0.9, 1.0, 1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7):
        dash = ' stroke-dasharray="5,4"' if v in (1.0, 1.5) else ""
        color = "#888888" if v in (1.0, 1.5) else "#e4e4e4"
        out.append(f'<line x1="{LEFT}" x2="{W - RIGHT}" y1="{y(v):.1f}" y2="{y(v):.1f}" stroke="{color}"{dash}/>')
        out.append(f'<text x="{LEFT - 8}" y="{y(v) + 4:.1f}" text-anchor="end">{v:.1f}</text>')
    out.append(f'<text x="{LEFT + 8}" y="{y(1.5) - 6:.1f}" fill="#555555">expected for three copies of one autosome</text>')
    for c in range(1, 23):
        out.append(f'<text x="{x(c):.1f}" y="{H - BOTTOM + 18}" text-anchor="middle">{c}</text>')
    for s, v in sorted(r.items()):
        if s not in CASES:
            for c in range(1, 23):
                out.append(f'<circle cx="{x(c):.1f}" cy="{y(v[c]):.1f}" r="2" fill="#aaa" fill-opacity="0.7"/>')
    for s, (color, dx) in CASES.items():
        for c in range(1, 23):
            out.append(f'<circle cx="{x(c + dx):.1f}" cy="{y(r[s][c]):.1f}" r="4.5" fill="{color}"/>')
    out.append(f'<text x="{(LEFT + W - RIGHT) / 2:.1f}" y="{H - 18}" text-anchor="middle">Autosome</text>')
    out.append(f'<text transform="translate(18,{(TOP + H - BOTTOM) / 2:.1f}) rotate(-90)" '
               'text-anchor="middle">Dosage ratio</text>')
    legend = [("cch130", "#2c6fbb", 4.5), ("cch158", "#d9822b", 4.5),
              ("26 others of the comparison set", "#aaa", 2)]
    lx = LEFT + 10
    for label, color, rad in legend:
        out.append(f'<circle cx="{lx}" cy="22" r="{rad}" fill="{color}"/><text x="{lx + 10}" y="26">{label}</text>')
        lx += 20 + 8 * len(label)
    out.append("</svg>")
    with open(output, "w") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main(*sys.argv[1:])
