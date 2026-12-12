"""The figure of the README: the attractor and the squares that hold the set C.

Usage: python3 figure.py CERT > ../data/attractor.svg
       python3 figure.py --tikz CERT     (the picture of the paper's Figure 1)

CERT is the certificate file written by p1tree (see README.md here). The gray
points are 12,000 points of one orbit of H(x, y) = (1 - 1.4 x^2 + y, 0.3 x),
computed in floating point: a picture, not part of the proof. The red marks are
the squares of side 3/256, in the coordinates (x_{n-1}, x_n) of the paper, that
contain at least one C leaf of the certificate, drawn where their points lie in
the (x, y) plane: x = x_n, y = 0.3 x_{n-1}.

Leaves come in depth-first order, the half with the smaller coordinates first; a
node of even depth is halved in x_n, a node of odd depth in x_{n-1}.

With --tikz the same squares are printed as a TikZ picture in the plane of the
pairs (x_{n-1}, x_n) itself, one unit a square of side 3/256, squares that
follow each other in x_n joined, over 1,500 points of the same orbit, with tick
marks at -1, 0 and 1 on both axes and no text: the caption names the axes. The
lines between the two marker comments in ../paper/paper.tex are this output.
"""
import sys

W, H = 650, 400
X0, X1, Y0, Y1 = -1.45, 1.45, -0.45, 0.45


def px(x):
    return (x - X0) / (X1 - X0) * W


def py(y):
    return (Y1 - y) / (Y1 - Y0) * H


def cells(path):
    f = open(path)
    for _ in range(8):
        f.readline()
    bits = []
    first = True
    found = set()
    for line in f:
        t = line.split()
        if t[0] == 'end':
            break
        d = int(t[1])
        if first:
            bits = [0] * d
            first = False
        else:
            while bits[-1] == 1:
                bits.pop()
            bits[-1] = 1
            bits.extend([0] * (d - len(bits)))
        if t[0] == 'C':
            xn = xm = 0
            for i in range(0, 16, 2):
                xn = (xn << 1) | bits[i]
                xm = (xm << 1) | bits[i + 1]
            found.add((xm, xn))
    return sorted(found)


def tikz(cs):
    out = ['%% made by checks/figure.py --tikz from the certificate; %d squares' % len(cs),
           '\\begin{tikzpicture}[x=0.0265cm,y=0.0265cm]',
           '\\draw[black!45] (0,0) rectangle (256,256);']
    x, y = 0.1, 0.1
    pts = []
    for n in range(1600):
        x, y = 1 - 1.4 * x * x + y, 0.3 * x
        if n >= 100:
            pts.append('(%.1f,%.1f)' % ((y / 0.3 + 1.5) * 256 / 3, (x + 1.5) * 256 / 3))
    for i in range(0, len(pts), 10):
        out.append('\\foreach \\q in {%s} \\fill[black!55] \\q circle[radius=0.45];' % ','.join(pts[i:i + 10]))
    runs = []
    for xm, xn in cs:
        if runs and runs[-1][0] == xm and runs[-1][1] + runs[-1][2] == xn:
            runs[-1][2] += 1
        else:
            runs.append([xm, xn, 1])
    for i in range(0, len(runs), 6):
        out.append(' '.join('\\fill[red!85!black] (%d,%d) rectangle +(1,%d);' % (a, b, k) for a, b, k in runs[i:i + 6]))
    for v in (-1, 0, 1):
        t = (v + 1.5) * 256 / 3
        out.append('\\draw[black!45] (%.1f,0) -- +(0,-4); \\draw[black!45] (0,%.1f) -- +(-4,0);' % (t, t))
    out.append('\\end{tikzpicture}')
    sys.stdout.write('\n'.join(out) + '\n')
    sys.stderr.write('%d squares in %d runs\n' % (len(cs), len(runs)))


def main():
    if sys.argv[1] == '--tikz':
        return tikz(cells(sys.argv[2]))
    cs = cells(sys.argv[1])
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d">' % (W, H, W, H),
           '<rect width="%d" height="%d" fill="#ffffff"/>' % (W, H)]
    x, y = 0.1, 0.1
    pts = []
    for n in range(12100):
        x, y = 1 - 1.4 * x * x + y, 0.3 * x
        if n >= 100:
            pts.append('M%.1f %.1fh0' % (px(x), py(y)))
    out.append('<path d="%s" stroke="#555555" stroke-width="1.1" stroke-linecap="round" fill="none"/>' % ''.join(pts))
    s = 3 / 256
    rects = []
    for xm, xn in cs:
        xa = -1.5 + xn * s
        ya = 0.3 * (-1.5 + xm * s)
        rects.append('M%.1f %.1fh%.1fv%.1fh-%.1fz' % (px(xa), py(ya + 0.3 * s), px(xa + s) - px(xa),
                                                    py(ya) - py(ya + 0.3 * s), px(xa + s) - px(xa)))
    out.append('<path d="%s" fill="#d62728" fill-opacity="0.85"/>' % ''.join(rects))
    out.append('<g font-family="sans-serif" font-size="12" fill="#333333">')
    for v in (-1, 0, 1):
        out.append('<path d="M%.1f %dv-5" stroke="#333333"/>' % (px(v), H))
        out.append('<text x="%.1f" y="%d" text-anchor="middle">%d</text>' % (px(v), H - 8, v))
    for v in (-0.3, 0, 0.3):
        out.append('<path d="M0 %.1fh5" stroke="#333333"/>' % py(v))
        out.append('<text x="9" y="%.1f">%s</text>' % (py(v) + 4, ('%.1f' % v) if v else '0'))
    out.append('<text x="%d" y="%d" text-anchor="end">x</text>' % (W - 8, H - 8))
    out.append('<text x="9" y="14">y</text>')
    out.append('</g>')
    out.append('</svg>')
    sys.stdout.write('\n'.join(out) + '\n')
    sys.stderr.write('%d squares\n' % len(cs))


main()
