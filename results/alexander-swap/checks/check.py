"""Recompute the paper table from directed trees on the unswapped and swapped circles."""
from itertools import groupby
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORD = [1, 1, 3, 3, -2] * 2 + [1, 1, 1, 3, 3, 3, -2]


def check(ok, message):
    if not ok:
        raise ValueError(message)


def tree_counts(circles, word):
    # Under-in comes from the preceding overpass in one circle.
    # Under-out goes to the following overpass in the other circle.
    incoming, outgoing = {}, {}
    for i, row in enumerate(circles):
        for v, w in zip(row, row[1:] + row[:1]):
            under_out = (i == abs(word[v])-1) == (word[v] > 0)
            under_in = (i == abs(word[w])-1) != (word[w] > 0)
            check(under_in != under_out, 'edge must alternate')
            if under_out:
                outgoing[v] = w
            else:
                incoming[w] = v
    root = len(word)-1
    check(len(incoming) == len(outgoing) == len(word), 'missing port')
    options = [(outgoing[i], incoming[i]) if g > 0 else (incoming[i], outgoing[i])
               for i, g in enumerate(word[:-1])]
    counts = [0]*len(word)
    for mask in range(1 << root):
        # Traverse each new path up to a visited vertex, rejecting a cycle.
        done, valid = 1 << root, True
        for start in range(root):
            if done >> start & 1:
                continue
            v, new = start, 0
            while not (done >> v & 1):
                if new >> v & 1:
                    valid = False
                    break
                new |= 1 << v
                v = options[v][mask >> v & 1]
            if not valid:
                break
            done |= new
        if valid:
            counts[mask.bit_count()] += 1
    lo = next(i for i, a in enumerate(counts) if a)
    hi = max(i for i, a in enumerate(counts) if a)
    return counts[lo:hi+1]


def run_blocks(row, word):
    parts = [list(g) for _, g in groupby(row, lambda v: word[v] > 0)]
    if len(parts) > 1 and word[parts[0][0]] * word[parts[-1][0]] > 0:
        parts[0] = parts.pop() + parts[0]
    return parts


def exchanges():
    circles = [[v for v, g in enumerate(WORD) if p in (abs(g), abs(g)+1)]
               for p in range(1, 5)]
    for i, row in enumerate(circles):
        blocks = run_blocks(row, WORD)
        if i in (0, 3):
            check(len(blocks) == 1, "outer circle")
            continue
        check(list(map(len, blocks)) == [2, 1, 2, 1, 3, 1], "inner circle")
        for j in range(6):
            swapped = blocks.copy()
            swapped[j-1], swapped[j] = swapped[j], swapped[j-1]
            changed = circles.copy()
            changed[i] = sum(swapped, [])
            check(len(run_blocks(changed[i], WORD)) == 4, "run count")
            a, b = (j-1, (j+1) % 6) if j % 2 else (j, j-2)
            yield (len(blocks[a]), len(blocks[b])), tree_counts(changed, WORD)
    yield None, tree_counts(circles, WORD)


def polynomial_table():
    results = {}
    for key, coeff in exchanges():
        check(len(coeff) == 15 and coeff == coeff[::-1], "span or symmetry")
        results.setdefault(key, []).append(coeff)
    check(set(results) == {None, (2, 3), (2, 2), (3, 2)}, "transfer keys")
    original, = results[None]
    for k in [None, (2, 3), (2, 2), (3, 2)]:
        group = results[k]
        check(len(group) == (4 if k else 1) and all(x == group[0] for x in group),
              "multiplicity or transfer equality")
        row = group[0]
        diff = [a-b for a, b in zip(original, row)]
        if k:
            check(diff[:2] == [0, 1] and diff[6] == diff[7]+1 == diff[8], "dip")
        name = r"$%d\to%d$" % k if k else "Original"
        yield " & ".join([name, str(len(group)), " ".join(map(str, row[:8])),
                          " ".join(map(str, diff[6:9])) if k else ""]).rstrip() + r" \\"
    # Product of the three two-strand factors in the scope paragraph.
    joined = [1]
    for n in (7, 7, 3):
        joined = [sum(joined[max(0, i-n+1):i+1]) for i in range(len(joined)+n-1)]
    check([a-b for a, b in zip(original, joined)][:8] ==
          [0, 4, 18, 42, 70, 94, 108, 112], "two gluings")


def picture():
    # The first position is at the top, so a positive letter goes over
    # from top-left to bottom-right as we read from left to right.
    yield '<svg xmlns="http://www.w3.org/2000/svg" width="820" height="210" viewBox="0 0 820 210">'
    yield '<title>Four strands and seventeen crossings, read from left to right</title>'
    yield '<rect width="820" height="210" rx="10" fill="#f6f8fc"/>'
    yield '<g font-family="sans-serif" font-size="15" fill="#163347">'
    for start, stop in [(0, 4), (5, 9), (10, 16)]:
        x = 36+44*start
        yield f'<path stroke="#588599" d="M{x} 38v-5h{44*(stop-start)}v5" fill="none"/>'
        n = (stop-start)//2
        yield f'<text x="{x+22*(stop-start)}" y="24" text-anchor="middle">({n}, {n})</text>'
    yield '</g><g fill="none" stroke-linecap="round">'
    for i, g in enumerate(WORD):
        x = 36+44*i
        for p in [1, 2, 3, 4]:
            if p not in (abs(g), abs(g)+1):
                y = 21+34*p
                yield f'<path d="M{x} {y}h44" stroke="#163347" stroke-width="5"/>'
        for over in [False, True]:
            p = abs(g) + int((g > 0) != over)
            a = 21+34*p
            b = 21+34*(2*abs(g)+1-p)
            curve = f'M{x} {a}C{x+21} {a} {x+23} {b} {x+44} {b}'
            if over:
                yield f'<path d="{curve}" stroke="#f6f8fc" stroke-width="14"/>'
            color = "#ab3623" if g < 0 else "#163347"
            yield f'<path d="{curve}" stroke="{color}" stroke-width="5"/>'
    yield '</g><g font-family="serif" font-style="italic" font-size="19" fill="#ab3623">'
    for i, g in enumerate(WORD):
        if g < 0:
            yield f'<text x="{58+i*44}" y="190" text-anchor="middle">B</text>'
    yield '</g></svg>'


def main():
    tex = (ROOT/"paper/paper.tex").read_text(encoding="utf-8")
    check(tex.count(r"(\sigma_1^2\sigma_3^2 B)^2\sigma_1^3\sigma_3^3 B,\qquad B=(\sigma_2)^{-1}.") == 1,
          "braid in theorem")
    _, after = tex.split(r"\midrule" + "\n")
    table, _ = after.split(r"\bottomrule")
    check(table.splitlines() == list(polynomial_table()), "paper table")
    check((ROOT/"braid.svg").read_text(encoding="utf-8").splitlines() == list(picture()),
          "braid picture")
    print("OK: original, 12 exchanges, three central dips, comparison product and braid picture")


if __name__ == "__main__":
    main()
