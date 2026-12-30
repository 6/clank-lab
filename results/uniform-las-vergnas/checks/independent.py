#!/usr/bin/env python3
"""Independent finite checks for the rank-53 uniform flag construction.

Use Python 3.10+ with its standard library. Run from the checks directory:

    python3 independent.py ../data/H.txt

The program takes one argument, the seed table H.txt. Exit zero means all
finite tests passed. Input is ASCII with header "4 13", followed by all 715
increasing quadruples of 0..12 in lexicographic order with one + or - each.

Scope and reasoning

* Erasing the final point gives one sign on each subset of 12. Ranks 1
  through 12 on the augmented ground set implement the 12 adjacencies.
  In a GP relation order the common part first and the quartet increasingly.
  Sorting the two bases contributes the same sign to each product since
  each quartet member crosses the common part once across the two bases.
  The function local_flip_law also checks the permutation rule for the four slots.
  With a common part of size two this checks H itself. Each GP forbids
  flipping either basis in the unique dissenting product. Every basis
  appears at most once per relation. We compare this test on all 715
  bases to direct replacements in tuple order. For S with the last point
  appended, multiply each replacement column by its bottom entry. In row
  x the ratio to D is f(S) f(S-x) times (-1) to the number in S above x.
  Hence individual row constancy of D is equivalent to a marked flip.
  Only the weaker exclusion of a globally constant D at size 3 is used.

* For clarity, the uniform three-term criterion can also be seen by
  descent. Suppose a full sign GP on lists X,Y of lengths r-1,r+1
  fails, so all nonzero (-1)^i chi(X,y_i) chi(Y without y_i) agree.
  Lists with internal repetitions give only zeros or a cancelling pair.
  For distinct entries within each list, two elements of Y outside X
  give opposite terms by alternation, and three give the local test.
  Otherwise put x in X outside Y last in X, writing X=T,x. Reorient
  each y in Y outside X to make chi(T,x,y) positive. All products change
  by the same factor. On those y, direct a to b when chi(T,a,b)>0.
  A triangle would violate GP on T with x and the triangle. Hence this
  tournament is transitive. Replacing x in X by its source leaves every
  surviving term unchanged and removes one, reducing to a smaller failure.
  The program checks the triangle step. The general descent and its
  identification with uniform chirotopes are mathematical reasoning.

* In an arbitrary product, product_gp compares formal monomials modulo
  squares. The common sets are fixed. Weight indices record increments
  from those sets. A fourth slot missing from a child is its new last
  point. Each of nine patterns has opposite matching terms or reduces
  to a child GP after common factors cancel. This covers ordinary rows,
  the new point in the common set, and the new point among the four.
  Each ordinary child row is a restriction of an adjacent pair.

* A basis flip preserves every local GP exactly when every rectangle of
  D has positive product. Only the four exchanged basis signs and the
  comparison signs survive a rectangle. local_flip_law checks the
  equivalence for every choice of the two selected slots and all signs.
  The positive rectangle test factors D using a pivot row and column.
  d_template expands the four sets of an entry separately. Local signs
  on a diagonal give the child's D with its own order, and both child
  factors cancel off the diagonal. The comparison is negative for a
  right-to-left exchange. We evaluate actual weights, including the
  twist, at the four resulting size pairs. No assumed signs of diagonal
  blocks or formula for the adjusted cross blocks are needed.

* A separable parent restricts to separable diagonal blocks, so each
  nonempty child block factors into row signs times column signs.
  Keep one index of each occurring factor sign on each axis. If there
  is only one sign and the axis has at least two indices, keep a second
  index too. On an empty block choose arbitrary remaining indices up
  to the same cap. This preserves all entry values, global constancy,
  individual row constancy and separability. Dropped rows or columns
  are duplicates even in the parent because the cross blocks are
  constant. Thus the enumeration of at most two indices per group
  covers every separable possibility, regardless of group sizes.
  Constant and individually row-constant parents are separable, so
  the same enumeration suffices at intermediate layers. The checker
  deliberately widens the bounds to those claimed at each layer.
  In the printout '.' allows neither constant, '*' allows either.

Tests and limitations

* On the supplied input, 366080 seed relations passed. Of 15 H flips
  none contains point 12. The F and G bounds held over 169 and 625
  splits. All six size-five splits excluded individually constant rows.
  No separable matrix survived any of the 44 rank-53 splits. Dropping
  just the row condition lets both endpoints survive the relaxation.
  That is a failure of the weaker inference, not evidence of a mutation.
  In particular, a block spanning all columns fixes column factors but
  leaves the separate row signs free. No further sign or split issue
  found in the corrected specification.
* Flipping the first sign exited 1 on rank-4 GP with common part {2,3}
  and quartet {0,1,4,6}. All positive exited 1 on four marked flips.
  A malformed header, missing record, duplicate basis, invalid sign
  and extra data each exited 1. In separate development checks, direct
  D for two arbitrary two-point children agreed on 196608 entries,
  and recursive weight generation agreed with the prefix products
  (66 negative F weights and 315 negative G weights).
* These are finite checks plus the reasoning above. No enumeration of
  53-subsets, proof assistant verification, source or priority check,
  verification of the link to simplicial topes, or reader verdict.
"""
import sys
from itertools import combinations, permutations, product
from math import comb

SIGNS = (-1, 1)
PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
MATCH = ((0, 5), (1, 4), (2, 3))
COEFF = (1, -1, 1)
LAST = 1 << 12


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parity(k):
    return (-1 if k % 2 else 1)


def read_table(path):
    # One record per line. Require exact decimal labels in lexicographic order.
    table = {}
    with open(path, "rb") as src:
        def line():
            raw = src.readline(128)
            require(len(raw) < 128, "overlong line")
            if raw.endswith(b"\n"):
                raw = raw[:-1]
                if raw.endswith(b"\r"):
                    raw = raw[:-1]
            require(all(c == 9 or 32 <= c < 127 for c in raw), "bad byte")
            return raw.split()

        require(line() == [b"4", b"13"], "expected header 4 13")
        for i, basis in enumerate(combinations(range(13), 4), 2):
            fields = line()
            require(len(fields) == 5 and fields[4] in (b"+", b"-") and
                    fields[:4] == [str(x).encode() for x in basis],
                    f"expected basis {basis} and sign on line {i}")
            table[sum(1 << x for x in basis)] = 1 if fields[4] == b"+" else -1
        require(not src.read(1), "trailing data")
    return table


def gp_terms(values):
    return tuple(s * values[i] * values[j]
                 for s, (i, j) in zip(COEFF, MATCH))


def local_flip_law():
    # Test the sorted matching signs for all relative orders and assignments.
    # D on an exchange also has basis, row and column factors. Each occurs
    # evenly in a rectangle, so only comparison signs and new bases survive.
    for signs in product(SIGNS, repeat=6):
        terms = gp_terms(signs)
        for order in permutations(range(4)):
            def ordered(i, j):
                a, b = order[i], order[j]
                return parity(a > b) * signs[PAIRS.index(tuple(sorted((a, b))))]
            moved = gp_terms([ordered(*p) for p in PAIRS])
            inv = sum(order[i] > order[j] for i, j in PAIRS)
            require(sorted(moved) == sorted(parity(inv) * t for t in terms),
                    "alternating convention")
        if len(set(terms)) == 1:
            continue
        # In slot order x,a,b,c, normalize xa,xb,xc positive.
        # Neither cyclic orientation ab,bc,ca can then occur.
        if signs[:3] == (1, 1, 1):
            ab, ac, bc = signs[3:]
            require(not (ab == bc == -ac), "cyclic triple in uniform GP")
        for k, selected in enumerate(PAIRS):
            outside = set(range(4)) - set(selected)
            rectangle = 1
            for x, y in product(selected, outside):
                pair = tuple(sorted((set(selected) - {x}) | {y}))
                rectangle *= parity(x > y) * signs[PAIRS.index(pair)]
            changed = list(signs)
            changed[k] *= -1
            require((len(set(gp_terms(changed))) == 2) == (rectangle == 1),
                    "GP flip / D rectangle mismatch")


def seed(h):
    f = [0] * LAST
    for b, sign in h.items():
        f[b & (LAST - 1)] = sign
    for k in (5, 6, 7, 8, 9, 10, 11, 12, 2, 1, 0):
        for points in combinations(range(12), k):
            b = sum(1 << x for x in points)
            if k > 4:
                f[b] = f[b ^ (1 << points[0])]
            else:
                e = next(x for x in range(12) if x not in points)
                f[b] = parity(sum(x > e for x in points)) * f[b | (1 << e)]
    require(all(v in SIGNS for v in f), "incomplete seed")
    return f


def seed_gp(f):
    # A single table over 13 points, at every rank, by erasing the new
    # final point. Each quartet and EVERY common part in its complement.
    # Track which individual flips would destroy a valid rank-four relation.
    invalid_flips = set()
    counts = [0] * 14
    bits = [1 << i for i in range(13)]
    for q in combinations(bits, 4):
        pairs = [q[i] | q[j] for i, j in PAIRS]
        free = [v for v in bits if v not in q]
        for k in range(10):
            for t in combinations(free, k):
                base = sum(t)
                values = [f[(base | pair) % LAST] for pair in pairs]
                a, b, c = gp_terms(values)
                if a == b == c:
                    raise ValueError(f"seed GP rank {k+2} common mask {base} "
                                     f"quartet masks {q}")
                counts[k+2] += 1
                if k == 2:
                    odd = 0 if b == c else (1 if a == c else 2)
                    for pos in MATCH[odd]:
                        invalid_flips.add(base | pairs[pos])
    for r in range(2, 12):
        require(counts[r] == comb(13, 4) * comb(9, r-2), "missing seed GP")
    print("12 seed adjacencies, GP counts by rank 1..12:", *counts[1:13])
    return invalid_flips


def separable(matrix):
    # Pivot row and column give the only factors up to simultaneous negation.
    return all(v * matrix[0][0] == row[0] * matrix[0][j]
               for row in matrix for j, v in enumerate(row))


def rowwise(matrix):
    return all(len(set(row)) <= 1 for row in matrix)


def check_seed(h):
    f = seed(h)
    invalid = seed_gp(f)
    flips = set(h) - invalid
    # Compute ordered replacements literally, counting inversions.
    # Independently check D for each triple from the two seed rows.
    marked = 0
    for b in h:
        inside = [i for i in range(13) if b & (1 << i)]
        outside = [i for i in range(13) if i not in inside]
        def replace(x, y):
            order = [y if z == x else z for z in inside]
            inv = sum(order[i] > order[j] for i, j in PAIRS)
            return parity(inv) * h[sum(1 << z for z in order)]
        matrix = [[replace(x, y) for y in outside] for x in inside]
        require(separable(matrix) == (b in flips), "ordered replacement mismatch")
        if b & LAST:
            marked += 1
            u = b ^ LAST
            d = [[parity(x > y) * f[u] * f[u ^ (1 << x) ^ (1 << y)]
                  * f[u ^ (1 << x)] * f[u | (1 << y)] for y in outside]
                 for x in inside[:-1]]
            require(rowwise(d) == (b in flips), "marked D mismatch")
    require(marked == 220, "triple count")
    bad = sum(bool(b & LAST) for b in flips)
    require(not bad, f"{bad} mutations containing point 12")
    print(f"H: {len(flips)} flips, 0 containing point 12, "
          f"no rowwise constant D on {marked} triples")


def product_gp():
    # Formal signs multiply by symmetric difference (their squares are 1).
    # The fixed common part is implicit in each atom. A sentinel in it
    # disappears on projection, just as in seed_gp. A distinguished
    # sentinel, if present, occupies slot 3 and belongs to neither child.
    def terms(atoms):
        return [atoms[i] ^ atoms[j] for i, j in MATCH]

    def reduce_common(t):
        common = t[0] & t[1] & t[2]
        return sorted((s, tuple(sorted(v - common))) for s, v in zip(COEFF, t))

    cancelled = projected = 0
    for real in (3, 4):
        for left in range(real + 1):
            groups = (set(range(left)), set(range(left, real)))
            atoms = []
            for pair in PAIRS:
                a, b = (tuple(x for x in pair if x in g) for g in groups)
                atoms.append({("L", a), ("R", b), ("w", (len(a), len(b)))})
            t = terms(atoms)
            if t[1] in (t[0], t[2]):
                cancelled += 1
                continue
            # Compare to a genuine GP in one child, with a new last
            # element appended if only three real points project there.
            side = max(range(2), key=lambda i: len(groups[i]))
            g = sorted(groups[side])
            require(len(g) >= 3, "unresolved split GP")
            child = [{("LR"[side], tuple(g[i] for i in pair if i < len(g)))}
                     for pair in PAIRS]
            require(reduce_common(t) == reduce_common(terms(child)),
                    f"product GP split {left},{real-left}")
            projected += 1
    print(f"Product GP: {cancelled} cancellations, {projected} child relations")


def weight_table(n, stage):
    # Prefix product over the entire rectangle, not a local update of w.
    def c(u, v):
        if stage == "F":
            return parity(u <= 3)
        if u + v <= 15:
            return parity((u <= 3) != (v >= 3))
        return parity(u <= 3 or (u <= 12 and v == 23))

    def entry(i, j):
        if stage == "top":
            return 1
        value = 1 if stage == "F" else parity(i // 2)
        for u in range(1, i+1):
            for v in range(j):
                value *= c(u, v)
        if stage == "G":
            value *= parity(max(0, i+j-35) // 2)
        return value

    return [[entry(i, j) for j in range(n+1)] for i in range(n+1)]


def d_template(x, y):
    # x, y denote the sides of the outgoing and incoming point. Multiply
    # the four formal f values by toggling membership in the two positions.
    # On each side a sign is named by the local set of toggled points.
    residual = set()
    indices = []
    for delete, insert in product((0, 1), repeat=2):
        changes = []
        for side in (0, 1):
            a, b = delete * (side == x), insert * (side == y)
            residual ^= {(side, a, b)}
            changes.append(b - a)
        indices.append(tuple(changes))
    if x == y:
        require(residual == {(x, a, b) for a, b in product((0, 1), repeat=2)},
                "D does not reduce to local factors")
        # The local comparison sign is identical for both orders of x,y.
        return 1, indices
    require(not residual, "uncancelled child sign in cross block")
    return parity(x > y), indices


TEMPLATES = {(x, y): d_template(x, y) for x, y in product((0, 1), repeat=2)}


def scales(w, i, j):
    n = len(w) - 1
    sizes = (i, j)
    result = {}
    for (x, y), (s, offsets) in TEMPLATES.items():
        if sizes[x] and sizes[y] < n:
            for a, b in offsets:
                require(0 <= i+a <= n and 0 <= j+b <= n, "weight index")
                s *= w[i+a][j+b]
            result[x, y] = s
    return result


def diagonal(r, c, allowed, forbid_rows):
    # Only separable diagonal blocks can occur in a separable parent.
    # Keep at most two rows and columns. One per distinct factor sign
    # suffices, repeating a representative when needed. Empty blocks
    # impose no constraint. See accompanying note for the argument.
    if not r or not c:
        return [tuple(() for _ in range(r))]
    result = set()
    for factors in product(SIGNS, repeat=r+c):
        block = tuple(tuple(x*y for y in factors[r:]) for x in factors[:r])
        values = {v for row in block for v in row}
        if len(values) == 1 and not values <= allowed:
            continue
        if forbid_rows and rowwise(block):
            continue
        result.add(block)
    return sorted(result)


def split(w, i, j, bound, no_rows):
    n = len(w) - 1
    r, t = min(2, i), min(2, j)
    c, u = min(2, n-i), min(2, n-j)
    left = diagonal(r, c, bound[i], i in no_rows)
    right = diagonal(t, u, bound[j], j in no_rows)
    h = scales(w, i, j)
    constants = set()
    rows_possible = rank_one = False
    for a, b in product(left, right):
        matrix = [[h[0, 0]*v for v in row] + [h[0, 1] for _ in range(u)]
                  for row in a]
        matrix += [[h[1, 0] for _ in range(c)] + [h[1, 1]*v for v in row]
                   for row in b]
        if separable(matrix):
            rank_one = True
            if rowwise(matrix):
                rows_possible = True
                values = {v for row in matrix for v in row}
                if len(values) <= 1:
                    constants.update(values or SIGNS)
    return constants, rows_possible, rank_one


def bounds(n, empty, positive):
    return [set() if k in empty else {1} if k in positive else set(SIGNS)
            for k in range(n+1)]


def layer(stage, child, target):
    n = len(child) - 1
    w = weight_table(n, stage)
    union = [set() for _ in target]
    for i, j in product(range(n+1), repeat=2):
        constants, rows, _ = split(w, i, j, child, set())
        union[i+j].update(constants)
        require(constants <= target[i+j], f"{stage} constant at {i},{j}")
        if stage == "G" and i+j == 5:
            require(not rows, f"G rowwise possible at {i},{j}")
    print(stage, (n+1)**2, "splits. Constant upper bounds by size from 0:",
          "".join({(): ".", (-1, 1): "*", (1,): "+", (-1,): "-"}[tuple(sorted(v))]
                  for v in union))
    # Deliberately forget any stronger results than the proposed bounds.
    return target


def obstruction():
    seed_bound = bounds(12, [3], [])
    f = layer("F", seed_bound, bounds(24, [3], range(4, 16)))
    g = layer("G", f, bounds(48, range(3, 16), range(16, 38)))
    print("G: all 6 splits at size 5 exclude individually constant rows")
    w = weight_table(48, "top")
    for i in range(5, 49):
        j = 53 - i
        require(not split(w, i, j, g, {5})[2], f"rank 53 possible at {i},{j}")
        # Negative control: without the extra size-five check, endpoint
        # representatives with opposite row signs really do survive.
        require(split(w, i, j, g, set())[2] == (48 in (i, j)),
                f"unexpected control at {i},{j}")
    print("Rank 53: no separable D in 44 splits. Omitting the row check "
          "leaves precisely (5,48) and (48,5) in the relaxation.")


def main():
    require(len(sys.argv) == 2, "usage: python3 independent.py H.txt")
    h = read_table(sys.argv[1])
    local_flip_law()
    check_seed(h)
    product_gp()
    obstruction()


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"FAIL: {exc}")
