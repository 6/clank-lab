"""Check block supports, archived row order and legal ideal multiplier tags."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product


def require(condition, reason):
    if not condition:
        raise SystemExit(reason)


def check_supports(change):
    blocks = range(4)
    edges = list(combinations(blocks, 2))
    pair_cubic = defaultdict(set)
    external = defaultdict(set)
    internal = defaultdict(set)
    ideal_types = set()
    for edge in edges:
        for order in range(3):
            for multiplier in combinations_with_replacement(blocks, order):
                pattern = tuple(sorted(Counter(edge + multiplier).values(), reverse=True))
                ideal_types.add(pattern)
        for cube in product(edge, repeat=3):
            source = frozenset(cube)
            if len(source) == 2:
                pair_cubic[source].add(edge)
            for h in blocks:
                support = source | {h}
                if len(support) == 3:
                    external[support].add((edge, h))
                if h in edge and len(support) == 2:
                    internal[support].add((edge, h))

    expected_types = {(1, 1), (2, 1), (1, 1, 1), (3, 1),
                      (2, 2), (2, 1, 1), (1, 1, 1, 1)}
    require(ideal_types == expected_types, "incomplete multidegree inventory")
    if change == "missing-external":
        external[frozenset((0, 1, 2))].remove(((0, 1), 2))
    if change == "wrong-cubic":
        pair_cubic[frozenset((0, 1))] = {(0, 2)}

    for tri in combinations(blocks, 3):
        expected = {(edge, h) for edge in combinations(tri, 2) for h in tri if h not in edge}
        require(external[frozenset(tri)] == expected, "incomplete external multiplier cover")
    for edge in edges:
        require(pair_cubic[frozenset(edge)] == {edge}, "wrong edge in cubic projection")
        require(internal[frozenset(edge)] == {(edge, h) for h in edge},
                "wrong internal quartic projection")
    print("Seven ideal types, six cubic and internal pair projections, four external triple projections agree")


def degrees(monomial, nblocks):
    return tuple(sum(v // 8 == b for v in monomial) for b in range(nblocks))


def legal_rows(pattern):
    return [m for m in combinations_with_replacement(range(8 * len(pattern)), sum(pattern))
            if degrees(m, len(pattern)) == pattern]


def selected(hexmask, size):
    bits = int(hexmask, 16)
    require(0 <= bits < (1 << size), "mask outside legal index set")
    return [j for j in range(size) if (bits >> j) & 1]


def check_pair(checker, certificates):
    totals = {}
    for cert in certificates:
        d = cert["degree"]
        full = pivots = selected_rows = 0
        for x, block in zip(range(d - 1, 0, -1), cert["blocks"], strict=True):
            pattern = (x, d - x)
            rows = legal_rows(pattern)
            residual = legal_rows((x - 1, d - x - 1))
            require(list(checker.basis(*pattern)) == rows, "pair row order disagrees")
            require(list(checker.basis(x - 1, d - x - 1)) == residual,
                    "pair ideal multiplier order disagrees")
            tags = [(serial, m) for serial in range(11) for m in residual]
            require(len(rows) == block["rows"] and len(tags) == block["columns"],
                    "pair mask domain disagrees")
            first = selected(block["pivot_rows"], len(rows))
            extra = selected(block["extra_rows"], len(rows))
            cols = selected(block["pivot_columns"], len(tags))
            require(len(first) == len(cols) == block["rank"] and set(first).isdisjoint(extra),
                    "pair selected rows or columns disagree")
            full += len(tags)
            pivots += len(cols)
            selected_rows += len(first) + len(extra)
        totals[d] = (full, pivots, selected_rows)
    require(totals == {3: (176, 176, 187), 4: (1496, 1441, 1617)}, "pair totals disagree")
    print("Pair legal tags and selected masks agree for orders 187 and 1617")


def check_triple(checker):
    edges = tuple(combinations(range(3), 2))
    all_tags = set()
    for doubled in range(3):
        strand = tuple(1 + int(b == doubled) for b in range(3))
        rows, row_indices, tags = checker.layout(doubled)
        legal = legal_rows(strand)
        require(rows == legal and row_indices == {m: i for i, m in enumerate(legal)},
                "triple row order disagrees")
        expected = []
        for edge in edges:
            pattern = tuple(degree - int(b in edge) for b, degree in enumerate(strand))
            multipliers = legal_rows(pattern)
            expected.extend((edge, serial, m) for serial in range(11) for m in multipliers)
        require(tags == expected and len(set(tags)) == 1804, "triple ideal multiplier order disagrees")
        all_tags.update(tags)
    require(len(all_tags) == 5412, "triple strands share a column")
    external = [(edge, serial, h) for edge in edges for serial in range(11)
                for h in range(24) if h // 8 not in edge]
    require(checker.cubic_tags() == external and len(external) == 264, "triple mean columns disagree")
    print("Triple rows, 5412 legal ideal tags and 264 opposite-block mean tags agree")
