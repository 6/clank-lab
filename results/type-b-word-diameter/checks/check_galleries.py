"""Exact full-support pattern certificate for the type-B diameter lower bound."""
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations, product
from math import gcd

FLAGS = tuple(product(range(2), repeat=3))
PAIRS = tuple(combinations(range(len(FLAGS)), 2))


def roots_and_flats(rank):
    roots = []
    for j in range(rank):
        unit = [0] * rank
        unit[j] = 1
        roots.append(tuple(unit))
        for i in range(j):
            for sign in (-1, 1):
                root = unit.copy()
                root[i] = sign
                roots.append(tuple(root))
    planes = {}
    for i, j in combinations(range(len(roots)), 2):
        a, b = roots[i], roots[j]
        wedge = [a[k]*b[l] - a[l]*b[k] for k, l in combinations(range(rank), 2)]
        first = next(x for x in wedge if x)
        divisor = reduce(gcd, wedge, 0) * (1 if first > 0 else -1)
        key = tuple(x // divisor for x in wedge)
        planes.setdefault(key, set()).update((i, j))
    flats = []
    for indices in planes.values():
        support = {k for i in indices for k, x in enumerate(roots[i]) if x}
        flats.append((sorted(indices), support))
    return roots, flats


def magnitudes(rank, near_one, stride):
    # Products in a crossing comparison are bilinear in the two endpoints.
    # A stride of rank+1 makes the designated endpoint lexicographically first.
    scale = 64 ** (rank * stride)
    values = []
    for i in range(rank):
        exponent = i+1 if near_one else rank-i
        small = 64 ** ((rank-exponent) * stride)
        values.append(scale-small if near_one else small)
    return values


def transform(values, w):
    return [values[abs(v)-1] * (1 if v > 0 else -1) for v in w]


def dot(root, point):
    return sum(x*y for x, y in zip(root, point))


def orders(w, roots):
    rank = len(w)
    outputs = []
    for near_a, near_b, priority_b in FLAGS:
        a = magnitudes(rank, near_a, 1 if priority_b else rank+1)
        b = transform(magnitudes(rank, near_b, rank+1 if priority_b else 1), w)
        times = {}
        for rid, root in enumerate(roots):
            start, end = dot(root, a), dot(root, b)
            assert start > 0 and end != 0
            if end < 0:
                times[rid] = Fraction(start, start-end)
        assert len(times) == len(set(times.values())), "non-generic segment"
        outputs.append(times)
    assert all(set(times) == set(outputs[0]) for times in outputs)
    return outputs


def summary(w, roots, flats, full_support):
    galleries = orders(w, roots)
    selected = [group for group, support in flats
                if (not full_support or len(support) == len(w))
                and all(x in galleries[0] for x in group)]
    bits = []
    for times in galleries:
        bits.append(sum(1 << k for k, (a, b, *_) in enumerate(selected) if times[a] < times[b]))
    counts = tuple((bits[i] ^ bits[j]).bit_count() for i, j in PAIRS)
    return len(selected), counts


def signed_permutations(rank):
    for perm in permutations(range(1, rank+1)):
        for signs in product((1,-1), repeat=rank):
            yield tuple(x*y for x, y in zip(perm, signs))


CERTIFICATE = ((0, 4), (1, 3), (3, 4))


def check():
    for w, expected in [((1,2), (0,0)), ((-1,-2), (1,1)), ((-3,-2,-1), (3,1))]:
        roots, flats = roots_and_flats(len(w))
        total, counts = summary(w, roots, flats, False)
        assert (total, max(counts)) == expected
        print("control", w, "flats", total, "best separated", max(counts))

    certificate_indices = [PAIRS.index(pair) for pair in CERTIFICATE]
    normalized = set()
    corrupt_failures = 0
    rank_totals = {}
    for rank in (2, 3, 4):
        roots, flats = roots_and_flats(rank)
        patterns = positive = flat_count = separated_count = tight = 0
        for w in signed_permutations(rank):
            patterns += 1
            total, counts = summary(w, roots, flats, True)
            achieved = sum(counts[i] for i in certificate_indices)
            assert achieved >= total, (w, achieved, total)
            if total:
                positive += 1
                tight += (achieved == total)
                normalized.add(tuple(Fraction(x, total) for x in counts))
            flat_count += total
            separated_count += achieved
            # Replace the third pair by an identical gallery at both ends.
            corrupt_failures += (sum(counts[i] for i in certificate_indices[:2]) < total)
        rank_totals[rank] = (patterns, positive, flat_count, separated_count, tight)
        print("rank", rank, "patterns", patterns, "nonempty", positive, "flats", flat_count,
              "three-pair sum", separated_count, "tight nonempty patterns", tight)
    # Check aggregate table entries after all individual inequalities.
    assert rank_totals == {
        2: (8, 1, 1, 3, 0),
        3: (48, 32, 104, 204, 3),
        4: (384, 310, 1152, 1848, 50),
    }, rank_totals
    assert len(normalized) == 186
    assert corrupt_failures > 0
    print("distinct normalized nonempty rows", len(normalized))
    print("patterns rejecting deletion of the third pair", corrupt_failures)


if __name__ == "__main__":
    check()
