#!/usr/bin/env python3
"""Check the complete fixed-margin fibers over the cyclic groups C63 and C513."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys


WITNESS_SHA256 = "3795db8d7b241759a29270cc961fb3acaa8e648316ed9014bbfc1845271de2a9"
EXPECTED = {63: (3, 42), 513: (9, 3066)}


class Rejected(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def read_witnesses():
    raw = Path(__file__).with_name("witnesses.json").read_bytes()
    require(sha256(raw).hexdigest() == WITNESS_SHA256, "witness SHA-256 mismatch")
    return json.loads(raw)


def full_support(order, margins):
    first, second, third = margins
    support = []
    for a, b in product(first, second):
        c = (-a - b) % order
        if c in third:
            support.append((a, b, c))
    return sorted(support)


def endpoints(order, blocks):
    tables = ({}, {})
    for _, first, second, weight in blocks:
        for u, v in product(range(2), repeat=2):
            a, b = first[u], second[v]
            flow = (a, b, (-a - b) % order)
            tables[int(u == v)][flow] = weight
    return tables


def table_margins(table):
    margins = tuple(Counter() for _ in range(3))
    for flow, count in table.items():
        for axis, label in enumerate(flow):
            margins[axis][label] += count
    return margins


def check_source_projections(blocks, margins, r):
    p, h = 3 * r, 2 * r + 1
    residues = [0]
    power = 1
    for _ in range(r):
        residues.append(power)
        power = 2 * power % p
    residues.extend((-u) % p for u in residues[1:])
    require({s for s in range(1, p) if gcd(s, p) == 1} == set(residues[1:]),
            "unit residues differ from the two doubling chains")

    def project(label):
        return label % p, label % h

    for tag, (residue, first, second, weight) in enumerate(blocks):
        require(residue == residues[tag], "block residue differs from construction")
        if tag == 0:
            first_expected, second_expected = [(p - 1, 0), (0, 0)], [(0, 0), (1, 0)]
            weight_expected = (1 << r) - 1
        else:
            first_expected = [(0, tag), (residue, tag)]
            second_expected = [(0, -tag % h), (residue, -tag % h)]
            weight_expected = 1 << (r - 1 - ((tag - 1) % r))
        require([project(a) for a in first] == first_expected,
                "first-label CRT projection differs from construction")
        require([project(b) for b in second] == second_expected,
                "second-label CRT projection differs from construction")
        require(weight == weight_expected, "weight differs from construction")
    require({project(c) for c in margins[2]} == {(-s % p, 0) for s in residues},
            "third-label CRT projections differ from construction")


def exact_column_minor(matrix):
    """Find a full-column-size minor by fraction-free Bareiss elimination.

    The pivot rows, in selection order, form an original square submatrix.
    Its signed determinant in this row order is the final pivot. Each division
    is exact over the integers, and a missing pivot rejects the rank bound.
    """
    work = [row[:] for row in matrix]
    rows = len(work)
    columns = len(work[0])
    row_order = list(range(rows))
    last = 1
    for col in range(columns):
        index = next((row for row in range(col, rows) if work[row][col]), None)
        require(index is not None, "no full-column-size nonzero minor")
        work[col], work[index] = work[index], work[col]
        row_order[col], row_order[index] = row_order[index], row_order[col]
        pivot_row = work[col]
        pivot = pivot_row[col]
        if col + 1 == columns:
            return pivot, row_order[:columns]
        for row in work[col + 1:]:
            factor = row[col]
            for j in range(col + 1, columns):
                row[j], remainder = divmod(pivot * row[j] - factor * pivot_row[j], last)
                require(remainder == 0, "non-exact division in Bareiss elimination")
            row[col] = 0
        last = pivot
    raise Rejected("empty matrix")


def interval_for_nonnegative_integral_tables(base, direction):
    # For slope d > 0, ceil(-base/d) equals -(base//d).
    low = max(-(a // d) for a, d in zip(base, direction) if d > 0)
    high = min(a // -d for a, d in zip(base, direction) if d < 0)
    return low, high


def direct_enumeration(flows, margins):
    """Enumerate all first/second-margin tables row by row, then test third margins."""
    first, second, third = margins
    by_first = {a: [] for a in first}
    for index, (a, b, c) in enumerate(flows):
        by_first[a].append((index, b, c))
    first_rows = list(by_first.items())
    remaining = second.copy()
    table = [0] * len(flows)
    matches = set()
    tested = 0

    def enumerate_rows(row):
        nonlocal tested
        if row == len(first_rows):
            if any(remaining.values()):
                return
            tested += 1
            actual_third = Counter()
            for (_, _, c), count in zip(flows, table):
                actual_third[c] += count
            if actual_third == third:
                matches.add(tuple(table))
            return
        a, entries = first_rows[row]

        def allocate(cell, total):
            if cell == len(entries):
                if total == 0:
                    enumerate_rows(row + 1)
                return
            index, b, _ = entries[cell]
            counts = range(min(total, remaining[b]) + 1)
            if cell + 1 == len(entries):
                counts = (total,) if total <= remaining[b] else ()
            for count in counts:
                table[index] = count
                remaining[b] -= count
                allocate(cell + 1, total - count)
                remaining[b] += count

        allocate(0, first[a])

    enumerate_rows(0)
    return tested, matches


def check(order, fixture, brute_force):
    r, degree = EXPECTED[order]
    p, h = 3 * r, 2 * r + 1
    require(fixture["r"] == r and p * h == order and gcd(p, h) == 1,
            "wrong cyclic group order or CRT moduli")
    blocks = fixture["blocks"]
    require(len(blocks) == h and len(fixture["third_margin"]) == h,
            "wrong witness dimensions")
    first, second = {}, {}
    first_block, second_block = {}, {}
    for block, (_, aa, bb, x) in enumerate(blocks):
        require(len(aa) == len(bb) == 2, "block does not have two labels per margin")
        require(type(x) is int and x > 0, "block weight is not a positive integer")
        for a, b in zip(aa, bb):
            require(a not in first and b not in second, "repeated first or second label")
            first[a], second[b] = x, x
            first_block[a], second_block[b] = block, block
    third = dict(fixture["third_margin"])
    require(len(third) == h and all(type(x) is int and x > 0 for x in third.values()),
            "third margins require distinct labels and positive integer counts")
    margins = first, second, third
    require(all(type(label) is int and 0 <= label < order
                for margin in margins for label in margin),
            "a margin label lies outside the cyclic group")

    # Scan every first/second label pair before making any block assumption.
    flows = full_support(order, margins)
    for a, b, _ in flows:
        require(first_block[a] == second_block[b],
                f"allowable pair ({a}, {b}) crosses witness blocks")
    minus, plus = endpoints(order, blocks)
    require(minus.keys().isdisjoint(plus), "endpoint supports intersect")
    require(set(flows) == (minus.keys() | plus.keys()) and len(flows) == 4 * h,
            "complete allowed support differs from endpoint union")
    for name, table in (("off-diagonal", minus), ("diagonal", plus)):
        actual = table_margins(table)
        for axis, (observed, expected) in enumerate(zip(actual, margins), start=1):
            require(observed == expected,
                    f"{name} endpoint column {axis} margin differs from witness")
        require(sum(table.values()) == degree, "endpoint has the wrong degree")

    check_source_projections(blocks, margins, r)
    base = tuple(minus.get(flow, 0) for flow in flows)
    other = tuple(plus.get(flow, 0) for flow in flows)
    direction = tuple(b - a for a, b in zip(base, other))
    margin_keys = [(axis, label) for axis, margin in enumerate(margins) for label in margin]
    matrix = [[int(flow[axis] == label) for flow in flows] for axis, label in margin_keys]
    require(all(sum(value * delta for value, delta in zip(row, direction)) == 0
                for row in matrix), "endpoint difference is not in the integer kernel")
    primitive_column = next((j for j, delta in enumerate(direction) if delta == 1), None)
    require(primitive_column is not None, "endpoint difference has no coefficient +1")
    reduced = [row[:primitive_column] + row[primitive_column + 1:] for row in matrix]
    determinant, pivot_rows = exact_column_minor(reduced)
    require(determinant != 0 and len(pivot_rows) == len(flows) - 1,
            "minor does not certify nullity one")

    # The nonzero minor gives rational nullity one. The +1 cell makes each
    # integral null vector an integral multiple of the endpoint difference.
    low, high = interval_for_nonnegative_integral_tables(base, direction)
    require((low, high) == (0, 1), "integer box admits a table besides the endpoints")

    result = {
        "admissible_flows": len(flows),
        "degree": degree,
        "group_order": order,
        "matrix_rows": len(matrix),
        "minor_determinant": determinant,
        "minor_order": len(pivot_rows),
        "pairs_scanned": len(first) * len(second),
        "primitive_flow": flows[primitive_column],
        "tables": high - low + 1,
    }
    if brute_force:
        tested, matches = direct_enumeration(flows, margins)
        require(tested == 7200, "unexpected number of first/second-margin tables")
        require(matches == {base, other}, "direct enumeration disagrees with rank check")
        result["brute_force_tables_tested"] = tested
        result["brute_force_matches"] = len(matches)
    return result


def corrupt(order, fixture, control):
    p = 3 * fixture["r"]
    h = 2 * fixture["r"] + 1
    if control == "tag":
        # Preserve the first CRT coordinate while moving the reset row to tag 1.
        first = fixture["blocks"][0][1]
        first[0] = (first[0] + p * pow(p, -1, h)) % order
    elif control == "weight":
        fixture["blocks"][0][3] += 1
    elif control == "column-order":
        fixture["blocks"][0][2].reverse()
    elif control == "third-symbol":
        # Replace the zero symbol by a CRT residue of 3 with the same zero tag.
        fixture["third_margin"][0][0] = h * (3 * pow(h, -1, p) % p)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", type=int, choices=EXPECTED, help="check only this order")
    parser.add_argument("--corrupt", choices=("tag", "weight", "column-order", "third-symbol"))
    args = parser.parse_args()
    if args.corrupt and args.group is None:
        parser.error("--corrupt needs --group")
    order = args.group
    try:
        witnesses = read_witnesses()
        for order in ([args.group] if args.group else EXPECTED):
            fixture = witnesses[str(order)]
            if args.corrupt:
                corrupt(order, fixture, args.corrupt)
            result = check(order, fixture, brute_force=(order == 63))
            print(json.dumps(result, sort_keys=True))
    except Rejected as error:
        location = f" C{order}" if order is not None else ""
        print(f"REJECTED{location}: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
