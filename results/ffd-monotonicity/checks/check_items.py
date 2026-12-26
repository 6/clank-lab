"""Independent finite checker for the positive-cost FFD/FFV witness."""

import sys
from collections import Counter
from itertools import product
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def parse_row(lines, index, label):
    try:
        return list(map(int, lines[index].split()))
    except (IndexError, ValueError):
        raise ValueError(f"{label}: invalid row at line {index + 1}") from None


def ffd(costs, n, threshold):
    """Visit items once in decreasing cost, breaking ties by ascending ID."""
    rows = [[] for _ in range(n)]
    loads = [0] * n
    remainder = []
    for item in sorted(costs, key=lambda i: (-costs[i], i)):
        for b in range(n):
            if loads[b] + costs[item] <= threshold:
                rows[b].append(item)
                loads[b] += costs[item]
                break
        else:
            remainder.append(item)
    return rows, remainder


def lex_vector(values, width):
    return tuple(sorted(values, reverse=True)) + (0,) * (width - len(values))


def check_ffv(costs, rows, threshold):
    remaining = set(costs)
    for b, row in enumerate(rows, 1):
        require(set(row) <= remaining and len(set(row)) == len(row),
                f"upper: invalid residual membership in row {b}")
        counts = Counter(costs[i] for i in remaining)
        sizes = sorted(counts, reverse=True)
        ranges = [range(min(counts[s], threshold // s) + 1) for s in sizes]
        actual = lex_vector([costs[i] for i in row], len(costs))
        # Each subset of the residual has one such multiplicity vector.
        # Conversely every bounded vector is realizable by residual IDs.
        for multiplicities in product(*ranges):
            if sum(s * m for s, m in zip(sizes, multiplicities)) <= threshold:
                values = [s for s, m in zip(sizes, multiplicities) for _ in range(m)]
                require(actual >= lex_vector(values, len(costs)),
                        f"upper: FFV violation in row {b}, feasible costs {values}")
        # FFV compares against the actual earlier rows; a row itself
        # need not be feasible at this threshold.
        remaining.difference_update(row)
    return sorted(remaining)


def control():
    sizes = [44, 24, 24, 22, 21, 17, 8, 8, 6, 6]
    costs = dict(enumerate(sizes, 1))
    _, rest60 = ffd(costs, 3, 60)
    _, rest61 = ffd(costs, 3, 61)
    require(rest60 == [] and [costs[i] for i in rest61] == [6],
            "control: expected complete packing at 60 and one 6 left at 61")


def check(path):
    lines = Path(path).read_text(encoding="ascii").splitlines()
    header = parse_row(lines, 0, "threshold")
    require(header == [14, 8792, 10048, 10073], "threshold: header mismatch")
    n, mu, lower, upper = header
    require(7 * lower == 8 * mu and 1256 * upper == 1439 * mu
            and mu <= lower < upper, "threshold: ratio mismatch")

    sizes = parse_row(lines, 1, "costs")
    expected = ([8792] + [5418] * 8 + [4655] + [2996] * 7
                + [2800] * 3 + [2100] * 4 + [1680] * 16)
    require(sizes == expected and all(s > 0 for s in sizes), "costs: mismatch")
    costs = dict(enumerate(sizes, 1))

    require(len(lines) == 3 * n + 3, "partition/lower/upper/remainder: row count")
    partition = [parse_row(lines, i, "partition") for i in range(2, 2 + n)]
    lower_rows = [parse_row(lines, i, "lower") for i in range(2 + n, 2 + 2 * n)]
    upper_rows = [parse_row(lines, i, "upper") for i in range(2 + 2 * n, 2 + 3 * n)]
    remainder = parse_row(lines, 2 + 3 * n, "remainder")

    require(sorted(i for row in partition for i in row) == list(costs),
            "partition: IDs do not cover each item exactly once")
    require(max(sum(costs[i] for i in row) for row in partition) == mu
            and max(sizes) == mu, "partition: MMS bounds do not coincide")

    require(ffd(costs, n, lower) == (lower_rows, []),
            "lower: labeled trace or coverage mismatch")
    computed_rows, computed_remainder = ffd(costs, n, upper)
    require(computed_rows == upper_rows, "upper: labeled trace mismatch")
    require(remainder == computed_remainder == [40],
            "remainder: expected exactly ID 40")
    require(check_ffv(costs, upper_rows, lower) == remainder,
            "remainder: FFV residual mismatch")

    # All bin loads and costs are integers, so every feasibility
    # comparison at real T has the same outcome at floor(T).
    # Induction through the fixed item order gives identical labeled traces.
    for threshold in range(9898, upper):
        require(ffd(costs, n, threshold) == (lower_rows, []),
                f"lower: interval trace mismatch at {threshold}")

    print("OK: MMS, both FFD traces, upper remainder, FFV at 10048, "
          "lower trace on [9898, 10073), and solved control")


if __name__ == "__main__":
    try:
        require(len(sys.argv) == 2, "usage: python3 check_items.py FILE")
        control()
        check(sys.argv[1])
    except (OSError, UnicodeError, ValueError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
