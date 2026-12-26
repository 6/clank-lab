"""Read the labeled certificate. Use bin scans and subsets of labeled jobs."""
import re
import sys
from pathlib import Path


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def pack(cost, n, capacity):
    pending = sorted(cost, key=lambda j: (-cost[j], j))
    rows = []
    for _ in range(n):
        row, left, room = [], [], capacity
        for j in pending:
            if cost[j] <= room:
                row.append(j)
                room -= cost[j]
            else:
                left.append(j)
        rows.append(row)
        pending = left
    return rows, pending


def benchmark(cost, residual, cap):
    # DFS over increasing ID combinations. Input costs decrease with ID.
    # Every feasible subset has feasible prefixes, as all costs are positive.
    jobs = sorted(residual)
    best = ()

    def visit(start, room, prefix):
        nonlocal best
        # For strictly positive entries, tuple order agrees with zero padding.
        best = max(best, prefix)
        for pos in range(start, len(jobs)):
            size = cost[jobs[pos]]
            if size <= room:
                visit(pos + 1, room - size, prefix + (size,))

    visit(0, cap, ())
    return best


def control():
    jobs = dict(enumerate([44, 24, 24, 22, 21, 17, 8, 8, 6, 6], 1))
    require(pack(jobs, 3, 60)[1] == [] and pack(jobs, 3, 61)[1] == [10],
            "control")


def check(path):
    lines = Path(path).read_bytes().splitlines()
    require(len(lines) == 45 and all(re.fullmatch(rb"[1-9][0-9]*( [1-9][0-9]*)*", line)
                                     for line in lines), "format")
    header, values, *data = [list(map(int, line.split())) for line in lines]
    require(len(header) == 4, "header")
    n, mu, low, high = header
    require(n == 14 and mu == 8792 and 7 * low == 8 * mu
            and 1256 * high == 1439 * mu and high > low, "threshold")
    require(values == [8792] + [5418]*8 + [4655] + [2996]*7 +
            [2800]*3 + [2100]*4 + [1680]*16, "costs")
    cost = dict(enumerate(values, 1))
    partition = data[:n]
    require(sorted(j for row in partition for j in row) == sorted(cost), "partition IDs")
    require(max(values) == mu and all(sum(cost[j] for j in row) <= mu
                                      for row in partition), "partition loads")

    small, large, rest = data[n:2*n], data[2*n:3*n], data[-1]
    require(pack(cost, n, low) == (small, []), "lower scan")
    rows, pending = pack(cost, n, high)
    require(rows == large, "upper scan")
    require(pending == rest == [40], "remainder")
    # Each prescribed scan makes the very same choices throughout this
    # interval if each accepted running load fits at its left endpoint
    # and each rejected trial load is at least its excluded right endpoint.
    for row in small:
        require(sum(cost[j] for j in row) <= 9898, "interval load")
    require(pack(cost, n, 10072) == (small, []), "interval decisions")

    remaining = set(cost)
    strict = []
    for i, row in enumerate(large, 1):
        best = benchmark(cost, remaining, low)
        actual = tuple(sorted((cost[j] for j in row), reverse=True))
        require(actual >= best, f"validity row {i}")
        if actual > best:
            strict.append((i, actual, best))
        remaining.difference_update(row)
    require(strict == [(2, (5418, 4655), (5418, 2996))] and remaining == {40},
            "dominance or uncovered job")
    print(f"bin scan: mu={mu}, capacities={low},{high}, remainder={rest}, "
          f"FFV={n}, strict={strict}")


if __name__ == "__main__":
    control()
    check(sys.argv[1])
