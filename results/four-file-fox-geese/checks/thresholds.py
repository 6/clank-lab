"""Replay the shallow-board comparisons without rank deletion or certificate data."""

from collections import defaultdict, deque


# Options of the auxiliary game -H for each mover (Left = 0, Right = 1).
OPTIONS = {
    "0": ((), ()),
    "-E": (("-E",), ("0",)),
    "-T": (("0",), ("-E",)),
    "star": (("0",), ("0",)),
}


def successors(width, back, depth, state):
    geese, fox, auxiliary, mover = state
    for option in OPTIONS[auxiliary][mover]:
        yield geese, fox, option, 1 - mover

    occupied = {*geese, fox}
    pieces = (fox,) if mover else geese
    for piece in pieces:
        file, rank = piece
        for dy in ((-1, 1) if mover else (1,)):
            for dx in (-1, 1):
                dest = file + dx, rank + dy
                if not (0 <= dest[0] < width and -back <= dest[1] < depth):
                    continue
                if dest in occupied:
                    continue
                if mover:
                    yield geese, dest, auxiliary, 0
                else:
                    moved = tuple(sorted(dest if g == piece else g for g in geese))
                    yield moved, fox, auxiliary, 1


def matches(width, back, depth, geese, fox, auxiliary):
    roots = [(tuple(sorted(geese)), fox, auxiliary, mover) for mover in (0, 1)]
    predecessors = defaultdict(list)
    degree = {}
    pending = list(roots)
    while pending:
        state = pending.pop()
        if state in degree:
            continue
        moves = list(successors(width, back, depth, state))
        degree[state] = len(moves)
        for child in moves:
            predecessors[child].append(state)
            if child not in degree:
                pending.append(child)

    for survivor in (0, 1):
        remaining = degree.copy()
        losing = {s for s, count in degree.items() if not count and s[-1] == survivor}
        queue = deque(losing)
        while queue:
            child = queue.popleft()
            for parent in predecessors[child]:
                if parent in losing:
                    continue
                remaining[parent] -= 1
                if parent[-1] != survivor or remaining[parent] == 0:
                    losing.add(parent)
                    queue.append(parent)
        if roots[1 - survivor] in losing:
            return False
    return True


def check(width, back, depth, geese, fox, auxiliary, expected):
    result = matches(width, back, depth, geese, fox, auxiliary)
    if result != expected:
        raise ValueError((width, back, depth, geese, fox, auxiliary, result))
    print(f"{width} files B={back} D={depth} fox={chr(97 + fox[0])}{fox[1]} "
          f"auxiliary={auxiliary} equality={result}")


if __name__ == "__main__":
    four = ((1, 0), (2, 1))
    six_staggered = ((1, 0), (3, 0), (4, 1))
    six_level = ((1, 0), (3, 0), (5, 0))
    for auxiliary in ("0", "-E", "-T"):
        check(4, 1, 4, four, (0, 3), auxiliary, False)
    check(4, 1, 5, four, (0, 3), "-E", True)
    for fox, auxiliary in [((0, 5), "0"), ((1, 6), "star"),
                           ((3, 6), "star"), ((5, 6), "star")]:
        check(6, 1, 7, six_staggered, fox, auxiliary, False)
        check(6, 1, 8, six_staggered, fox, auxiliary, True)
    for rank in (2, 4):
        check(6, 2, 6, six_level, (5, rank), "0", False)
        check(6, 2, 8, six_level, (5, rank), "0", True)
