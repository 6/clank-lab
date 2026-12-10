"""Check the four-way junction certificate using only integer coordinates."""
import argparse
import json
from itertools import combinations
from pathlib import Path


PORTS = {"west": (-6, 0), "east": (6, 0), "south": (0, -6), "north": (0, 6)}


def distance(p, q):
    return abs(p[0] - q[0]) + abs(p[1] - q[1])


def wall_distance(p):
    """Minimum distance from p to the four semi-infinite wall segments."""
    x, y = p
    return min(abs(y - 1) + max(0, 5 - abs(x)),
               abs(x - 1) + max(0, 5 - abs(y)))


def point(value):
    if not isinstance(value, list) or len(value) != 2 or any(type(n) is not int for n in value):
        raise ValueError("expected a pair of integers")
    return tuple(value)


def check(data):
    raw = data["anchors"]
    dots = {point(p) for p in raw}
    if len(dots) != len(raw) or any(max(map(abs, p)) > 5 for p in dots):
        raise ValueError("duplicate or out-of-box anchor")
    if any(distance(p, q) < 3 for p, q in combinations(dots, 2)):
        raise ValueError("two dot components too close")
    if any(wall_distance(p) < 3 for p in dots):
        raise ValueError("dot too close to a wall")
    arms = {(j, 1) for j in (-6, -5, 5, 6)} | {(1, j) for j in (-6, -5, 5, 6)}
    anchors = dots | arms
    if set(data["paths"]) != set(PORTS):
        raise ValueError("wrong ports")
    for name, end in PORTS.items():
        path = [point(p) for p in data["paths"][name]]
        if not path or path[0] != (0, 0) or path[-1] != end:
            raise ValueError(f"{name}: endpoints")
        if any(distance(p, q) != 1 for p, q in zip(path, path[1:])):
            raise ValueError(f"{name}: disconnected walk")
        for p in path:
            if max(map(abs, p)) > 6 or p in anchors:
                raise ValueError(f"{name}: invalid track site {p}")
            if sum(distance(p, a) == 1 for a in anchors) != 1:
                raise ValueError(f"{name}: missing or ambiguous support at {p}")
    return [len(data["paths"][name]) - 1 for name in PORTS]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path,
                        default=Path(__file__).resolve().parents[1] / "data" / "junction.json")
    args = parser.parse_args()
    try:
        lengths = check(json.loads(args.certificate.read_text()))
    except (ValueError, KeyError, TypeError) as error:
        parser.exit(1, f"reject: {error}\n")
    print("four paths, lengths (west, east, south, north):", *lengths)
