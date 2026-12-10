"""Check peg solitaire on an explicit undirected graph, without a solver."""
import argparse
from itertools import product
import json
from pathlib import Path


class Invalid(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Invalid(message)


def mask(vertices):
    result = 0
    for vertex in vertices:
        result |= 1 << vertex
    return result


class Board:
    def __init__(self, size, edges):
        self.full = (1 << size) - 1
        self.neighbors = [set() for _ in range(size)]
        for u, v in edges:
            self.neighbors[u].add(v)
            self.neighbors[v].add(u)

    def replay(self, occupied, jumps):
        states = [occupied]
        for index, triple in enumerate(jumps, 1):
            require(len(triple) == 3, f'jump {index}: expected three sites')
            a, b, c = triple
            require(
                all(type(v) is int and 0 <= v < len(self.neighbors) for v in triple),
                f'jump {index}: site outside board',
            )
            require(len(set(triple)) == 3, f'jump {index}: repeated site')
            require(
                a in self.neighbors[b] and c in self.neighbors[b],
                f'jump {index}: middle is not adjacent to both ends',
            )
            sources = mask((a, b))
            destination = 1 << c
            require(occupied & sources == sources, f'jump {index}: missing peg')
            require(occupied & destination == 0, f'jump {index}: occupied destination')
            occupied ^= sources | destination
            states.append(occupied)
        return states


def cartesian(left_size, left_edges, right_size, right_edges):
    """Site (u,v) is u * right_size + v."""
    edges = [
        (u * right_size + j, v * right_size + j)
        for u, v in left_edges for j in range(right_size)
    ]
    edges.extend(
        (i * right_size + u, i * right_size + v)
        for i in range(left_size) for u, v in right_edges
    )
    return Board(left_size * right_size, edges)


def star(leaves):
    return [(0, v) for v in range(1, leaves + 1)]


def check_macros(records):
    # The numbering puts the two columns consecutively, so build S_1 x S_3.
    board = cartesian(2, star(1), 4, star(3))
    expected = set(product((0, 1, 4, 5), (0, 1)))
    for row in records:
        hole, parity = row['hole'], row['parity']
        key = hole, parity
        require(key in expected, f'macro {key}: unexpected or repeated row')
        expected.remove(key)
        try:
            start = board.full ^ (1 << hole)
            setup = board.replay(start, row['setup'])[-1]
            forward = board.replay((setup & 15) | 240, row['forward'])[-1]
            require(forward >> 4 == 3, 'forward: wrong fresh-column output')
            backward = board.replay((forward & 15) | 240, row['backward'])[-1]
            require(backward == (setup & 15) | 48, 'backward: wrong return interface')
            before_finish = (setup & 240) | ((forward if parity else setup) & 15)
            finish = board.replay(before_finish, row['finish'])[-1]
            require(finish == 51 ^ (1 << hole), 'finish: wrong restored board')
        except Invalid as error:
            raise Invalid(f'macro {key}: {error}') from error
    require(not expected, f'missing macro rows {sorted(expected)}')
    return len(records)


def check_bases(records):
    shapes = [(1, 1), (2, 2), (2, 3), (3, 3)]
    expected = set()
    for m, n in shapes:
        for fixed in (0, 1):
            expected.add((m, n, fixed, fixed + n + 1))
            expected.add((m, n, fixed * (n + 1), fixed * (n + 1) + 1))
    for row in records:
        m, n, hole, last = (row[k] for k in ('m', 'n', 'hole', 'last'))
        key = m, n, hole, last
        require(key in expected, f'base {key}: unexpected or repeated representative')
        expected.remove(key)
        board = cartesian(m + 1, star(m), n + 1, star(n))
        try:
            states = board.replay(board.full ^ (1 << hole), row['play'])
            require(states[-1] == 1 << last, 'wrong terminal singleton')
            fibers = [
                mask(i * (n + 1) + j for j in range(n + 1)) for i in range(m + 1)
            ]
            fibers.extend(mask(i * (n + 1) + j for i in range(m + 1)) for j in range(n + 1))
            for fiber in fibers:
                require(any(0 < s & fiber < fiber for s in states), f'unmixed fiber {fiber:#x}')
        except Invalid as error:
            raise Invalid(f'base {key}: {error}') from error
    require(not expected, f'missing base rows {sorted(expected)}')
    return len(records)


def main():
    directory = Path(__file__).resolve().parent.parent / 'data'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--macros', type=Path, default=directory / 'macros.json')
    parser.add_argument('--bases', type=Path, default=directory / 'basis.json')
    args = parser.parse_args()
    try:
        macros = check_macros(json.loads(args.macros.read_text()))
        bases = check_bases(json.loads(args.bases.read_text()))
    except Invalid as error:
        parser.exit(1, f'rejected: {error}\n')
    print(f'checked {macros} parity macros and {bases} base plays')


if __name__ == '__main__':
    main()
