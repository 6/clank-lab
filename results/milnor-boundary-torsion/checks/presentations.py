"""Independent incidence-lattice and Sugawara plumbing presentations."""
from collections import deque
from math import gcd

from exact import column_hermite, integer_coordinates, intersect_congruence


def cycle_basis(n, points):
    """Fundamental cycles with unit coefficient on each successive chord."""
    edges = [(line, n + p) for p, lines in enumerate(points) for line in lines]
    tree = [[] for _ in range(n + len(points))]
    component = list(range(len(tree)))

    def root(vertex):
        while vertex != component[vertex]:
            vertex = component[vertex]
        return vertex

    chords = []
    cycles = []
    for e, (u, v) in enumerate(edges):
        if root(u) != root(v):
            component[root(u)] = root(v)
            tree[u].append((v, e, 1))
            tree[v].append((u, e, -1))
            continue
        parent = {v: None}
        pending = deque([v])
        while u not in parent:
            w = pending.popleft()
            for z, arc, s in tree[w]:
                if z not in parent:
                    parent[z] = (w, arc, s)
                    pending.append(z)
        column = [0] * len(edges)
        column[e] = 1
        while u != v:
            u, arc, s = parent[u]
            column[arc] = s
        cycles.append(column)
        chords.append(e)
    assert len(chords) == len(edges) + 1 - len(tree)
    return edges, chords, [list(row) for row in zip(*cycles)]


def incidence(n, points, omit_point=None, omit_powers=False):
    edges, chords, cycles = cycle_basis(n, points)
    rank = len(chords)
    if not rank:
        return []
    basis = [[int(i == j) for j in range(rank)] for i in range(rank)]
    first = {}
    for e, (_, vertex) in enumerate(edges):
        p = vertex - n
        if p not in first:
            first[p] = e
            continue
        modulus = gcd(n, len(points[p]))
        if omit_powers:
            from exact import prime_powers
            from math import prod
            modulus = prod(prime for prime, _ in prime_powers(modulus))
        if modulus > 1 and p != omit_point:
            condition = [a - b for a, b in zip(cycles[e], cycles[first[p]])]
            if any(c % modulus for c in condition):
                intersect_congruence(basis, condition, modulus)
                column_hermite(basis)
    assert len(points) + n + rank - 1 == len(edges)
    phi = []
    for e, (line, vertex) in enumerate(edges):
        incident = points[vertex - n]
        phi.append([
            int(i in incident) - int(n - 1 in incident)
            - len(incident) * (int(i == line) - int(n - 1 == line))
            for i in range(n - 1)
        ])
    for e, cycle_row in enumerate(cycles):
        for j in range(n - 1):
            value = sum(c * phi[chord][j] for c, chord in zip(cycle_row, chords))
            assert (value - phi[e][j]) % n == 0
    relations = [[n * int(i == j) for j in range(rank)] + phi[chords[i]]
                 for i in range(rank)]
    return integer_coordinates(basis, relations)


def negative_fraction(numerator, denominator):
    while denominator:
        entry = (numerator + denominator - 1) // denominator
        yield entry
        numerator, denominator = denominator, entry * denominator - numerator


def plumbing(n, points):
    """Apply Sugawara §§3.2, 5.2–5.3 to get the signed intersection matrix."""
    multiplicities = [1] * n + [len(lines) // gcd(n, len(lines)) for lines in points]
    genera = [0] * n + [(len(lines) - 2) * (gcd(n, len(lines)) - 1) // 2
                        for lines in points]
    weighted_edges = []
    for p, lines in enumerate(points):
        m = len(lines)
        for u in lines:
            position = u
            previous_multiplicity = 1
            multiplicity = 1
            for entry in negative_fraction(n, n - m):
                next_position = len(multiplicities)
                multiplicities.append(multiplicity)
                genera.append(0)
                weighted_edges.append((position, next_position, -1))
                position = next_position
                previous_multiplicity, multiplicity = (
                    multiplicity, entry * multiplicity - previous_multiplicity
                )
            point_vertex = n + p
            assert multiplicity == multiplicities[point_vertex]
            weighted_edges.append((position, point_vertex, -1))
    original_vertex_count = len(multiplicities)
    for i in range(n):
        multiplicities.append(1)
        weighted_edges.append((i, original_vertex_count + i, 1))
    a = [[0] * len(multiplicities) for _ in multiplicities]
    for u, v, sign in weighted_edges:
        a[u][v] += sign
        a[v][u] += sign
    for i, row in enumerate(a):
        total = sum(x * m for x, m in zip(row, multiplicities))
        assert total % multiplicities[i] == 0
        row[i] = -total // multiplicities[i]
    assert all(sum(x * m for x, m in zip(row, multiplicities)) == 0 for row in a)
    closed = [row[:original_vertex_count] for row in a[:original_vertex_count]]
    graph_rank = len(weighted_edges) - n + 1 - original_vertex_count
    return closed, graph_rank + 2 * sum(genera), weighted_edges[:-n]
