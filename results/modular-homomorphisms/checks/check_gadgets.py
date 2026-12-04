#!/usr/bin/env python3
"""Exact finite checks of the pinned square-free graph gadgets (stdlib only)."""

import argparse
from collections import Counter, deque
from itertools import combinations, permutations, product
from time import monotonic


PRIMES = (2, 3)
MAX_EXHAUSTIVE_ORDER = 5


def graph(order, edges):
    adjacency = {vertex: set() for vertex in range(order)}
    for u, v in edges:
        if u == v:
            raise ValueError("graphs must be loopless")
        adjacency[u].add(v)
        adjacency[v].add(u)
    return adjacency


def induced(adjacency, kept):
    return {vertex: adjacency[vertex] & kept for vertex in sorted(kept)}


def components(adjacency):
    remaining = set(adjacency)
    while remaining:
        root = min(remaining)
        reached = {root}
        queue = deque([root])
        while queue:
            for other in sorted(adjacency[queue.popleft()] - reached):
                reached.add(other)
                queue.append(other)
        yield reached
        remaining -= reached


def hom_count(source, target, pins):
    """Count assignments by direct backtracking against the adjacency tables."""
    if any(vertex not in source or value not in target for vertex, value in pins.items()):
        return 0
    domains = {
        vertex: {pins[vertex]} if vertex in pins else set(target)
        for vertex in source
    }

    def extend(available):
        if not available:
            return 1
        vertex = min(available, key=lambda u: (len(available[u]), -len(source[u]), u))
        others = {u: choices for u, choices in available.items() if u != vertex}
        total = 0
        for image in sorted(available[vertex]):
            choices = others.copy()
            for neighbour in source[vertex] & others.keys():
                choices[neighbour] = choices[neighbour] & target[image]
            total += extend(choices)
        return total

    return extend(domains)


def is_square_free(adjacency):
    return all(
        len(adjacency[u] & adjacency[v]) <= 1
        for u, v in combinations(adjacency, 2)
    )


def cycle_edges(cycle):
    return list(zip(cycle, cycle[1:] + cycle[:1]))


def cycles(adjacency):
    """Each unoriented genuine cycle once, up to cyclic rotation."""
    for length in range(3, len(adjacency) + 1):
        for vertices in combinations(adjacency, length):
            for tail in permutations(vertices[1:]):
                if tail[0] >= tail[-1]:
                    continue
                cycle = vertices[:1] + tail
                if all(v in adjacency[u] for u, v in cycle_edges(cycle)):
                    yield cycle


class Gadget:
    def __init__(self, terminals):
        self.order = terminals
        self.edges = []
        self.pins = {}

    def fresh(self):
        vertex = self.order
        self.order += 1
        return vertex

    def pin_neighbour(self, vertex, value):
        pin = self.fresh()
        self.edges.append((vertex, pin))
        self.pins[pin] = value

    def attach_cycle(self, root, cycle, *, omit_root_pin=False):
        vertices = (root,) + tuple(self.fresh() for _ in cycle[1:])
        self.edges.extend(cycle_edges(vertices))
        for index, (vertex, value) in enumerate(zip(vertices, cycle)):
            if index == 0 and omit_root_pin:
                continue
            self.pin_neighbour(vertex, value)

    def add_path(self, left, right, length):
        vertices = (left,) + tuple(self.fresh() for _ in range(length - 1)) + (right,)
        self.edges.extend(zip(vertices, vertices[1:]))

    def input(self):
        return graph(self.order, self.edges), self.pins


def check_cycle(target, cycle, *, omit_root_pin=False):
    by_root = {}
    for i, root in enumerate(cycle):
        rotation = cycle[i:] + cycle[:i]
        unary = Gadget(1)
        unary.attach_cycle(0, rotation, omit_root_pin=omit_root_pin)
        source, pins = unary.input()
        actual = {value: hom_count(source, target, pins | {0: value}) for value in target}
        expected = {value: int(value in (rotation[1], rotation[-1])) for value in target}
        if actual != expected:
            raise ValueError(f"cycle unary at {root}: expected {expected}, got {actual}")
        by_root[root] = rotation

    for i, (left, right) in enumerate(cycle_edges(cycle)):
        binary = Gadget(2)
        binary.attach_cycle(0, by_root[left])
        binary.attach_cycle(1, by_root[right])
        binary.edges.append((0, 1))
        source, pins = binary.input()
        allowed = {
            (right, left),
            (right, cycle[(i + 2) % len(cycle)]),
            (cycle[i - 1], left),
        }
        for u, v in product(target, repeat=2):
            actual = hom_count(source, target, pins | {0: u, 1: v})
            expected = int((u, v) in allowed)
            if actual != expected:
                raise ValueError(f"cycle binary {(left, right, u, v)}: {actual} != {expected}")
    return len(cycle)


def leaf_block(target, prime):
    for parent in sorted(target):
        leaves = sorted(v for v in target[parent] if len(target[v]) == 1)
        if len(leaves) >= prime:
            return parent, set(leaves[:prime])
    return None


def trim_target(target, prime):
    while (block := leaf_block(target, prime)) is not None:
        _, deleted = block
        target = induced(target, target.keys() - deleted)
    return target


def remove_deleted_leaf_pins(source, pins, parent, deleted):
    gone = {vertex for vertex, image in pins.items() if image in deleted}
    kept = source.keys() - gone
    changed = dict(pins)
    for vertex in sorted(gone):
        for neighbour in source[vertex]:
            if neighbour in changed and changed[neighbour] != parent:
                return None
            changed[neighbour] = parent
    return induced(source, kept), {vertex: changed[vertex] for vertex in kept & changed.keys()}


def trim_pinned_count(source, target, pins, prime):
    if any(image not in target for image in pins.values()):
        return 0
    while (block := leaf_block(target, prime)) is not None:
        parent, deleted = block
        reduced = remove_deleted_leaf_pins(source, pins, parent, deleted)
        if reduced is None:
            return 0
        source, pins = reduced
        target = induced(target, target.keys() - deleted)
    if all(is_star(induced(target, vs)) for vs in components(target)):
        return star_count(source, target, pins, prime)
    return hom_count(source, target, pins) % prime


def is_star(tree):
    return len(tree) == 1 or any(len(neighbours) == len(tree) - 1 for neighbours in tree.values())


def tree_walk(tree, root):
    paths = {root: (root,)}
    queue = deque([root])
    while queue:
        vertex = queue.popleft()
        for neighbour in sorted(tree[vertex] - paths.keys()):
            paths[neighbour] = paths[vertex] + (neighbour,)
            queue.append(neighbour)
    return paths


def marked_path(tree, prime):
    diameter = max(
        (path for root in tree for path in tree_walk(tree, root).values()),
        key=lambda path: (len(path), path),
    )
    special = [i for i, v in enumerate(diameter) if len(tree[v]) % prime != 1]
    if len(diameter) < 4 or len(special) < 2 or special[0] != 1 or special[-1] != len(diameter) - 2:
        raise ValueError(f"terminal nonstar diameter invariant failed: {diameter}, {special}")
    return diameter[special[0]:special[1] + 1]


def check_tree_path(tree, path, prime):
    distance = len(path) - 1
    left, right = path[0], path[-1]
    marked_left, marked_right = path[1], path[-2]
    left_images, right_images = tree[left], tree[right]
    if any((len(images) - 1) % prime == 0 for images in (left_images, right_images)):
        raise ValueError(f"zero BIS weight for {path} modulo {prime}")
    source = graph(len(path), zip(range(distance), range(1, len(path))))
    both_marked = 1
    if distance > 1:
        both_marked = sum(len(tree[v]) for v in path[1:-1]) - (distance - 2)

    checks = 0
    for a, b in product(left_images, right_images):
        actual = hom_count(source, tree, {0: a, distance: b})
        # The fast walk recurrence is also checked against direct assignment enumeration.
        walks = Counter({a: 1})
        for _ in range(distance):
            extended = Counter()
            for vertex, count in walks.items():
                for neighbour in tree[vertex]:
                    extended[neighbour] += count
            walks = extended
        if a == marked_left and b == marked_right:
            expected = both_marked
        else:
            expected = int(a == marked_left or b == marked_right)
        expected_mod = int(a == marked_left or b == marked_right)
        if actual != walks[b] or actual != expected or actual % prime != expected_mod:
            raise ValueError(
                f"tree matrix {path}, endpoints {(a, b)}, p={prime}: "
                f"assignments={actual}, walks={walks[b]}, expected={expected}"
            )
        checks += 1
    return checks, both_marked


def labelled_graphs(order):
    possible_edges = tuple(combinations(range(order), 2))
    for mask in range(1 << len(possible_edges)):
        edges = (edge for index, edge in enumerate(possible_edges) if mask >> index & 1)
        yield graph(order, edges)


def independent_set_value(left, right, edges, weights, prime):
    total = 0
    for mask in range(1 << (left + right)):
        chosen = {index for index in range(left + right) if mask >> index & 1}
        if all(u not in chosen or v not in chosen for u, v in edges):
            left_chosen = sum(u < left for u in chosen)
            total += weights[0] ** left_chosen * weights[1] ** (len(chosen) - left_chosen)
    return total % prime


def check_bis(target, prime, *, cycle=None, path=None):
    if cycle is None:
        weights = ((len(target[path[0]]) - 1) % prime, (len(target[path[-1]]) - 1) % prime)
    else:
        weights = (1, 1)
    checks = 0
    for left, right in ((0, 0), (1, 0), (0, 1), (2, 2)):
        possible_edges = tuple(product(range(left), range(left, left + right)))
        for mask in range(1 << len(possible_edges)):
            edges = [edge for i, edge in enumerate(possible_edges) if mask >> i & 1]
            gadget = Gadget(left + right)
            for u in range(left + right):
                if cycle is None:
                    gadget.pin_neighbour(u, path[0] if u < left else path[-1])
                else:
                    gadget.attach_cycle(u, cycle if u < left else cycle[1:] + cycle[:1])
            for u, v in edges:
                gadget.add_path(u, v, 1 if cycle is not None else len(path) - 1)
            source, pins = gadget.input()
            actual = hom_count(source, target, pins) % prime
            expected = independent_set_value(left, right, edges, weights, prime)
            if actual != expected:
                raise ValueError(f"BIS composition {left, right, edges}, p={prime}: {actual} != {expected}")
            checks += 1
    return checks


def double_star(left_leaves, right_leaves):
    offset = 2 + left_leaves
    edges = [(0, 1)]
    edges.extend((0, leaf) for leaf in range(2, offset))
    edges.extend((1, leaf) for leaf in range(offset, offset + right_leaves))
    return graph(offset + right_leaves, edges)


def length_two_arm_spider(arms):
    edges = []
    for vertex in range(1, arms + 1):
        edges.extend(((0, vertex), (vertex, vertex + arms)))
    return graph(2 * arms + 1, edges)


def caterpillar(prime, length):
    edges = list(zip(range(length), range(1, length + 1)))
    leaf = length + 1
    for vertex in range(length + 1):
        leaves = 1 if vertex in (0, length) else prime - 1
        edges.extend((vertex, new_leaf) for new_leaf in range(leaf, leaf + leaves))
        leaf += leaves
    return graph(leaf, edges)


def star_count(source, target, pins, prime):
    """Evaluate directly when every target component is a star."""
    result = 1
    target_components = tuple(induced(target, vs) for vs in components(target))
    for vertices in components(source):
        if len(vertices) == 1:
            vertex = min(vertices)
            result *= int(pins[vertex] in target) if vertex in pins else len(target)
            continue
        root = min(vertices)
        colors = {root: 0}
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in source[u]:
                if v not in colors:
                    colors[v] = 1 - colors[u]
                    queue.append(v)
                if colors[v] == colors[u]:
                    return 0
        total = 0
        for star in target_components:
            if len(star) == 1:
                continue
            center = next(u for u in star if len(star[u]) == len(star) - 1)
            for center_color in (0, 1):
                domains = {u: {center} if colors[u] == center_color else star[center] for u in vertices}
                extensions = 1
                for u in vertices:
                    extensions *= int(pins[u] in domains[u]) if u in pins else len(domains[u])
                total += extensions
        result = (result * total) % prime
    return result % prime


def check_pinned_leaf_deletions(target, prime):
    checks = 0
    for order in range(4):
        for source in labelled_graphs(order):
            for images in product((None, *target), repeat=order):
                pins = {u: image for u, image in enumerate(images) if image is not None}
                actual = trim_pinned_count(source, target, pins, prime)
                expected = hom_count(source, target, pins) % prime
                if actual != expected:
                    raise ValueError(f"pin deletion p={prime}, source={source}, pins={pins}: {actual} != {expected}")
                if all(is_star(induced(target, c)) for c in components(target)):
                    if star_count(source, target, pins, prime) != expected:
                        raise ValueError(f"star formula p={prime}, source={source}, pins={pins}")
                checks += 1
    return checks


def named():
    for label, length, attachments in (
        ("K3", 3, 0), ("C5", 5, 0), ("C6", 6, 0), ("K3 with three leaf twins", 3, 3),
    ):
        cycle = tuple(range(length))
        target = graph(length + attachments, cycle_edges(cycle) + [(0, v) for v in range(length, length + attachments)])
        if not is_square_free(target):
            raise ValueError(f"invalid named square-free graph {label}")
        pair_gadgets = check_cycle(target, cycle)
        checks = sum(check_bis(target, p, cycle=cycle) for p in PRIMES)
        print(f"{label}: {pair_gadgets} cyclic root and adjacent pair tables; {checks} BIS instances")

    for prime in PRIMES:
        for label, target, want_length in (
            ("spider with p arms of length two", length_two_arm_spider(prime), 1),
            ("double star with p+1 leaves on both sides", double_star(prime + 1, prime + 1), 1),
            ("caterpillar with one internal degree-p+1 vertex", caterpillar(prime, 2), 2),
            ("caterpillar with three internal degree-p+1 vertices", caterpillar(prime, 4), 4),
        ):
            tree = trim_target(target, prime)
            path = marked_path(tree, prime)
            if len(path) - 1 != want_length:
                raise ValueError(f"{label}: unexpected path {path}")
            matrix_checks, marked_count = check_tree_path(tree, path, prime)
            bis_checks = check_bis(tree, prime, path=path)
            print(f"p={prime}, {label}: k={want_length}, marked entry={marked_count}, "
                  f"{matrix_checks} entries, {bis_checks} BIS instances")

        # Both source and target component assignments can be independent.
        hard = double_star(prime + 1, prime + 1)
        offset = len(hard)
        hard_forest = graph(offset + 3, [
            *((u, v) for u in hard for v in hard[u] if u < v),
            (offset, offset + 1),
        ])
        star_forest = graph(prime + 5, [
            *((0, leaf) for leaf in range(1, prime + 2)),
            (prime + 2, prime + 3),
        ])
        trimmed_star = trim_target(double_star(prime, prime + 1), prime)
        if not is_star(trimmed_star):
            raise ValueError("double star should trim to a smaller star")
        checks = sum(
            check_pinned_leaf_deletions(target, prime)
            for target in (hard_forest, star_forest, double_star(prime, prime + 1))
        )
        print(f"p={prime}: {checks} pinned forest comparisons, including disconnected cases")


def exhaustive(order):
    if not 1 <= order <= MAX_EXHAUSTIVE_ORDER:
        raise ValueError(f"exhaustive order must be 1 through {MAX_EXHAUSTIVE_ORDER}")
    counts = Counter()
    for target in labelled_graphs(order):
        counts["labelled"] += 1
        if not is_square_free(target):
            continue
        counts["square-free"] += 1
        for cycle in cycles(target):
            counts["cycles"] += 1
            counts["root and pair tables"] += check_cycle(target, cycle)
        for vertices in components(target):
            tree = induced(target, vertices)
            if sum(map(len, tree.values())) != 2 * (len(tree) - 1):
                continue
            for prime in PRIMES:
                terminal = trim_target(tree, prime)
                counts[f"p={prime} tree components"] += 1
                if not is_star(terminal):
                    counts[f"p={prime} terminal nonstars"] += 1
                    entries, _ = check_tree_path(terminal, marked_path(terminal, prime), prime)
                    counts[f"p={prime} walk matrix entries"] += entries
    print(f"order={order}: " + ", ".join(f"{key}={value}" for key, value in sorted(counts.items())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("named", "exhaustive", "corrupt", "kill-probe"))
    parser.add_argument("order", type=int, nargs="?")
    args = parser.parse_args()
    if args.mode == "exhaustive":
        if args.order is None:
            parser.error("exhaustive requires an exact target order")
        exhaustive(args.order)
    elif args.mode == "named":
        named()
    elif args.mode == "corrupt":
        cycle = (0, 1, 2)
        check_cycle(graph(3, cycle_edges(cycle)), cycle, omit_root_pin=True)
    else:
        end = monotonic() + 5
        while monotonic() < end:
            pass


if __name__ == "__main__":
    main()
