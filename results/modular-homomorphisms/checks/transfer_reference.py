#!/usr/bin/env python3
"""Finite reference implementation of prime-power homomorphism transfer."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, gcd, isqrt


@dataclass(frozen=True)
class Structure:
    size: int
    arities: tuple
    relations: tuple

    def __post_init__(self):
        if self.size < 0 or len(self.arities) != len(self.relations):
            raise ValueError("bad domain size or signature")
        for arity, relation in zip(self.arities, self.relations):
            if arity < 1 or any(len(row) != arity for row in relation):
                raise ValueError("bad relation arity")
            if any(not 0 <= vertex < self.size for row in relation for vertex in row):
                raise ValueError("relation vertex outside the domain")

    @property
    def vertices(self):
        return range(self.size)

    @property
    def weight(self):
        return self.size, sum(map(len, self.relations))


def structure(size, arities, *relations):
    return Structure(size, tuple(arities), tuple(frozenset(rows) for rows in relations))


def graph(size, edges):
    return structure(size, (2,), [pair for u, v in edges for pair in ((u, v), (v, u))])


def induced(source, vertices):
    position = {v: i for i, v in enumerate(vertices)}
    return structure(len(position), source.arities, *(
        [tuple(position[v] for v in row) for row in relation if all(v in position for v in row)]
        for relation in source.relations
    ))


def is_homomorphism(source, target, mapping):
    return all(tuple(mapping[v] for v in row) in allowed
               for relation, allowed in zip(source.relations, target.relations)
               for row in relation)


def signature_check(source, target):
    if source.arities != target.arities:
        raise ValueError("source and target signatures differ")


def pin_map(source, target, pins):
    """Translate a finite list of pins into a map, using None for a conflict."""
    values = {}
    for vertex, value in pins:
        if not 0 <= vertex < source.size or not 0 <= value < target.size:
            raise ValueError("pin outside its source or target domain")
        if vertex in values and values[vertex] != value:
            return None
        values[vertex] = value
    return values


def brute_count(source, target, pins=()):
    """Independent whole-map enumeration for small validation inputs."""
    signature_check(source, target)
    pins = tuple(pins)
    if any(not (0 <= v < source.size and 0 <= x < target.size) for v, x in pins):
        raise ValueError("pin outside its source or target domain")
    return sum(all(mapping[v] == x for v, x in pins) and
               is_homomorphism(source, target, mapping)
               for mapping in product(target.vertices, repeat=source.size))


@cache
def canonical(source):
    """Canonical labelled representative and automorphism-group order."""
    encodings = Counter(
        tuple(tuple(sorted(tuple(renaming[v] for v in row) for row in relation))
              for relation in source.relations)
        for renaming in permutations(source.vertices)
    )
    least = min(encodings)
    return structure(source.size, source.arities, *least), encodings[least]


def normalize(target, modulus):
    """Push the divisible part of each coefficient to labelled deletions."""
    coefficients = Counter({canonical(target)[0]: 1})
    survivors = []
    for size in range(target.size, -1, -1):
        for template, coefficient in list(coefficients.items()):
            if template.size != size:
                continue
            _, aut = canonical(template)
            step = modulus // gcd(modulus, aut)
            retained = coefficient % step
            removed = (coefficient - retained) % modulus
            if retained:
                survivors.append((template, retained, aut))
            if removed:
                for smaller_size in range(size):
                    sign = (-1) ** (size - smaller_size + 1)
                    for vertices in combinations(template.vertices, smaller_size):
                        subtemplate, _ = canonical(induced(template, vertices))
                        coefficients[subtemplate] += sign * removed
    return tuple(sorted(survivors, key=lambda term: (-term[0].weight[0], -term[0].weight[1],
        tuple(tuple(sorted(relation)) for relation in term[0].relations))))


class Measurements:
    """Count every logical oracle call and all invocations of the test evaluator."""

    def __init__(self):
        self.calls = Counter()
        self.evaluations = Counter()
        self.digits = Counter()

    def observe(self, counter, kind, source, target=None, pins=()):
        shape = (kind, source.size, sum(map(len, source.relations)),
                 len(pins), None if target is None else target.weight)
        counter[shape] += 1
        return shape


class TestOracle:
    """Exact finite model of the oracle interface, with answer memoization."""

    def __init__(self, modulus, measurements, kind):
        self.modulus = modulus
        self.measurements = measurements
        self.kind = kind
        self.answers = {}

    def __call__(self, source, target, pins=()):
        pins = tuple(sorted(pins))
        shape = self.measurements.observe(self.measurements.calls, self.kind, source, target, pins)
        key = source, target, pins
        if key not in self.answers:
            self.measurements.evaluations[shape] += 1
            self.answers[key] = self.evaluate(source, target, pins)
        return self.answers[key]

    def evaluate(self, source, target, pins):
        """Backtrack with relation projection to evaluate a finite test query."""
        signature_check(source, target)
        fixed = pin_map(source, target, pins)
        if fixed is None:
            return 0
        constraints = []
        occurrences = Counter()
        for relation, allowed in zip(source.relations, target.relations):
            for row in relation:
                vertices = tuple(dict.fromkeys(row))
                occurrences.update(vertices)
                witnesses = set()
                for values in allowed:
                    assignment = dict(zip(row, values))
                    if any(assignment[v] != x for v, x in zip(row, values)):
                        continue
                    if any(v in fixed and fixed[v] != assignment[v] for v in vertices):
                        continue
                    witnesses.add(tuple(assignment[v] for v in vertices if v not in fixed))
                if not witnesses:
                    return 0
                live = tuple(v for v in vertices if v not in fixed)
                if live:
                    constraints.append((live, witnesses))
        variables = sorted((v for v in source.vertices if v not in fixed and occurrences[v]),
                           key=lambda v: (-occurrences[v], v))
        positions = {v: i for i, v in enumerate(variables)}
        by_level = defaultdict(list)
        for vertices, witnesses in constraints:
            order = sorted(range(len(vertices)), key=lambda i: positions[vertices[i]])
            levels = tuple(positions[vertices[i]] for i in order)
            for depth in range(1, len(levels) + 1):
                prefix = levels[:depth]
                allowed = {tuple(witness[i] for i in order[:depth]) for witness in witnesses}
                by_level[prefix[-1]].append((prefix, allowed))
        mapping = [None] * len(variables)

        def visit(level):
            if level == len(variables):
                return 1
            count = 0
            for value in target.vertices:
                mapping[level] = value
                if all(tuple(mapping[i] for i in indices) in allowed
                       for indices, allowed in by_level[level]):
                    count += visit(level + 1)
            return count % self.modulus

        isolated = source.size - len(fixed) - len(variables)
        return visit(0) * pow(target.size, isolated, self.modulus) % self.modulus


def quotient(source, labels):
    """Keep all blocks, including blocks of isolated vertices."""
    numbering = {}
    mapping = tuple(numbering.setdefault(label, len(numbering)) for label in labels)
    collapsed = structure(len(numbering), source.arities, *(
        [tuple(mapping[v] for v in row) for row in relation]
        for relation in source.relations
    ))
    return collapsed, mapping


def disjoint_copies(source, count):
    return structure(source.size * count, source.arities, *(
        [tuple(v + i * source.size for v in row) for i in range(count) for row in relation]
        for relation in source.relations
    ))


def union(left, right):
    signature_check(left, right)
    return structure(left.size + right.size, left.arities, *(
        lrel | {tuple(left.size + v for v in row) for row in rrel}
        for lrel, rrel in zip(left.relations, right.relations)
    ))


def consistent_pins(labels, pins):
    fixed = {}
    for v, x in pins:
        representative = labels[v]
        if representative in fixed and fixed[representative] != x:
            return None
        fixed[representative] = x
    return fixed


def increasing_count(source, target, fixed, width, prime, oracle):
    """Mod-prime number of strictly lexicographically increasing width-tuples."""
    if width == 1:
        return oracle(source, target, tuple(fixed.items())) % prime
    if not source.size or not target.size:
        return 0
    expanded = disjoint_copies(source, width)
    inherited = tuple((i * source.size + v, value) for i in range(width)
                      for v, value in fixed.items())
    pairs = tuple(combinations(target.vertices, 2))
    witnesses = tuple((v, lower, upper) for v in source.vertices if v not in fixed
                      for lower, upper in pairs)

    def visit(boundary, labels, pins):
        if boundary == width - 1:
            query, mapping = quotient(expanded, labels)
            query_pins = tuple((mapping[v], x) for v, x in pins.items())
            return oracle(query, target, query_pins)
        count = 0
        left = boundary * source.size
        right = left + source.size
        for coordinate, low, high in witnesses:
            merged = labels.copy()
            for v in range(coordinate):
                # The next copy has not been identified with any earlier copy.
                merged[right + v] = merged[left + v]
            updated = consistent_pins(merged, (*pins.items(),
                                                      (left + coordinate, low),
                                                      (right + coordinate, high)))
            if updated is not None:
                count += visit(boundary + 1, merged, updated)
        return count % prime

    return visit(0, list(expanded.vertices), dict(inherited))


def connected_components(source):
    """Components of the graph linking entries of each relation tuple."""
    adjacency = [set() for _ in source.vertices]
    for relation in source.relations:
        for row in relation:
            for vertex in row[1:]:
                adjacency[row[0]].add(vertex)
                adjacency[vertex].add(row[0])
    remaining = set(source.vertices)
    while remaining:
        start = min(remaining)
        remaining.remove(start)
        component = [start]
        for vertex in component:
            unseen = adjacency[vertex] & remaining
            component.extend(unseen)
            remaining.difference_update(unseen)
        yield tuple(sorted(component))


def lift(source, target, pins, prime, exponent, oracle, measurements, factor=True):
    """Recover each base-prime digit through the pinned prime oracle."""
    signature_check(source, target)
    if exponent < 0:
        raise ValueError("negative exponent")
    fixed = pin_map(source, target, pins)
    if exponent == 0 or fixed is None:
        return 0
    if factor:
        components = tuple(connected_components(source))
        if len(components) > 1:
            answer = 1
            modulus = prime ** exponent
            for vertices in components:
                subpins = tuple((i, fixed[v]) for i, v in enumerate(vertices) if v in fixed)
                answer *= lift(induced(source, vertices), target, subpins, prime, exponent,
                               oracle, measurements, factor=False)
                answer %= modulus
            return answer
    answer = 0
    for digit in range(exponent):
        width = prime ** digit
        measurements.digits[target.weight, source.weight, digit] += 1
        answer += width * increasing_count(source, target, fixed, width, prime, oracle)
    return answer


def partitions(size):
    """Each partition once, as a restricted-growth string and its Möbius weight."""
    def grow(labels, sizes):
        if len(labels) == size:
            weight = 1
            for block_size in sizes:
                weight *= (-1) ** (block_size - 1) * factorial(block_size - 1)
            yield tuple(labels), weight
            return
        for block in range(len(sizes)):
            updated = sizes.copy()
            updated[block] += 1
            yield from grow((*labels, block), updated)
        yield from grow((*labels, len(sizes)), [*sizes, 1])

    yield from grow((), [])


@dataclass(frozen=True)
class AnchoredInput:
    source: Structure
    anchor_labels: tuple


def anchor_input(source, template, pins):
    joined = union(source, template)
    labels = list(joined.vertices)
    for vertex, value in pins.items():
        labels[vertex] = source.size + value
    collapsed, mapping = quotient(joined, labels)
    return AnchoredInput(collapsed, mapping[source.size:])


def injective_functional(anchored, oracle, modulus):
    """Evaluate the unpinned oracle on partition quotients of the anchor."""
    answer = 0
    for partition, weight in partitions(len(anchored.anchor_labels)):
        labels = list(anchored.source.vertices)
        # Reserve a separate label space for the partition blocks.
        for site, block in zip(anchored.anchor_labels, partition):
            labels[site] = anchored.source.size + block
        query, _ = quotient(anchored.source, labels)
        answer += weight * oracle(query)
    return answer % modulus


def valuation(number, prime):
    if number == 0:
        raise ValueError("zero has no finite valuation")
    exponent = 0
    while number % prime == 0:
        number //= prime
        exponent += 1
    return exponent


def prime_check(prime, exponent):
    if (exponent < 1 or prime < 2 or
            any(prime % divisor == 0 for divisor in range(2, 1 + isqrt(prime)))):
        raise ValueError("modulus must be a positive power of a prime")


class Transfer:
    """The two directions, with callable oracles only at their external boundary."""

    def __init__(self, target, prime, exponent, measurements):
        prime_check(prime, exponent)
        self.target = target
        self.prime = prime
        self.exponent = exponent
        self.modulus = prime ** exponent
        self.survivors = normalize(target, self.modulus)
        self.measurements = measurements
        self.embeddings = {}

    def forward(self, source, pinned_prime_oracle, factor=True):
        signature_check(source, self.target)
        total = 0
        for template, coefficient, _ in self.survivors:
            digits = self.exponent - valuation(coefficient, self.prime)
            count = lift(source, template, (), self.prime, digits, pinned_prime_oracle,
                         self.measurements, factor)
            total += coefficient * count
        return total % self.modulus

    def recovery(self, unpinned_power_oracle):
        """Build survivor oracles top-down; the only backend counts into H."""
        @cache
        def recovered(index, source, pins):
            template, coefficient, aut = self.survivors[index]
            signature_check(source, template)
            fixed = pin_map(source, template, pins)
            if fixed is None:
                return 0
            anchored = anchor_input(source, template, fixed)
            diagonal = coefficient * aut
            diagonal_valuation = valuation(diagonal, self.prime)
            scale = self.prime ** diagonal_valuation
            # Only the residue through this digit is needed for the division.
            modulus = scale * self.prime
            residual = injective_functional(anchored, unpinned_power_oracle, modulus)
            for larger_index in range(index):
                larger, larger_coefficient, _ = self.survivors[larger_index]
                digits = diagonal_valuation + 1 - valuation(larger_coefficient, self.prime)
                if digits <= 0:
                    continue
                key = template, larger
                if key not in self.embeddings:
                    self.embeddings[key] = tuple(
                        image for image in permutations(larger.vertices, template.size)
                        if is_homomorphism(template, larger, image)
                    )
                # An injective anchor has a unique image tuple. Group such
                # embeddings by the pins they induce on the original source.
                induced_pins = Counter(tuple(sorted((v, image[x]) for v, x in fixed.items()))
                                       for image in self.embeddings[key])
                for new_pins, multiplicity in induced_pins.items():
                    needed = digits - valuation(multiplicity, self.prime)
                    if needed <= 0:
                        continue
                    def oracle_for_larger(query, target, pins):
                        return pullback(larger_index, query, target, pins, nested=True)
                    count = lift(source, larger, new_pins, self.prime, needed,
                                 oracle_for_larger, self.measurements)
                    residual -= larger_coefficient * multiplicity * count
            residual %= modulus
            if residual % scale:
                raise ArithmeticError("anchored residual is not divisible by its diagonal scale")
            return (residual // scale * pow(diagonal // scale, -1, self.prime)) % self.prime

        def pullback(index, source, target, pins=(), *, nested=False):
            if target != self.survivors[index][0]:
                raise ValueError("target is not the requested survivor")
            pins = tuple(sorted(pins))
            kind = "recursive-prime" if nested else "recovered-prime"
            shape = self.measurements.observe(self.measurements.calls, kind, source, target, pins)
            before = recovered.cache_info().misses
            answer = recovered(index, source, pins)
            if recovered.cache_info().misses > before:
                self.measurements.evaluations[shape] += 1
            return answer

        return pullback
