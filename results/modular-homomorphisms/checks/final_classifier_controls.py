"""Check the full survivor list and graph decision on the referee's fixed examples."""
from check_gadgets import components, graph as adjacency, induced, is_star, trim_target
from transfer_reference import canonical, graph, normalize


def easy(target, prime):
    neighbors = adjacency(target.size, target.relations[0])
    for vertices in components(neighbors):
        component = induced(neighbors, vertices)
        edge_count = sum(map(len, component.values())) // 2
        if edge_count >= len(vertices):
            return False
        terminal = trim_target(component, prime)
        if any(not is_star(induced(terminal, group)) for group in components(terminal)):
            return False
    return True


def check(name, host, prime, exponent, expected, easy_bit):
    modulus = prime**exponent
    survivors = normalize(host, modulus)
    got = {target: (coefficient, automorphisms) for target, coefficient, automorphisms in survivors}
    want = {canonical(target)[0]: (coefficient, automorphisms)
            for target, coefficient, automorphisms in expected}
    if got != want or len(survivors) != len(want):
        raise ValueError(f"{name} mod {modulus}: different survivors, coefficients or automorphisms")
    bit = all(easy(target, prime) for target in got)
    if bit != easy_bit:
        raise ValueError(f"{name} mod {modulus}: easy bit {bit}, expected {easy_bit}")
    print(f"{name} mod {modulus}: {len(survivors)} survivors, easy={bit}")


def main():
    empty = graph(0, [])
    vertex = graph(1, [])
    edge = graph(2, [(0, 1)])
    star = graph(3, [(0, 1), (0, 2)])
    claw = graph(4, [(0, 1), (0, 2), (0, 3)])
    triangle = graph(3, [(0, 1), (1, 2), (2, 0)])
    path = graph(4, [(0, 1), (1, 2), (2, 3)])
    double = graph(6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)])

    check("empty", empty, 3, 0, [], True)
    check("empty", empty, 3, 2, [(empty, 1, 1)], True)
    check("star", star, 2, 0, [], True)
    check("star", star, 2, 1, [(vertex, 1, 1)], True)
    check("star", star, 3, 1, [(star, 1, 2)], True)
    check("triangle", triangle, 3, 1, [(empty, 1, 1)], True)
    check("triangle", triangle, 3, 2, [(triangle, 1, 6)], False)
    check("P4", path, 2, 1, [(empty, 1, 1)], True)
    check("P4", path, 2, 2, [(path, 1, 2)], False)
    check("double star", double, 2, 1, [(empty, 1, 1)], True)
    check("double star", double, 2, 2, [(edge, 1, 2)], True)
    check("double star", double, 2, 3, [(claw, 2, 6), (edge, 3, 2), (empty, 4, 1)], True)
    check("double star", double, 2, 4, [(double, 1, 8)], True)
    check("double star", double, 3, 1, [(double, 1, 8)], False)
    check("double star", double, 3, 2, [(double, 1, 8)], False)


if __name__ == "__main__":
    main()
