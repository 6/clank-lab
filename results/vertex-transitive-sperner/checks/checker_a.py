#!/usr/bin/env python3
"""Checker A: exhaustive check of the certificate for the 16-vertex graph.

Standard library only. It recomputes the graph from its coordinate
definition, enumerates all 65536 vertex subsets by size, and checks the
antichain and the 16 translation automorphisms.
"""
import itertools
import json
import sys


class Rejection(Exception):
    pass


def require(condition, code, detail):
    if not condition:
        raise Rejection(f"{code}: {detail}")


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "json_duplicate_key", key)
        result[key] = value
    return result


def is_int(value):
    return type(value) is int


def masks(value, label):
    require(type(value) is list, "mask_list", label)
    require(all(is_int(m) and 0 <= m < 65536 for m in value), "mask_range", label)
    require(value == sorted(set(value)), "mask_order_or_duplicate", label)
    return value


def check(certificate):
    require(type(certificate) is dict, "schema", "object required")
    require(set(certificate) == {"schema", "vertices", "numbering", "edges",
                                "independent_layers", "antichain", "translations"},
            "schema", "unexpected or missing fields")
    require(certificate["schema"] == "fr13-fixed-v1", "schema", "version")
    require(is_int(certificate["vertices"]) and certificate["vertices"] == 16,
            "vertices", "exactly 16 required")
    require(certificate["numbering"] == "v=2*x+b; x=0..7; b=0..1",
            "numbering", "integer numbering must be 2*x+b")
    vertices = range(16)
    # Direct coordinate definition, including every diagonal (no loops).
    coordinates = [((v // 2) // 4, ((v // 2) // 2) % 2, (v // 2) % 2)
                   for v in vertices]
    adjacency = [[u != v and
                  (u // 2 == v // 2 or
                   sum(p != q for p, q in zip(coordinates[u], coordinates[v])) == 1)
                  for v in vertices] for u in vertices]
    claimed_edges = certificate["edges"]
    require(type(claimed_edges) is list and all(
        type(e) is list and len(e) == 2 and all(is_int(v) for v in e)
        and 0 <= e[0] < e[1] < 16 for e in claimed_edges), "graph_edges", "format")
    expected_edges = [[u, v] for u in vertices for v in vertices
                      if u < v and adjacency[u][v]]
    require(claimed_edges == expected_edges, "graph_edges", "wrong or duplicate edge")

    def independent(chosen):
        return all(not adjacency[u][v] for u, v in itertools.combinations(chosen, 2))

    # Exhaust every cardinality and every subset, without a decomposition,
    # recursion, symmetry assumption, or generator-derived adjacency table.
    claimed_layers = certificate["independent_layers"]
    require(type(claimed_layers) is list and len(claimed_layers) == 17,
            "independent_layer_shape", "layers 0 through 16 required")
    actual_layers = []
    visited = 0
    for rank in range(17):
        claimed = masks(claimed_layers[rank], f"rank {rank}")
        require(all(m.bit_count() == rank for m in claimed), "independent_layer_rank",
                f"rank {rank}")
        actual = []
        for chosen in itertools.combinations(vertices, rank):
            visited += 1
            if independent(chosen):
                actual.append(sum(1 << v for v in chosen))
        actual.sort()
        require(claimed == actual, "independent_layer_cover",
                f"rank {rank}: listing does not equal exhaustive independent sets")
        actual_layers.append(actual)
    require(visited == 65536, "power_set_cover", "not all subsets enumerated")

    antichain = masks(certificate["antichain"], "antichain")
    for mask in antichain:
        require(independent([v for v in vertices if mask & (1 << v)]),
                "antichain_member_not_independent", f"mask {mask}")
    for a, b in itertools.combinations(antichain, 2):
        require(a & b != a and a & b != b, "antichain_comparable", f"{a}, {b}")
    antipodal_pairs = []
    for u, v in itertools.combinations(vertices, 2):
        if ((u // 2) ^ (v // 2)) == 7:
            antipodal_pairs.append((1 << u) | (1 << v))
    require(antichain == sorted(actual_layers[3] + antipodal_pairs),
            "antichain_route", "must be all triples and exactly the antipodal lifts")
    counts = list(map(len, actual_layers))
    require(counts == [1, 16, 64, 64, 32] + [0] * 12, "rank_prediction", str(counts))
    require(len(antichain) == 80 and len(antichain) > max(counts),
            "strict_gap", "antichain must be 80, larger than every layer")

    translations = certificate["translations"]
    require(type(translations) is list and len(translations) == 16,
            "translations", "all 16 translations required")
    seen_parameters = set()
    permutations = []
    ordered_pair_checks = 0
    for index, entry in enumerate(translations):
        require(type(entry) is dict and set(entry) == {"a", "t", "permutation"},
                "translation_schema", str(index))
        a, t, permutation = entry["a"], entry["t"], entry["permutation"]
        require(is_int(a) and 0 <= a < 8 and is_int(t) and 0 <= t < 2,
                "translation_parameters", str(index))
        require((a, t) not in seen_parameters, "translation_duplicate", str(index))
        seen_parameters.add((a, t))
        require(type(permutation) is list and len(permutation) == 16 and
                all(is_int(v) for v in permutation) and sorted(permutation) == list(vertices),
                "permutation", str(index))
        # This precedes the formula comparison so a false automorphism fails
        # for adjacency preservation, rather than merely its parameter label.
        for u, v in itertools.product(vertices, repeat=2):
            ordered_pair_checks += 1
            require(adjacency[u][v] == adjacency[permutation[u]][permutation[v]],
                    "automorphism_adjacency", f"translation {index}, ordered pair ({u},{v})")
        for v in vertices:
            require(permutation[v] == 2 * ((v // 2) ^ a) + ((v % 2) ^ t),
                    "translation_formula", f"translation {index}, vertex {v}")
        permutations.append(permutation)
    require(seen_parameters == set(itertools.product(range(8), range(2))),
            "translation_cover", "missing parameter")
    require(all(any(p[u] == v for p in permutations) for u in vertices for v in vertices),
            "vertex_transitivity", "some ordered pair has no translating permutation")
    return {"status": "PASS", "subsets_visited": visited,
            "layer_counts": counts, "antichain_size": len(antichain),
            "largest_layer": max(counts), "translation_count": len(permutations),
            "ordered_adjacency_checks_including_diagonals": ordered_pair_checks}


def main():
    try:
        require(len(sys.argv) == 2, "usage", "checker_a.py certificate.json")
        with open(sys.argv[1], encoding="utf-8") as stream:
            certificate = json.load(stream, object_pairs_hook=unique_object)
        print(json.dumps(check(certificate), sort_keys=True))
    except (Rejection, ValueError, TypeError, KeyError, IndexError, OSError) as error:
        print(f"REJECT: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
