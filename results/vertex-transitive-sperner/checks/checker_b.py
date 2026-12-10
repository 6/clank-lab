#!/usr/bin/env python3
"""Checker B: an independently written exact checker of the same certificate.

Standard library only. Written from the statement and the certificate
format without reading checker A. It visits every integer mask in
[0, 2^16) once and recomputes every independent set from the definition.
"""

import json
import sys
from pathlib import Path


class Rejected(Exception):
    """A certificate fails a named obligation."""

    def __init__(self, reason, detail):
        super().__init__(detail)
        self.reason = reason


def require(condition, reason, detail):
    if not condition:
        raise Rejected(reason, detail)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "JSON_DUPLICATE_KEY", "repeated object key")
        result[key] = value
    return result


def invalid_constant(_value):
    raise Rejected("JSON_SYNTAX", "nonfinite number is not JSON")


def integer(value, lower, upper, location):
    require(type(value) is int, "SCHEMA_INTEGER", location)
    require(lower <= value <= upper, "SCHEMA_RANGE", location)


def array(value, location, length=None):
    require(type(value) is list, "SCHEMA_ARRAY", location)
    if length is not None:
        require(len(value) == length, "SCHEMA_LENGTH", location)


def object_fields(value, fields, location):
    require(type(value) is dict, "SCHEMA_OBJECT", location)
    require(set(value) == set(fields), "SCHEMA_FIELDS", location)


def masks(value, location):
    array(value, location)
    for mask in value:
        integer(mask, 0, 65535, location)
    require(all(a < b for a, b in zip(value, value[1:])),
            "SCHEMA_SORTED_UNIQUE", location)


def adjacent(u, v):
    # Compare three coordinate bits explicitly; diagonals are always false.
    x, y = u // 2, v // 2
    distance = sum(((x >> bit) & 1) != ((y >> bit) & 1)
                   for bit in range(3))
    return u != v and (x == y or distance == 1)


def members(mask):
    return [vertex for vertex in range(16) if (mask >> vertex) & 1]


def independent(vertices):
    # Definition only: every distinct pair must be nonadjacent.
    return all(not adjacent(u, v)
               for i, u in enumerate(vertices) for v in vertices[i + 1:])


def check(document):
    object_fields(document, ("schema", "vertices", "numbering", "edges",
                             "independent_layers", "antichain", "translations"),
                  "certificate")
    require(document["schema"] == "fr13-fixed-v1", "SCHEMA_VERSION", "schema")
    integer(document["vertices"], 16, 16, "vertices")
    require(document["numbering"] == "v=2*x+b; x=0..7; b=0..1",
            "NUMBERING", "numbering")

    edges = document["edges"]
    array(edges, "edges")
    for edge in edges:
        array(edge, "edge", 2)
        for vertex in edge:
            integer(vertex, 0, 15, "edge endpoint")
        require(edge[0] < edge[1], "EDGE_ORDER", "edge endpoints")
    require(all(a < b for a, b in zip(edges, edges[1:])),
            "SCHEMA_SORTED_UNIQUE", "edges")
    expected_edges = [[u, v] for u in range(16) for v in range(u + 1, 16)
                      if adjacent(u, v)]
    require(edges == expected_edges, "GRAPH_ADJACENCY", "full edge list")

    layers = document["independent_layers"]
    array(layers, "independent_layers", 17)
    for rank, layer in enumerate(layers):
        masks(layer, "independent layer " + str(rank))

    # Visit every integer in [0, 2^16) exactly once. Each is the unique bit
    # encoding of a subset, including zero and the full set. No quotient,
    # lift classification, recurrence, decomposition, or supplied counts.
    computed_layers = [[] for _rank in range(17)]
    expected_antichain = []
    visited = 0
    for mask in range(65536):
        vertices = members(mask)
        is_independent = independent(vertices)
        visited += 1
        if is_independent:
            rank = len(vertices)
            computed_layers[rank].append(mask)
            if rank == 3 or (rank == 2 and
                             ((vertices[0] // 2) ^ (vertices[1] // 2)) == 7):
                expected_antichain.append(mask)
    for rank in range(17):
        require(layers[rank] == computed_layers[rank],
                "INDEPENDENT_LAYER_COVER", "rank " + str(rank))
    counts = [len(layer) for layer in computed_layers]
    require(counts == [1, 16, 64, 64, 32] + [0] * 12,
            "LAYER_COUNTS", "computed counts differ from the stated counts")

    antichain = document["antichain"]
    masks(antichain, "antichain")
    # Semantic independence comes before family size/formula; mask 3 must
    # fail here even though inserting it also changes the family length.
    for mask in antichain:
        require(independent(members(mask)), "ANTICHAIN_MEMBER_NOT_INDEPENDENT",
                "mask " + str(mask))
    inclusion_checks = 0
    for i, left in enumerate(antichain):
        for right in antichain[i + 1:]:
            require((left & right) != left and (left & right) != right,
                    "ANTICHAIN_COMPARABLE", "distinct members comparable")
            inclusion_checks += 1
    require(antichain == expected_antichain, "ANTICHAIN_DEFINITION",
            "expected all independent triples and specified antipodal pairs")
    require(len(antichain) == 80, "ANTICHAIN_SIZE", "expected 80 members")
    require(all(len(antichain) > count for count in counts),
            "STRICT_LAYER_GAP", "antichain must exceed every rank")

    translations = document["translations"]
    array(translations, "translations", 16)
    # Validate permutation shapes, then adjacency for ALL permutations,
    # before checking any parameter label or exact translation formula.
    for translation in translations:
        object_fields(translation, ("a", "t", "permutation"), "translation")
        permutation = translation["permutation"]
        array(permutation, "permutation", 16)
        for vertex in permutation:
            integer(vertex, 0, 15, "permutation image")
        require(set(permutation) == set(range(16)), "PERMUTATION_BIJECTION",
                "repeated or missing permutation image")

    adjacency_checks = 0
    diagonal_checks = 0
    for index, translation in enumerate(translations):
        permutation = translation["permutation"]
        for u in range(16):
            for v in range(16):
                require(adjacent(u, v) == adjacent(permutation[u], permutation[v]),
                        "ADJACENCY_PRESERVATION",
                        "permutation {} ordered pair ({},{})".format(index, u, v))
                adjacency_checks += 1
                diagonal_checks += int(u == v)

    parameter_pairs = set()
    for translation in translations:
        a, t = translation["a"], translation["t"]
        integer(a, 0, 7, "translation a")
        integer(t, 0, 1, "translation t")
        require((a, t) not in parameter_pairs, "TRANSLATION_DUPLICATE_LABEL",
                "repeated (a,t)")
        parameter_pairs.add((a, t))
        for x in range(8):
            for b in range(2):
                require(translation["permutation"][2 * x + b] ==
                        2 * (x ^ a) + (b ^ t), "TRANSLATION_FORMULA",
                        "incorrect image for (a,t)")
    require(parameter_pairs == {(a, t) for a in range(8) for t in range(2)},
            "TRANSLATION_LABEL_COVER", "all sixteen parameter pairs required")
    transitivity_checks = 0
    for u in range(16):
        for v in range(16):
            require(any(item["permutation"][u] == v for item in translations),
                    "VERTEX_TRANSITIVITY", "no listed permutation maps u to v")
            transitivity_checks += 1

    return {"status": "PASS", "checker": "fr13-independent-v1",
            "schema": document["schema"], "vertices": 16,
            "subsets_checked": visited, "layer_counts": counts,
            "antichain_size": len(antichain), "largest_layer": max(counts),
            "strict_gap": len(antichain) - max(counts),
            "antichain_pair_checks": inclusion_checks,
            "adjacency_ordered_pair_checks": adjacency_checks,
            "adjacency_diagonal_checks": diagonal_checks,
            "transitivity_ordered_pair_checks": transitivity_checks}


def main():
    if len(sys.argv) != 2:
        print("usage: checker_b.py CERTIFICATE.json", file=sys.stderr)
        return 2
    try:
        raw = Path(sys.argv[1]).read_text(encoding="utf-8")
        document = json.loads(raw, object_pairs_hook=unique_object,
                              parse_constant=invalid_constant)
        result = check(document)
    except Rejected as error:
        print(json.dumps({"status": "REJECT", "reason": error.reason,
                          "detail": str(error)}, sort_keys=True), file=sys.stderr)
        return 1
    except (OSError, UnicodeError, ValueError, RecursionError) as error:
        print(json.dumps({"status": "REJECT", "reason": "JSON_OR_INPUT",
                          "detail": type(error).__name__}, sort_keys=True),
              file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
