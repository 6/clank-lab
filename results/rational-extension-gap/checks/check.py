"""Reconstruct the finite arrays and verify both hull descriptions."""
import json
from fractions import Fraction
from math import lcm

import ppl

from construct import construct
from seed_facets import SEED
from verify_instance import verify


def check_ppl_hull(certificate):
    """Compare PPL's minimal descriptions with the claimed vertices and facets."""
    points = {tuple(row[1:]) for row in certificate["points"]}
    variables = [ppl.Variable(i) for i in range(14)]
    generators = ppl.Generator_System()
    for point in sorted(points):
        scale = lcm(*(x.denominator for x in point))
        numerators = [int(x * scale) for x in point]
        generators.insert(ppl.point(ppl.Linear_Expression(numerators, 0), scale))
    hull = ppl.C_Polyhedron(generators)
    vertices = set()
    for generator in hull.minimized_generators():
        if not generator.is_point():
            raise ValueError("unbounded PPL hull")
        vertices.add(tuple(Fraction(int(generator.coefficient(x)), int(generator.divisor()))
                           for x in variables))
    if hull.affine_dimension() != 14 or vertices != points:
        raise ValueError("PPL vertex set or dimension differs")
    facets = set()
    for inequality in hull.minimized_constraints():
        if not inequality.is_nonstrict_inequality():
            raise ValueError("unexpected PPL constraint")
        facets.add((int(inequality.inhomogeneous_term()),
                    *(int(inequality.coefficient(x)) for x in variables)))
    expected = {tuple(row) for group in ("coordinate", "top", "omitted")
                for row in certificate[group]}
    if facets != expected:
        raise ValueError("PPL facet set differs")
    print(f"PPL agrees on all {len(vertices)} vertices and {len(facets)} facets")


if __name__ == "__main__":
    certificate = construct(SEED, "cddexec_gmp")
    arrays = json.loads(json.dumps(certificate, default=str))
    verify(arrays, "cddexec_gmp")
    check_ppl_hull(certificate)
