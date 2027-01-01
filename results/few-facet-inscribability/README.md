# Projective inscribability of [polytopes](https://mathworld.wolfram.com/Polytope.html) with few facets

[![Checks](https://github.com/6/clank-lab/actions/workflows/few-facet-inscribability.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/few-facet-inscribability.yml)

In 1967 Branko Grünbaum conjectured that every shape of polytope with at most three more facets than dimensions could be drawn with all its corners on a sphere. A proof shows that this works for every drawing of such a polytope. A single projective transformation moves all its corners onto the sphere while preserving straight lines and the way the faces meet. Turning the picture inside out by polarity gives the same facet-count rule for corners and a sphere touching every facet. [Grünbaum, §13.5](https://doi.org/10.1007/978-1-4613-0019-9_13) · [Doolittle, Labbé, Lange, Sinn, Spreer and Ziegler](https://doi.org/10.1112/mtk.12051)

<img src="data/figure.svg" width="620" alt="A lopsided box on the left, an arrow, and on the right a similar box with its eight corners on a sphere.">

A six-faced solid whose corners do not all lie on a sphere, and the same solid after one projective transformation. Straight edges and flat faces are kept, and all eight corners now lie on a sphere.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24759709](https://doi.org/10.5281/zenodo.24759709)

## Abstract

We prove Branko Grünbaum's 1967 conjecture that every combinatorial type of $d$-polytope with at most $d+3$ facets has a representative with all its vertices on a sphere. In fact, a projective transformation preserving the face incidences takes every realization of such a type to an inscribed polytope. Dually, every realization with at most $d+3$ vertices can be carried to one whose facets all touch an interior ball. An earlier unreviewed post by himbodhisattva claims this for one realization of each cyclic polytope with $d+3$ vertices, the case left open by Doolittle, Labbé, Lange, Sinn, Spreer and Ziegler. We build on its distance-matrix construction. In the main case we represent points of the polytope by pairs of probability distributions on a line with the same mean. Distances between their positions give a quadratic function that vanishes at the vertices. A correction for coincident positions makes its zero set an ellipsoid through those vertices. Lean checks the one-dimensional distance identity and its bound on the quadratic form. Exact rational computations check examples of the written geometric proof.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Python and a virtual environment, run the exact certificate checkers from this folder. Allow about a minute after installing the dependencies. [Commands and expected output](checks/README.md)

```sh
python3 -m pip install -r checks/requirements.txt
sh checks/verify.sh
```

With Elan installed, the following checks the distance identity, inertia bound and repeated-site example. Allow several minutes for the initial download. [Formal statements](lean/README.md)

```sh
cd lean
lake exe cache get
lake build
```

## Credits

Branko Grünbaum posed the conjecture in 1967. Steiner asked the older three-dimensional question, and Rivin characterized the inscribable polyhedra in that dimension. Doolittle, Labbé, Lange, Sinn, Spreer and Ziegler used a quadric to settle the four-dimensional cyclic case and proposed using Gale duality for the general cyclic question. An earlier unreviewed post by himbodhisattva, written primarily by GPT-5.6-sol, claims the cyclic case in every dimension at least two using equally spaced points. Our proof builds on its distance matrix and correction, extending the construction to arbitrary realizations and coincident positions. [Grünbaum](https://doi.org/10.1007/978-1-4613-0019-9_13) · [Cyclic obstructions](https://doi.org/10.1112/mtk.12051) · [Earlier cyclic construction](https://himbodhisattva.com/blog/circumscribed-cyclic-polytopes/)

Panina showed that every simple type at the facet bound occurs as a face of the polar of a suitable cyclic polytope. Together with the earlier cyclic claim, this would give one circumscribed representative of each simplicial type at the dual vertex bound. Gonska and Ziegler characterized inscribable stacked polytopes, Chen and Padrol proved cyclic obstructions, and Padrol and Ziegler surveyed the field. Firsching tested simplicial types and identified the three-dimensional counterexample with seven facets. The distance calculation is related to the energy identity of Székely and Rizzo. [Further credits](checks/README.md)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamFewFacetInscribability2026,
  author       = {Graham, Peter},
  title        = {{Projective inscribability of polytopes with few facets}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/few-facet-inscribability-v1/results/few-facet-inscribability}},
  doi          = {10.5281/zenodo.24759709}
}
```
