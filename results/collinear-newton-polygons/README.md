# Newton polygons of sums of products of collinear polynomials

[![Checks](https://github.com/6/clank-lab/actions/workflows/collinear-newton-polygons.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/collinear-newton-polygons.yml)

The [Newton polygon](https://en.wikipedia.org/wiki/Newton_polygon) of a polynomial in two variables is the convex hull of its exponent vectors. In 2013 Pascal Koiran, Natacha Portier, Sébastien Tavenas and Stéphan Thomassé conjectured that a sum of $k$ products of $m$ polynomials with at most $t$ terms each has a Newton polygon with polynomially many edges in $k$, $m$ and $t$, and showed that even a much weaker bound would prove that the [permanent](https://en.wikipedia.org/wiki/Permanent_(mathematics)) is hard for arithmetic circuits in characteristic zero, a central question of algebraic complexity. Their upper bound for $m\ge2$, $O(kt^{2m/3})$, is exponential in $m$, even when every factor is a binomial. Call a factor collinear if its exponents lie on one line (binomials, or any polynomial in a single monomial such as $1+3x^2y-x^6y^3$). We prove that a sum of two products of $m$ collinear polynomials has at most $60m+2$ vertices, over any field and whatever the number of terms, which is optimal up to the constant. A sum of $k$ products whose factors use only two directions has at most $4k$ vertices, which is attained. The work builds on the bounds and examples of Koiran, Portier, Tavenas and Thomassé.

<img src="data/example.svg" width="650" alt="A sum of two products of three binomials over the rationals: cancellation leaves four exponents, and two vertices of the Newton polygon lie inside the hull of the products' exponents.">

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24667721](https://doi.org/10.5281/zenodo.24667721)

Corrections in v2: three errors in the first version are corrected. In the proof of Proposition 4.2 an identity and the inequality drawn from it were false; the proof now makes the right comparison. The bounds without cancellation in Section 1.2 now say that they need $m\ge1$; with no factors there is one vertex. Appendix D described two earlier root-valuation bounds with Newton polygons of expressions that, with negative exponents, can be rational functions; it now states the first for polynomial products and the second as a count of valuations of nonzero zeros. Theorems A, B and C and their checks are unchanged.

## Abstract

The Newton polygon of a polynomial in two variables is the convex hull of the exponent pairs of its nonzero terms. Call a polynomial collinear if these pairs lie on one line, as for binomials. Koiran, Portier, Tavenas and Thomassé conjectured a bound polynomial in $k$, $m$ and $t$ on the number of edges for sums of $k$ products of $m$ polynomials with at most $t$ terms; a much weaker bound for all such sums with large $kmt$ would show, in characteristic zero, that the permanent has no polynomial-size arithmetic circuits. Their bound $O(kt^{2m/3})$, for $m\ge2$, is exponential in $m$ even for binomials. We show that over any field, if two products each have $m$ collinear factors, the Newton polygon of their sum has at most $60m+2$ vertices, whatever the number of terms, and that this linear order is optimal. If every factor lies on a line parallel to one of two fixed directions, a sum of $k$ products has at most $4k$ vertices, and this bound is attained. When the lowest terms of the two products cancel, points inside the hull of their supports can become vertices; the proof locates each one by the first coefficient at which, in a single direction, the two products of normalized factors differ. Lean checks the bounds for the support points exposed by integer weights, that is, where a linear function with integer coefficients is uniquely minimal; a short lemma, proved by hand, shows that these are the vertices.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models (from OpenAI and Anthropic), working under the author's direction.

## Check it

Install [elan](https://github.com/leanprover/elan), then run:

```sh
cd lean
lake exe cache get
lake build
```

The first command downloads Mathlib's compiled library (a few gigabytes); the build then takes a few minutes and about 8 GB of memory. It checks the proofs of the three theorems, their statements in [Challenge.lean](lean/Challenge.lean), which imports only Mathlib, small tests of the definitions, and the axioms each theorem uses. The [Lean notes](lean/README.md) give the formal statements and how they match the paper. The two sharpness examples in the paper are proved by hand.

## Credits

The question is the τ-conjecture for Newton polygons of P. Koiran, N. Portier, S. Tavenas and S. Thomassé ([A τ-conjecture for Newton polygons](https://arxiv.org/abs/1308.2286), Foundations of Computational Mathematics, 2015), whose general bounds (including, in their appendix, the linear bound for $fg+1$ when $f$ and $g$ share a support and, if that support contains $0$, no extremal point of the hull of the rest of the support has its double in the support), open problems and grid examples, the latter arising from a discussion with M. Braverman, are the starting point here; Tavenas's thesis ([Bornes inférieures et supérieures dans les circuits arithmétiques](https://theses.hal.science/tel-01066752), 2014) restates them. P. Koiran, N. Portier and J. M. Rojas ([arXiv:1309.0486v1](https://arxiv.org/abs/1309.0486v1), 2013) and, in concurrent notes, V. Tulsyan ([2026](https://github.com/xennygrimmato/math/blob/914feda8d9c225c3490c8e4be2926d0fbec86568/research/next/ideas-span.md), [correction](https://github.com/xennygrimmato/math/blob/914feda8d9c225c3490c8e4be2926d0fbec86568/research/next/review-sparse.md)) bound root valuations of sums of two products, a related count. W. Aufort's internship report ([Polygones de Newton, Onion Peeling et Problème fg + 1](https://perso.ens-lyon.fr/pascal.koiran/Publis/aufort.pdf), 2017) and Koiran's lecture [The fg + 1 problem for Newton polygons](https://oc.g-scop.grenoble-inp.fr/esperet/calamar/pascal2.pdf) (2025) treat the two-factor case; the lecture credits Karthik C.S. and W. Aufort with a linear bound when both supports are in convex position. P. Hrubeš ([On the distribution of runners on a circle](https://arxiv.org/abs/1906.02511), 2020) showed that Koiran's real τ-conjecture implies the conjecture for real polynomials; with A. Yehudayoff ([Shadows of Newton polytopes](https://doi.org/10.4230/LIPIcs.CCC.2021.9), 2021) he gives the polynomial bound when all coefficients are nonnegative.

The proofs are elementary: lowest terms under a rotating weight, a mark for each oriented direction where the two products of normalized factors first differ, and for two directions a rank argument. Lean checks the bounds for exponents exposed by an integer weight; a short written lemma identifies these with the vertices. The formal proofs use [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4), by their contributors.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCollinearNewtonPolygons2026,
  author       = {Graham, Peter},
  title        = {{Newton polygons of sums of products of collinear polynomials}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/collinear-newton-polygons-v2/results/collinear-newton-polygons}},
  doi          = {10.5281/zenodo.24667721}
}
```
