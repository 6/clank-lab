# Beyond two products: Newton-polygon bounds free of the term count for sums of products with collinear factors

[![Checks](https://github.com/6/clank-lab/actions/workflows/collinear-newton-many-products.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/collinear-newton-many-products.yml)

The author's [earlier paper](https://doi.org/10.5281/zenodo.24660674) bounded the number of vertices of the [Newton polygon](https://en.wikipedia.org/wiki/Newton_polygon) of a sum of $k$ products of collinear polynomials, those whose exponents lie on one line such as $1+3x^2y-x^6y^3$, only for $k=2$ (at most $60m+2$ for $m$ factors) or for factors in two directions; this paper proves a bound for every $k$: a sum of $k$ products of $m$ collinear polynomials has at most $V(k,m)$ vertices, over any field and whatever the degrees, the numbers of terms and the coefficients. The price is an explicit $V(k,m)$ of tower type, far from polynomial, and the method is a shifted Wronskian: the Wronskian method of Koiran, Portier and Tavenas with a shift in place of the derivative. The question is the τ-conjecture for Newton polygons of Pascal Koiran, Natacha Portier, Sébastien Tavenas and Stéphan Thomassé (2013), who asked for a bound polynomial in $k$, $m$ and the number of terms $t$ of each factor, with factors of any support, showed that over a field of characteristic zero even some much weaker bounds of that kind would prove the [permanent](https://en.wikipedia.org/wiki/Permanent_(mathematics)) hard for arithmetic circuits, and proved a bound, $O(kt^{2m/3})$ for $m\ge2$, that grows with $t$.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24671548](https://doi.org/10.5281/zenodo.24671548)

<img src="data/figure.svg" width="520" alt="The expansion 1 + y − xy + xy² above a parallelogram whose corners are labeled with its four terms. A hollow dot marks the x term, which cancels.">

A small sum of two products from the paper. Each remaining term is placed by its powers of x and y, and the outline of these points has four corners. The paper bounds the number of corners for many products.

## Abstract

Suppose each factor's exponents lie on a line. Over every field, the Newton polygon (the convex hull of the exponents of its nonzero terms) of a sum of $k$ products of $m$ such bivariate Laurent polynomials has at most $V(k,m)$ vertices, however many terms the factors have. The author's earlier bounds cover two products, or factors in two fixed directions. For arbitrary factors with at most $t$ terms, Koiran, Portier, Tavenas and Thomassé conjectured a bound polynomial in $k$, $m$ and $t$ and proved one growing with $t$; for such factors, even some bounds superexponential in $m$ would rule out polynomial-size circuits for the permanent. For $k\ge3$ our explicit formula for $V(k,m)$ is at least a tower of height $km$. Koiran, Portier and Tavenas bound the distinct real zeros on an interval of a nontrivial linear combination of analytic functions via successive Wronskians of its summands; we eliminate products one at a time, shifting instead of differentiating. Lean proves a bound in $k$ and $m$ exists for exponent pairs uniquely minimizing an integer linear functional, which a short lemma identifies with the vertices; the formula is proved by hand.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models (from OpenAI and Anthropic), working under the author's direction.

## Check it

Install [elan](https://github.com/leanprover/elan), then run:

```sh
cd lean
lake exe cache get
lake build
```

The first command downloads Mathlib's compiled library (a few gigabytes); the build then takes a few minutes and about 8 GB of memory. It checks the proof of the theorem, its statement in [Challenge.lean](lean/Challenge.lean), which imports only Mathlib, small tests of the definitions, and the axioms the theorem uses. The [Lean notes](lean/README.md) give the formal statement and how it matches the paper. The explicit bound in the paper and the lemma identifying exposed points with vertices are proved by hand.

## Credits

The question is the τ-conjecture for Newton polygons of P. Koiran, N. Portier, S. Tavenas and S. Thomassé ([A τ-conjecture for Newton polygons](https://arxiv.org/abs/1308.2286), Foundations of Computational Mathematics, 2015), whose bounds, grid examples and framework are the starting point; Tavenas's thesis ([Bornes inférieures et supérieures dans les circuits arithmétiques](https://theses.hal.science/tel-01066752), 2014) restates them. This paper extends the author's [Newton polygons of sums of products of collinear polynomials](https://doi.org/10.5281/zenodo.24660674) (2026), whose definitions and vertex lemma it reuses. The proof follows the Wronskian method of P. Koiran, N. Portier and S. Tavenas ([A Wronskian approach to the real τ-conjecture](https://arxiv.org/abs/1205.1015), Journal of Symbolic Computation, 2015), whose antecedent is M. Voorhoeve and A. J. van der Poorten ([Wronskian determinants and the zeros of certain functions](https://doi.org/10.1016/1385-7258(75)90050-5), 1975). The grid examples that show why coefficients are needed arose, as KPTT record, from a discussion with Mark Braverman and were improved by an anonymous referee. P. Koiran, N. Portier and J. M. Rojas ([arXiv:1309.0486v1](https://arxiv.org/abs/1309.0486v1), 2013) and, in concurrent notes, V. Tulsyan ([2026](https://github.com/xennygrimmato/math/blob/914feda8d9c225c3490c8e4be2926d0fbec86568/research/next/ideas-span.md), [correction](https://github.com/xennygrimmato/math/blob/914feda8d9c225c3490c8e4be2926d0fbec86568/research/next/review-sparse.md)) bound root valuations of sums of two products, a related count; Tulsyan's notes also sketch an elimination for any number of products, in that valuation setting. W. Aufort and Karthik C.S. (bounds for $fg+1$ with supports in convex position), P. Hrubeš and A. Yehudayoff, Koiran's 2025 lecture on $fg+1$ and the other works the paper cites are credited there.

The proof uses a shift operator, a two-row Casoratian bracket that removes one product at a time, a Rolle-type step for exposed vertices, and induction on the number of directions. The formal proofs use [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4), by their contributors.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCollinearNewtonManyProducts2026,
  author       = {Graham, Peter},
  title        = {{Beyond two products: Newton-polygon bounds free of the term count for sums of products with collinear factors}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/collinear-newton-many-products-v2/results/collinear-newton-many-products}},
  doi          = {10.5281/zenodo.24671548}
}
```
