# Bruhat intervals that disprove Reading's cd-index conjecture

[![Checks](https://github.com/6/clank-lab/actions/workflows/reading-cd-index-conjecture-7-3.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/reading-cd-index-conjecture-7-3.yml)

[Bruhat order](https://en.wikipedia.org/wiki/Bruhat_order) arranges the elements of a reflection group so that intervals have levels and chains, much like the faces of a [convex polytope](https://en.wikipedia.org/wiki/Convex_polytope). The cd-index packages the counts of chains that pass through specified levels. In 2004 [Nathan Reading](https://doi.org/10.37236/1827) proposed that, for endpoints of given lengths, a certain polytope bounds every coefficient of this index. We use Reading's own realization of the proposed bound as a Bruhat interval to give a counterexample. One coefficient is 28 where the bound is 25. There are counterexamples in every degree at least five.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25132083](https://doi.org/10.5281/zenodo.25132083)

## Abstract

The cd-index encodes the numbers of chains through specified ranks of a Bruhat interval. In 2004 Nathan Reading conjectured that the cd-indices of dual stacked polytopes give coefficientwise upper bounds and showed that Bruhat intervals realize the proposed bounds. For intervals starting at the identity, the bound follows from Reading's Theorem 7.4 together with Karu's later nonnegativity theorem. We give a counterexample with endpoints of lengths four and ten in the universal Coxeter group on three generators. One coefficient is 28, while the corresponding coefficient in Reading's six-generator comparison interval is 25. In every degree n ≥ 5 (intervals of rank n + 1), we give a family for which the excess grows quadratically with the length of the lower endpoint. For the degree-five example, Lean checks the rank sizes of both intervals and the identity expressing the coefficient through their two highest proper ranks.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean with [elan](https://github.com/leanprover/elan). A network connection is needed the first time to fetch the toolchain and dependencies. Allow several minutes after the download and about 8 GB of memory for a clean build.

```sh
cd lean
lake exe cache get
lake build
```

The build checks both rank vectors and the degree-five coefficient identity. [Lean details](lean/README.md) explain how these checks match the paper.

## Credits

Nathan Reading posed the conjecture and realized the proposed dual stacked polytope bound by a second Bruhat interval. That realization gives us two intervals to compare directly. Reading's reduction for the case where the lower endpoint is the identity, together with Kalle Karu's nonnegativity theorem for Gorenstein* posets, establishes that case. Margaret Bayer restated the full conjecture in the cd-index survey, and Victor Reiner included it in a list of long-standing questions.

The argument uses the cd-index expansion of Margaret Bayer and Andrew Klapper and the Bruhat subword criterion as presented by Anders Björner and Francesco Brenti. Louis Billera and Francesco Brenti identified the ordinary cd-index as the top-degree part of the complete cd-index. Richard Ehrenborg and Margaret Readdy gave a proof using balanced graphs, and Saúl Blanco studied the complete cd-index for universal Coxeter groups. Lean 4 and Mathlib provide the proof infrastructure and the Coxeter-system definitions for checking the example. [Further credits](checks/README.md) give precise references.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamReadingCdIndexConjecture732026,
  author = {Graham, Peter},
  title = {{Bruhat intervals that disprove Reading's cd-index conjecture}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/reading-cd-index-conjecture-7-3-v1/results/reading-cd-index-conjecture-7-3}},
  doi          = {10.5281/zenodo.25132083}
}
```
