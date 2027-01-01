# A rational polytope whose rational extension complexity exceeds its real extension complexity

[![Checks](https://github.com/6/clank-lab/actions/workflows/rational-extension-gap.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/rational-extension-gap.yml)

A [polytope](https://en.wikipedia.org/wiki/Convex_polytope) is a shape with flat faces. One way to describe it is to give inequalities for a shape in a higher dimension and then project away the extra coordinates. In 2014, Oelze, Vandaele and Weltge asked whether rational coefficients always suffice for the shortest description of a rational polytope. We construct one that needs 1,687 inequalities with rational coefficients but only 1,686 when irrational coefficients are allowed. The difference can be any positive whole number. The question for polytopes whose vertices have only zeros and ones as coordinates remains open. The construction uses the matrix of Chistikov, Kiefer, Marušić, Shirmohammadi and Worrell and Liu’s facet wedges.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24982251](https://doi.org/10.5281/zenodo.24982251)

## Abstract

Oelze, Vandaele and Weltge asked whether every rational polytope has a minimum-size extended formulation with rational coefficients. The answer is no. We construct a bounded rational polytope of dimension 847 that needs 1,686 inequalities over the reals and 1,687 over the rationals. The question for 0/1-polytopes remains open. Chistikov, Kiefer, Marušić, Shirmohammadi and Worrell proved that a particular rational matrix has real nonnegative rank five and rational nonnegative rank six. Liu proved that, over the reals, the extension complexity after wedging over omitted facets equals the nonnegative rank of the selected facet rows plus two per omitted facet. We prove this formula over the rationals and construct a polytope that realizes the nonnegative rank of any rational nonnegative matrix up to an explicit constant common to both fields. This gives every positive integer as an additive gap. Lean checks the example’s matrix ranks assuming the published matrix theorem and finite incidence hypotheses verified by exact rational computation.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Lean installed through elan, Python 3.10 or later and the GMP version of cddlib’s command-line tools, run these commands from the result directory. The hull checks take seconds. Allow several minutes for the Lean build after the Mathlib download.

```sh
(cd lean && lake exe cache get && lake build)
python3 -m pip install -r checks/requirements.txt
python3 checks/check.py
```

<img src="data/figure.svg" width="560" alt="A solid with five faces above its hexagonal shadow, with dashed lines joining corners to the shadow.">

A solid with five faces casts a shadow with six sides, so five inequalities describe the hexagon instead of six. The paper’s much larger example needs irrational numbers for its shortest description of this kind.

[Finite checks](checks/README.md) · [Lean statements and inputs](lean/README.md)

## Credits

Oelze, Vandaele and Weltge posed the bounded rational-polytope question in 2014. Aprile, Averkov, Di Summa and Hojny later asked it for rational polyhedra. Chistikov, Kiefer, Marušić, Shirmohammadi and Worrell proved the two nonnegative ranks of the matrix used here, answering a question of Cohen and Rothblum. Shitov independently separated matrix ranks and later gave a rational nested pair with a unique irrational intermediate tetrahedron. [Original question](https://arxiv.org/abs/1406.4895v1) · [Matrix theorem](https://doi.org/10.1137/16M1078835)

Liu’s facet wedges turn a selected set of slack rows into a full polytope construction. Liu credits Shitov with the splitting lower bound. The proof uses Yannakakis’s factorization theorem and the equality form of Farkas’s lemma stated by Dvořák and Kolmogorov. The finite computation uses Fukuda’s cddlib and the Parma Polyhedra Library of Bagnara, Hill and Zaffanella. [Wedge theorem](https://arxiv.org/abs/2611.33631v2) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamRationalExtensionGap2026,
  author       = {Graham, Peter},
  title        = {{A rational polytope whose rational extension complexity exceeds its real extension complexity}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/rational-extension-gap-v1/results/rational-extension-gap}},
  doi          = {10.5281/zenodo.24982251}
}
```
