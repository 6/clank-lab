# Largest independent-set stars in caterpillars can be centered away from maximum-degree vertices

[![Checks](https://github.com/6/clank-lab/actions/workflows/zrh-caterpillar-rcenter.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/zrh-caterpillar-rcenter.yml)

A [caterpillar](https://en.wikipedia.org/wiki/Caterpillar_tree) is a tree that becomes a path when its leaves are removed. Pick some vertices with no edge between any two. For a fixed set size, a star consists of all such choices containing a particular vertex. Glenn Hurlbert’s survey records Huihui Zhang, Yifei Ran, and Jing Huang’s conjecture that the center of a largest star is next to a vertex of maximum degree. For sizes up to four, at least one largest star in any caterpillar on at least three vertices is centered at a leaf next to a maximum-degree vertex. For every larger size, a caterpillar with a five-vertex spine gives a counterexample. [Hurlbert’s survey](https://arxiv.org/abs/2501.16144v4)

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25123502](https://doi.org/10.5281/zenodo.25123502)

## Abstract

An $r$-star at a vertex is the family of independent sets of size $r$ containing that vertex. A caterpillar is a tree whose nonleaf vertices form a path, its spine. Hurlbert's survey records a conjecture of Zhang, Ran, and Huang about the neighbor of a center of a largest $r$-star in a caterpillar. The universal reading, that every leaf center of a largest star has a maximum-degree neighbor, fails by ties. Hurlbert and Kamat formulated the existence property, that some leaf center has such a neighbor, and found it to hold through $r=4$ and fail from $r=5$ in a family of trees that still branch after leaf deletion. We show that every caterpillar on at least three vertices has this property for $1\le r\le4$. For every $r\ge5$ we construct a caterpillar with a five-vertex spine and a unique maximum-degree vertex $w$ such that every center of a largest star is at distance at least two from $w$. As in Hurlbert and Kamat's examples, this failure occurs in the Holroyd–Talbot range $2r\le\mu(T)$, where $\mu(T)$ is the smallest size of a maximal independent set. Lean checks the construction's star counts and comparisons.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install [Lean through elan](https://lean-lang.org/install/), Python 3, and a C++17 compiler. Run the following command from this folder. Allow a few minutes for toolchain setup and the first build.

```sh
sh check.sh
```

## Credits

Huihui Zhang, Yifei Ran, and Jing Huang posed Conjecture 4.1. We address it as stated in Glenn Hurlbert’s survey (arXiv:2501.16144v4, Section 4, Conjecture 39). The survey also asks where largest stars are centered in caterpillars (Section 6, Problem 2(b)). Emiliano J. J. Estrugo and Adrián Pastine proved that at least one largest star is centered at a leaf, which reduces our low-rank proof to comparing leaves. [Zhang, Ran, and Huang, 2024](https://doi.org/10.1016/j.dam.2023.11.035) · [Hurlbert, 2026](https://arxiv.org/abs/2501.16144v4) · [Estrugo and Pastine, 2021](https://arxiv.org/abs/2009.00732)

Glenn Hurlbert and Vikram Kamat introduced the $r$-max neighbor property and found the same rank-four split in a family of pendant trees that still branch after removing leaves. Those examples already reach the range associated with Fred Holroyd and John Talbot’s conjecture. We establish the exact ranks for which the property holds on every caterpillar. The [checker notes](checks/README.md) describe the independent checks. [Hurlbert and Kamat, 2022](https://doi.org/10.1016/j.dam.2022.06.028) · [Holroyd and Talbot, 2005](https://doi.org/10.1016/j.disc.2004.08.028)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamZrhCaterpillarRcenter2026,
  author = {Graham, Peter},
  title = {{Largest independent-set stars in caterpillars can be centered away from maximum-degree vertices}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/zrh-caterpillar-rcenter-v1/results/zrh-caterpillar-rcenter}},
  doi          = {10.5281/zenodo.25123502}
}
```
