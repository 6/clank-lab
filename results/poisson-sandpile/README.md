# The critical density of the Poisson sandpile in high dimension

[![Checks](https://github.com/6/clank-lab/actions/workflows/poisson-sandpile.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/poisson-sandpile.yml)

In the [abelian sandpile model](https://en.wikipedia.org/wiki/Abelian_sandpile_model), grains sit on the points of a grid. A point holding at least as many grains as it has neighbors topples and sends one grain to each neighbor. Start with a random number of grains at every point, independently and with the same [Poisson distribution](https://en.wikipedia.org/wiki/Poisson_distribution). How many grains per point are needed on average before every point topples forever? Robert Morris conjectured in [2017](https://doi.org/10.1016/j.ejc.2017.06.024) that in the $d$-dimensional grid this critical density, divided by $d$, tends to 1 as $d$ grows. We prove the conjecture. Anne Fey, Ronald Meester and Frank Redig had given the bounds $d$ and $2d-1$ for the critical density.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25545333](https://doi.org/10.5281/zenodo.25545333)

FULL: Every step of our own is proved in Lean and replayed by the Lean kernel. No independent AI reader checked the wording of Theorem 1 or the list of claims; the owner accepted this.

Theorem 1, the paper's only numbered statement, is proved in Lean, with no cited theorem assumed. Section 2 of the paper is an outline of that proof, not a full written proof. Lean also proves the known lower bound $d$ on the critical density, but it does not check the paper's other statements about earlier work, such as the upper bound $2d-1$.

Every AI reader of this paper was a model from Anthropic, the company whose model also wrote the paper's text, so no read was independent.

## Abstract

Start the abelian sandpile on $\mathbb{Z}^d$ from independent Poisson heights: a site holding at least $2d$ grains topples, sending one grain to each neighbor. Let the critical density $\lambda_c(d)$ be the infimum of the means at which almost surely every site topples infinitely often. We prove that $\lambda_c(d)/d\to1$ as $d\to\infty$, as Robert Morris conjectured. For every fixed $0<\varepsilon<1/4$ and all sufficiently large $d$, almost surely every site topples infinitely often at mean $(1+\varepsilon)d$. Anne Fey, Ronald Meester and Frank Redig gave the bounds $d\le\lambda_c(d)\le2d-1$. The full theorem is checked in Lean.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan). A network connection is needed to download the pinned dependencies and their compiled files. After the download, allow a few minutes and about 4 GB of memory.

```sh
cd lean
lake exe cache get
lake build
```

The build checks the proof, the statements and the axioms they use. [lean/README.md](lean/README.md) explains how the statements match the paper.

## Credits

Robert Morris posed the conjecture, led to it by a companion conjecture on polluted bootstrap percolation. We claim nothing about the companion conjecture. The problem of finding the critical density goes back to Ronald Dickman, Miguel Muñoz, Alessandro Vespignani and Stefano Zapperi. Anne Fey, Ronald Meester and Frank Redig gave the bounds $d$ and $2d-1$ and asked whether the upper one is strict. They credit both bounds to a 2005 paper of Fey and Redig, whose Theorem 3.1 is the upper one. Robert Hough, Daniel Jerison and Lionel Levine proved strictness in the plane. An AI-generated, unverified [manuscript of December 15, 2026](https://github.com/nitromannitol/ARW-Critical/blob/2b2d5042e8342f799657ebea5809eb9604d53af9/supplementary/abelian-sandpile/density-gap.pdf) states the strict inequality in every dimension from two on, and [another such manuscript, of December 16,](https://github.com/nitromannitol/ARW-Critical/blob/2b2d5042e8342f799657ebea5809eb9604d53af9/supplementary/abelian-sandpile/lower-gap.pdf) states the lower bound $d+1/(4(e^{4d}+1))$ in the same dimensions. Both print the author line "Astra Levine 2 (Ahmed Bou-Rabee)". We claim neither of these two bounds, and neither manuscript states the limit.

With no delay, our delay argument is a known fact of Fey, Meester and Redig: a sandpile in which every site topples at least once never stabilizes. The argument is also close to the least action principle of Fey, Levine and Yuval Peres. Ahmed Bou-Rabee couples bootstrap percolation with toppling in which each site topples at most once, to study exploding sandpiles, and notes that Fey, Levine and Peres had observed such a coupling. Our proof of the lower bound follows the last grain to cross each edge, as in a lemma of Fey, Meester and Redig. The proof is written in Lean with Mathlib. [Further credits](checks/README.md) list related work.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPoissonSandpile2026,
  author = {Graham, Peter},
  title = {{The critical density of the Poisson sandpile in high dimension}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/poisson-sandpile-v1/results/poisson-sandpile}},
  doi          = {10.5281/zenodo.25545333}
}
```
