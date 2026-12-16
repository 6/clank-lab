# Potts models have a discontinuous transition in high dimensions uniformly in the number of colors

[![Checks](https://github.com/6/clank-lab/actions/workflows/potts-transition.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/potts-transition.yml)

In the [Potts model](https://en.wikipedia.org/wiki/Potts_model), neighboring sites favor matching colors. As a magnet cools, does a preference for one color appear abruptly? [Hugo Duminil-Copin’s 2017 lectures](https://arxiv.org/abs/1707.00520) ask this for at least three colors in at least three dimensions. [Biskup and Chayes](https://arxiv.org/abs/math/0207242) proved a jump for each fixed number of colors in sufficiently high dimension, and the lectures list that case as proved. Their dimension depends on the number of colors, and they note that no single dimension for all of them follows. We prove a jump at the very onset of order in every dimension at least one billion, with this one cutoff serving every integer number of colors from three up. We also prove finite susceptibility with free boundaries and a pressure-derivative jump.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25303567](https://doi.org/10.5281/zenodo.25303567)

## Abstract

For the nearest-neighbor $q$-state Potts model on $\mathbb{Z}^d$ with integer $q\ge3$ and $d\ge10^9$, we prove that the infinite-volume normalized magnetization jumps from zero to at least $1/1000$ at the critical point. At criticality, the cluster of the origin in the free-boundary random-cluster representation has finite expected size and the derivative of the pressure jumps, giving positive latent heat. This settles, for $d\ge10^9$, the conjecture recorded by Duminil-Copin that the transition is discontinuous for every integer $q\ge3$. Biskup and Chayes proved a jump for each fixed $q$ once $d$ exceeds a $q$-dependent bound, at an inverse temperature not shown to be the critical one, so their estimates left open a continuous rise of the magnetization before the jump. Building on Biskup and Chayes's mean-field method, we apply Gaussian domination to the indicator of a single color rather than the $(q-1)$-dimensional spin, avoiding the $q$-dependent factor in their error term; with a path-counting bound, this makes long open paths exponentially unlikely uniformly in $q$ when finite-volume wired order is small. Two finite-volume estimates on tori are proved in Lean; the passage to infinite volume is a written proof.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install [Lean through elan](https://lean-lang.org/install/). Allow a few minutes for the first build after the toolchain downloads.

```bash
cd lean
lake build
```

The build checks the two finite-volume estimates, their statements and their axiom dependencies. The critical limits and the pressure argument are in the paper. [Lean guide](lean/README.md)

## Credits

Hugo Duminil-Copin recorded the question as Conjecture 2 in Duminil-Copin's lectures and lists three proved regimes: large $q$ at fixed $d$, high $d$ at fixed $q$ (credited to Marek Biskup and Lincoln Chayes), and sufficiently spread-out interactions. Biskup and Chayes proved magnetization and energy jumps near the mean-field transition for each fixed $q$ in a dimension depending on $q$, noting that their method gives no single dimension for all $q$ and allows a small positive magnetization below the jump. Our dimension cutoff is uniform in $q$. [Biskup’s lecture notes](https://arxiv.org/abs/math-ph/0610025) record the same missing uniform dimension. Roman Kotecký and Senya Shlosman established first-order behavior for large numbers of colors, Lahoussine Laanait and coauthors developed the random-cluster analysis of that regime, and [Grimmett’s account](https://arxiv.org/abs/math/0205237) records the large $q$ consequences, including order at the critical point.

We build on the mean-field method of Biskup and Chayes, Gaussian domination and infrared bounds of Fröhlich, Simon and Spencer, and the theory of reflection positivity of Fröhlich, Israel, Lieb and Simon. We combine the Fortuin–Kasteleyn representation and [Edwards–Sokal coupling](https://doi.org/10.1103/PhysRevD.38.2009) with explicit lattice flows and path counts. [Duminil-Copin, Raoufi and Tassion](https://arxiv.org/abs/1705.03104) established exponential decay below the threshold. Our estimate reaches the threshold for free boundaries. The formal proofs use Lean and its standard library.

License: Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPottsTransition2026,
  author = {Graham, Peter},
  title = {{Potts models have a discontinuous transition in high dimensions uniformly in the number of colors}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/potts-transition-v1/results/potts-transition}},
  doi          = {10.5281/zenodo.25303567}
}
```
