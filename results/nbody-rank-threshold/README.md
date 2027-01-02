# Angular momentum and almost sure completeness for Newtonian bodies

[![Checks](https://github.com/6/clank-lab/actions/workflows/nbody-rank-threshold.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/nbody-rank-threshold.yml)

Can a system of [gravitating bodies](https://en.wikipedia.org/wiki/N-body_problem) stop obeying Newton's equations in finite time? In 1984 Barry Simon asked whether almost every choice of starting positions and velocities gives a solution for all time in three dimensions. We ask how many dimensions suffice if the force still follows the inverse-square law. Counting how many independent directions the angular momentum needs, and using a collision theorem of Fleischer and Knauf, we find that twice the number of bodies minus four dimensions suffice, starting at three bodies. For eight bodies that gives twelve dimensions.

![Each point gives a sufficient dimension for one body count, from three bodies in two dimensions to ten in sixteen. Eight bodies in twelve dimensions is highlighted.](data/dimensions.svg)

Written proof, with the reduction to collision nullity checked in Lean; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25888469](https://doi.org/10.5281/zenodo.25888469)

## Abstract

For $N\ge3$ Newtonian bodies with arbitrary positive masses, almost every initial state gives a global classical solution in dimension $d\ge 2N-4$.
This extends the question Barry Simon asked in three dimensions, keeping the inverse-distance potential.
If the angular momentum matrix about the center of mass has rank greater than $2N-6$, a solution can end in finite time only in a collision of a single pair.
Under this rank condition, two successive mergers give $|B'|\le CB$ on the way to a finite endpoint whenever the largest pair binding energy $B$ is sufficiently large.
Lean checks the endpoint theorem and the deduction of almost sure completeness from the collision theorem of Fleischer and Knauf.

This work has not yet been reviewed by experts.
The proofs, the Lean formalization and the text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install [Elan](https://github.com/leanprover/elan) and Git. From this directory run

```sh
cd lean
lake exe cache get
lake build
```

Allow several minutes plus the initial downloads. The build checks the endpoint theorem and the deduction from the published collision theorem. It takes the latter as an assumption.

Every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements.

## Credits

Barry Simon posed the three-dimensional question. For three bodies in four dimensions Albouy and Dullin bounded all distances away from zero at fixed energy and fixed angular momentum of rank four. Graham used the closest pair in a rank argument for [six bodies](https://hexagonmath.org/abs/2701.00970v1). Alagappan announced a bound for any number of bodies in [item 13](https://doi.org/10.5281/zenodo.25656476). Here a second merger limits the growth of a large pair binding energy.

The [collision theorem of Fleischer and Knauf](https://arxiv.org/pdf/1802.08564#page=7) lets us discard the remaining finite endpoints in the almost-everywhere statement. We used Lean and Mathlib to check the angular momentum argument, the estimates along the motion and the change of variables to the coordinates of that theorem.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamNbodyRankThreshold2027,
  author = {Graham, Peter},
  title = {{Angular momentum and almost sure completeness for Newtonian bodies}},
  year = {2027},
  howpublished = {\url{https://github.com/6/clank-lab/tree/nbody-rank-threshold-v1/results/nbody-rank-threshold}},
  doi          = {10.5281/zenodo.25888469}
}
```
