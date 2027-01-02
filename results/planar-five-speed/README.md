# A power bound for extreme speeds of five planar bodies

[![Checks](https://github.com/6/clank-lab/actions/workflows/planar-five-speed.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/planar-five-speed.yml)

How often does a body in the [five-body problem](https://en.wikipedia.org/wiki/N-body_problem) reach an extreme speed? A [2027 preprint sponsored by Ashish Bora](https://hexagonmath.org/abs/2701.00617v1) asked this for five bodies in a plane. We adapt OpenAI's argument for Newtonian gravity to potentials with any fixed inverse power of distance strictly between zero and one. Fix five positive masses, a finite time window and a compact set of collision-free starting states in the center-of-mass frame. Within that set, the volume of starts for which a body exceeds a given speed falls at least as fast as an inverse power of the speed. Almost every starting state gives a motion that continues for all time.

<img src="speed.svg" width="660" alt="Five paths in a plane. Two bodies pass close together. The wider spacing of the dots near their encounter indicates greater speed over equal time steps. The paths are schematic.">

Written proof, with selected estimates checked in Lean; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25889121](https://doi.org/10.5281/zenodo.25889121)

## Abstract

Fix five positive masses in the plane with pair potentials $-m_i m_j r^{-\alpha}$, $0<\alpha<1$, and a finite time $T>0$. In any fixed compact set of collision-free initial conditions in the center-of-mass frame, the Liouville volume of starts for which a body exceeds speed $W$ during its ordinary motion in $[-T,T]$ is $O(W^{-(1-\alpha)/36})$. The same bound holds uniformly for unnormalized coarea measure on the regular part of every energy, angular momentum or joint level (Theorem 1). This answers Question 2 in the AI-generated preprint sponsored by Ashish Bora. We adapt OpenAI's Newtonian argument by choosing a separation distance that controls both the torque before a cluster splits and the deflection afterwards (Sections 2.2–2.4). The proof is by hand, with selected estimates checked in Lean.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install [Lean through elan](https://github.com/leanprover/elan) and run the following from this folder.

```sh
cd lean
lake exe cache get
lake build
```

Allow several minutes after the download and about 6 GB of memory. The [conditional Lean coverage](lean/Challenge.lean) includes a deduction of the decay exponent for energy and angular momentum slabs, assuming the covering and section bounds. The proof that these sets cover all high speeds, their full volume estimates and the application of the integration formula on each regular level are by hand. [Details of the checks](lean/README.md) explain the hypotheses.

Lemma 2 is the paper’s only numbered lemma. The full proofs of the unlabelled appendix estimates and the coarea calculation are part of the hand proof of Theorem 1. The supporting lemmas mentioned below are auxiliary results used within Lean.

Step thm:main is proved by hand in the paper and is not machine-checked. Apart from that step, every lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. The supporting lemmas' wording was not separately compared.

## Credits

The AI-generated preprint sponsored by Ashish Bora gives a bound in three dimensions and asks the planar question in Section 8. The proof uses the two successive splits from [OpenAI's Newtonian argument](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/paper.pdf), Sections 14 and 16. The choice of how far a group should expand before the second split lets us control both its angular momentum and the later changes of direction.

An [earlier criterion](https://hexagonmath.org/abs/2701.00924v1) already gives almost-everywhere global existence for ordinary volume in the plane for powers below two thirds. The present estimate covers every fixed power strictly between zero and one. It also holds for the unnormalized coarea measures on the regular parts of prescribed energy, angular momentum and joint levels. The formal estimates use Lean and Mathlib.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPlanarFiveSpeed2027,
  author = {Graham, Peter},
  title = {{A power bound for extreme speeds of five planar bodies}},
  year = {2027},
  howpublished = {\url{https://github.com/6/clank-lab/tree/planar-five-speed-v1/results/planar-five-speed}},
  doi          = {10.5281/zenodo.25889121}
}
```
