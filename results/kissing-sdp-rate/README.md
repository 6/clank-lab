# Three-point and k-point kissing bounds match the linear programming exponent at subexponential levels (conditional)

[![Checks](https://github.com/6/clank-lab/actions/workflows/kissing-sdp-rate.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/kissing-sdp-rate.yml)

The [kissing number](https://en.wikipedia.org/wiki/Kissing_number) counts how many equal balls can touch one central ball of the same size without overlapping. A method that compares pairs of neighbors gives an upper bound. Bachoc and Vallentin improved some bounds in 2008 by comparing triples. Can these comparisons lower the exponential growth rate of the bound as dimension grows? Assuming estimates in Andrew Salmon’s preprint, we show that the best three-point bound has the same rate as the pair bound. Two related methods also have that rate when the number of points compared grows subexponentially. The true growth rate remains open.

Written proof, with the conditional theorem and nine lemmas in Lean; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25792890](https://doi.org/10.5281/zenodo.25792890)

## Abstract

After optimizing the degree in each dimension $n$, the Bachoc–Vallentin three-point bound for kissing numbers grows as $e^{(0.2749027991\ldots+o(1))n}$, matching the Delsarte linear programming bound.
The same rate holds for the $k$-point bounds of de Laat, Machado, de Oliveira Filho and Vallentin and of Bekker and de Oliveira Filho whenever $\log k=o(n)$.
These conclusions assume the spherical rate theorem and estimates in a preprint by Andrew Salmon.
We extend Salmon's concentration argument to Gegenbauer coefficients of either sign and use Hahn–Banach separation to obtain a nearly uniform density on the allowed inner products whose kernel has exponentially small eigenvalues on nonconstant harmonics.
Multiplying this density over pairs, as in the Euclidean packing argument of janahesse580, gives feasible measures.
Lean checks the proof for ordered-tuple versions of the programs, assuming Salmon's inputs, standard spherical identities and the Bachoc–Vallentin block factorization; their identification with the published formulations is by hand.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement; some supporting lemmas' wording was not separately compared. One Lean statement is too long to print with our definitions written out in full, so that form is left out of the check's output: KissingSDP.main_theorem. The Lean files state each with the definitions by name.

With Git and [elan](https://github.com/leanprover/elan) installed, run the following from this folder.

```sh
cd lean
lake exe cache get *.lean
lake build
```

Allow several minutes for the downloads and build. [Axiom checks](lean/Challenge.lean) · [Scope of each check](lean/README.md)

The Lean proofs cover the signed concentration estimate, pair density, product measures, restriction to compatible slots, program comparisons and limit. The [main theorem](lean/MainTheorem.lean) takes the spherical rate, continuity and envelope estimates from Salmon’s arXiv:2610.21263v1 as hypotheses. It also assumes the spherical measure and harmonic identities and the Gram factorization of the Bachoc–Vallentin blocks.

Lean uses finite Borel measures on ordered tuples and kernels invariant under permutations of the anchor. Appendix B shows by hand that this gives the published programs on unordered sets with Radon measures. The kissing-number interpretation, the topological packing-graph property and Salmon’s decimal for $F_S(1/2)$ are also outside Lean.

Section 2 proves $F_S(s)>0$ by covering the sphere with caps. Lean instead uses Salmon’s slope identity to show that the continuous nonnegative rate is injective. An interior zero would contradict the intermediate value theorem.

## Credits

[Bachoc and Vallentin](https://arxiv.org/abs/math/0608426v4) gave the three-point program in 2008. We ask how much it can improve the exponential rate. [De Laat, Machado, de Oliveira Filho and Vallentin](https://arxiv.org/abs/1812.06045v2) developed the hierarchy using sets of up to $k$ points. [Bekker and de Oliveira Filho](https://arxiv.org/abs/2306.02725v1) proved convergence for a version including the empty set.

[Andrew Salmon](https://arxiv.org/abs/2610.21263v1) derived the linear programming rate. We rely on his spherical rate theorem and the envelope estimates in Lemma 3.9 and Theorem 4.8, and adapt the arguments of Lemmas 2.10 and 3.1 to signed coefficients. Salmon also used absolute coefficient mass in [Definition 9.1 of his paper on designs](https://arxiv.org/abs/2612.00830v1). Our separation argument gives a density whose products provide feasible measures for all the stated levels.

[Kuna, Lebowitz and Speer](https://arxiv.org/abs/math-ph/0612075v2) trace the product over pairs to [Ambartzumian and Sukiasian](https://doi.org/10.1007/BF00047649). In a [December 2026 preprint](https://doi.org/10.5281/zenodo.25690919), janahesse580 proves exponential lower bounds for the Euclidean $k$-point and positive-measure Lasserre relaxations. Section 3 follows the anchor argument in that preprint, including the product measure, the decomposition and factor bound at fixed points, and the finite-net approximation. The Euclidean argument does not construct the spherical pair density or establish the spherical rate proved here under Salmon’s hypotheses.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamKissingSdpRate2026,
  author       = {Graham, Peter},
  title        = {{Three-point and k-point kissing bounds match the linear programming exponent at subexponential levels (conditional)}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/kissing-sdp-rate-v1/results/kissing-sdp-rate}},
  doi          = {10.5281/zenodo.25792890}
}
```
