# An explicit counterexample to Skrzypek's maximal hyperplane conjecture in dimension fourteen

[![Checks](https://github.com/6/clank-lab/actions/workflows/maximal-hyperplane-lp.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/maximal-hyperplane-lp.yml)

A projection onto a plane through the origin, or onto a [hyperplane](https://en.wikipedia.org/wiki/Hyperplane) in higher dimensions, can stretch some vectors. Measure lengths with an $\ell_p$ norm ([Lp spaces](https://en.wikipedia.org/wiki/Lp_space)), and for each linear projection take the largest ratio of output length to input length over nonzero vectors. The smallest such number among the projections onto a given hyperplane is its relative projection constant, which can depend on the hyperplane. In 2009 Lesław Skrzypek conjectured that, among all hyperplanes of $n$-dimensional $\ell_p$ space with $1<p<\infty$, the hyperplane of vectors whose coordinates sum to zero has the largest constant. Grzegorz Lewicki and Skrzypek proved this in dimension three in 2024. Earlier results already imply that the conjecture is false. It is well known that centering, which subtracts the mean of the coordinates, is a projection of least norm onto the zero-sum hyperplane. Boris Shekhtman and Skrzypek's 2009 formula for direct sums shows that adding free coordinates keeps the constant of the zero-sum hyperplane in two or more dimensions. So any decrease of the centering norm from one dimension to a larger one gives a counterexample, and Lewicki and Skrzypek's 2016 formula for that norm in large dimensions gives such decreases for every $p\ne 2$, without naming a dimension. What this work adds is an explicit counterexample with a certificate. For $p=4$ in dimension fourteen, the hyperplane on which the first thirteen coordinates sum to zero has a strictly larger constant than the zero-sum hyperplane. The same holds for every hyperplane whose normal vector is close to $(1,\dots,1,0)$.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25706774](https://doi.org/10.5281/zenodo.25706774)

## Abstract

In the real space $\ell_4^{14}$, that is, $\mathbb{R}^{14}$ with the norm $(\sum_i|x_i|^4)^{1/4}$, the hyperplane $x_1+\dots+x_{13}=0$ has a strictly larger relative projection constant than the hyperplane $x_1+\dots+x_{14}=0$. The relative projection constant of a hyperplane is the least operator norm of a linear projection onto it. This is an explicit counterexample to Skrzypek's conjecture that, for $1<p<\infty$, the hyperplane of vectors with coordinate sum zero has the largest relative projection constant among all hyperplanes of $\ell_p^n$, which Lewicki and Skrzypek proved for $n=3$. The inequality persists when the first normal $(1,\dots,1,0)$ is changed slightly enough, also to normals with no zero coordinate. Timofte's half-degree principle reduces the upper bound for the second hyperplane, a quartic inequality in fourteen variables, to vectors with at most two distinct coordinate values, and seven positive definite rational $3\times3$ matrices certify the resulting cases. For the two stated hyperplanes, and assuming the half-degree principle as a cited input, Lean checks the upper bound for one projection onto the second and the larger lower bound for every projection onto the first.

Earlier results already imply that the conjecture is false. For each $p\ne2$, a formula of Lewicki and Skrzypek for the norm of the centering projection in all sufficiently large dimensions, together with a direct-sum formula of Shekhtman and Skrzypek, implies that it fails in infinitely many dimensions, without naming one; we include a proof. Our contribution is the explicit counterexample in dimension fourteen and its certificate.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From the result directory, the first command needs Python 3.8 or later and no packages. It rechecks the rational certificate in well under a second. The remaining commands use Elan. The Lean build takes about a minute once the Mathlib cache has been downloaded, which can take several minutes. [Exact checks](checks/README.md) · [Lean statements](lean/README.md)

```sh
python3 checks/check.py
cd lean
lake exe cache get
lake build
```

For the two hyperplanes of the main theorem, Lean checks the upper bound for one projection onto the zero-sum hyperplane and the larger lower bound for every projection onto the other, assuming Timofte's half-degree principle (Riener's Theorem 1.3) as one named axiom. Lean also checks that Lewicki and Skrzypek's formula makes the centering norm decrease infinitely often, taking that formula and their location of its maximum point as hypotheses. These parts are written proofs outside Lean: the centering and padding lemmas, the step from such a decrease to a counterexample (Proposition 6), the perturbation corollary, and Remark 9, which transfers the comparison to $p=4/3$ by duality. The arithmetic checks of the main theorem are at $p=4$ only.

## Credits

Lesław Skrzypek posed the conjecture in 2009 and computed the constant of the zero-sum hyperplane in dimensions three and four. Grzegorz Lewicki and Skrzypek found that constant in all sufficiently large dimensions in 2016 (Theorem 2.28) and proved the conjecture in dimension three in 2024; Richard Warner's 2015 thesis had given numerical evidence for that case at p = 4. Boris Shekhtman and Skrzypek proved in 2009 the direct-sum formula whose special case says that adding free coordinates keeps the constant of a nonzero zero-sum hyperplane. Together with the well-known minimality of centering, the 2016 and 2009 formulas already imply that the conjecture fails. Our part is the explicit fourteen-dimensional counterexample and its certificate. Eugene Shargorodsky and Teo Sharia gave the form of the 2016 formula that the paper uses, and Iosif Pinelis proved earlier that its profile has a unique maximum point. Carlo Franchetti found the norm of centering on $L_p[0,1]$, whose profile the 2016 formula samples, and Tamás Móri computed the sharp two-point ratio used in the second exact check. Vlad Timofte proved the half-degree principle for symmetric polynomials, and Cordian Riener gave the formulation we cite.

The Lean proof uses Mathlib, and the two modules that prove the main theorem were also checked with Mario Carneiro's Lean4Lean. [Further credits](checks/README.md#further-credits) · [Skrzypek 2009](https://doi.org/10.1090/S0002-9939-09-09875-X) · [Shekhtman and Skrzypek 2009](https://doi.org/10.1016/j.jat.2008.08.006) · [Lewicki and Skrzypek 2016](https://doi.org/10.1016/j.jat.2015.11.005) · [Lewicki and Skrzypek 2024](https://doi.org/10.1016/j.jmaa.2024.128438) · [Riener](https://arxiv.org/abs/1001.4464v2)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamMaximalHyperplaneLp2026,
  author       = {Graham, Peter},
  title        = {{An explicit counterexample to Skrzypek's maximal hyperplane conjecture in dimension fourteen}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/maximal-hyperplane-lp-v2/results/maximal-hyperplane-lp}},
  doi          = {10.5281/zenodo.25706774}
}
```
