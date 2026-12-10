# Skrzypek's maximal hyperplane conjecture is false

[![Checks](https://github.com/6/clank-lab/actions/workflows/maximal-hyperplane-lp.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/maximal-hyperplane-lp.yml)

A projection onto a plane through the origin, or onto a [hyperplane](https://en.wikipedia.org/wiki/Hyperplane) in higher dimensions, can stretch some vectors. For the $\ell_p$ norms ([Lp spaces](https://en.wikipedia.org/wiki/Lp_space)) the least possible stretching factor depends on the hyperplane. This least factor is the hyperplane's relative projection constant. In 2009 Lesław Skrzypek conjectured that, among all hyperplanes of $n$-dimensional $\ell_p$ space with $1<p<\infty$, the hyperplane of vectors whose coordinates sum to zero has the largest constant. Grzegorz Lewicki and Skrzypek proved this in dimension three in 2024. We show that it fails for $p=4$ in dimension fourteen. There, the hyperplane on which the first thirteen coordinates sum to zero has a strictly larger constant than the zero-sum hyperplane. The same holds for every hyperplane whose normal vector is close to $(1,\dots,1,0)$. The proof combines Lewicki and Skrzypek's 2007 result that centering is a minimal projection onto the zero-sum hyperplane with Shekhtman and Skrzypek's 2009 formula for direct sums, which shows that adding free coordinates keeps a hyperplane's constant. Our part is to turn a decrease of the centering norm between dimensions into a counterexample and to certify the decrease from thirteen to fourteen dimensions exactly.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25059083](https://doi.org/10.5281/zenodo.25059083)

## Abstract

For a hyperplane $H$ of the real space $\ell_p^n$, that is, $\mathbb{R}^n$ with the norm $(\sum_i|x_i|^p)^{1/p}$, the relative projection constant $\lambda(H,\ell_p^n)$ is the least operator norm of a linear projection of $\ell_p^n$ onto $H$. In 2009 Skrzypek conjectured that, for $1<p<\infty$, the hyperplane of vectors with coordinate sum zero has the largest relative projection constant among all hyperplanes of $\ell_p^n$. Skrzypek computed the constant of the zero-sum hyperplane for $n=3,4$. Lewicki and Skrzypek treated it in every dimension, with an explicit formula for all sufficiently large $n$, and in 2024 they proved maximality for $n=3$. We show that the conjecture fails in $\ell_4^{14}$: requiring only the first thirteen coordinates to sum to zero gives a larger constant than requiring all fourteen to sum to zero. Precisely, $H=\lbrace x: x_1+\dots+x_{13}=0\rbrace$ satisfies $\lambda(H,\ell_4^{14})^4\ge 111656559/51820639$, while the zero-sum hyperplane $K$ satisfies $\lambda(K,\ell_4^{14})^4\le 1077/500$. Moreover $\lambda(\ker f,\ell_4^{14})>\lambda(K,\ell_4^{14})$ for every normal $f$ close enough to $(1,\dots,1,0)$, including normals with no zero coordinate. The proof rests on two known facts. Subtracting the coordinate mean from each entry gives a projection of least norm onto a zero-sum hyperplane (Lewicki and Skrzypek, 2007), and adding free coordinates does not change a relative projection constant (a special case of a direct-sum formula of Shekhtman and Skrzypek, 2009). Hence the conjecture fails whenever this centering norm decreases from one dimension to a larger one. We add a certified decrease from dimension $13$ to $14$. Its upper bound uses Timofte's half-degree principle, which reduces it to vectors with at most two distinct coordinate values, and seven positive definite rational $3\times3$ matrices. Lean checks the comparison over all linear projections, assuming the half-degree principle as a cited input.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From the result directory, the first command needs Python 3.8 or later and no packages. It rechecks the rational certificate in well under a second. The remaining commands use Elan. The Lean build takes about ten seconds once the Mathlib cache has been downloaded, which can take several minutes. [Exact checks](checks/README.md) · [Lean statements](lean/README.md)

```sh
python3 checks/check.py
cd lean
lake exe cache get
lake build
```

Lean checks the inequality of the main theorem over all linear projections, assuming Timofte's half-degree principle (Riener's Theorem 1.3) as one named axiom. The reduction lemmas and the perturbation corollary are written proofs.

## Credits

Lesław Skrzypek posed the conjecture in 2009 and computed the constant of the zero-sum hyperplane in dimensions three and four. Grzegorz Lewicki and Skrzypek proved in 2007 that centering is a minimal projection onto that hyperplane, treated its constant in every dimension in 2016, and proved the conjecture in dimension three in 2024; Richard Warner's 2015 thesis had given numerical evidence for that case at p = 4. Boris Shekhtman and Skrzypek proved in 2009 the direct-sum formula whose special case says that adding free coordinates keeps the constant. The 2016 grid formula, as stated by Eugene Shargorodsky and Teo Sharia, suggested looking for a decrease of the centering norm between dimensions. Tamás Móri computed the sharp two-point ratio used in the second exact check. Vlad Timofte proved the half-degree principle for symmetric polynomials, and Cordian Riener gave the formulation we cite.

The Lean proof uses Mathlib, and its two proof modules were also checked with Mario Carneiro's Lean4Lean. OpenAI's GPT-6.2 Astra and Sol models and Anthropic's Opus 5.5 models contributed under the author's direction. [Further credits](checks/README.md#further-credits) · [Skrzypek 2009](https://doi.org/10.1090/S0002-9939-09-09875-X) · [Lewicki and Skrzypek 2007](https://doi.org/10.1016/j.jat.2006.10.008) · [Shekhtman and Skrzypek 2009](https://doi.org/10.1016/j.jat.2008.08.006) · [Lewicki and Skrzypek 2016](https://doi.org/10.1016/j.jat.2015.11.005) · [Lewicki and Skrzypek 2024](https://doi.org/10.1016/j.jmaa.2024.128438) · [Riener](https://arxiv.org/abs/1001.4464v2)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamMaximalHyperplaneLp2026,
  author       = {Graham, Peter},
  title        = {{Skrzypek's maximal hyperplane conjecture is false}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/maximal-hyperplane-lp-v1/results/maximal-hyperplane-lp}},
  doi          = {10.5281/zenodo.25059083}
}
```
