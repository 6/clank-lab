# Gaussian mixture length at order three equals one plus slice rank

[![Checks](https://github.com/6/clank-lab/actions/workflows/cubic-gaussian-length.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/cubic-gaussian-length.yml)

A mixture of bell-shaped distributions has a mean, a spread and a pattern of asymmetry. How few components can reproduce all three? In 2016, Améndola, Ranestad and Sturmfels predicted the dimension of the possible measurements for each number of Gaussian components. They proved the two-component case in three or more variables and computed dimensions through fifteen variables. We determine the minimum number for each set of complex moments by writing its cubic measure of asymmetry as a shortest sum of products of linear and quadratic forms. In two real variables, three positive components always suffice. [Gaussian mixture models](https://en.wikipedia.org/wiki/Mixture_model#Gaussian_mixture_model) · [Améndola, Ranestad and Sturmfels, Conjecture 18](https://arxiv.org/abs/1612.01129v2)

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24758694](https://doi.org/10.5281/zenodo.24758694)

## Abstract

How many Gaussian components realize given moments through degree three? For freely varying complex symmetric component covariances, we prove that the minimum is one plus the slice rank of the centered third moment. Equal weights attain the minimum for every prescribed mean and covariance. The identification is pointwise and transfers the known dimensions of cubic slice-rank loci to all secant varieties of the cubic Gaussian moment variety. This proves Conjecture 18 of Améndola, Ranestad and Sturmfels as printed for $n\ge 3$, extending their computations through $n=15$. For $n=2$ their Remark 15 already gives the dimensions, and the printed cutoff gives incorrect values for $4\le k\le12$. With real positive weights and positive-definite covariances, the minimum is one or two more than the real slice rank. A ternary cubic attains the larger value. Three components suffice in two variables, improving di Dio's bound of four. Lean verifies the algebraic minimum and its equal-weight construction.

This work has not yet been reviewed by experts. The proofs, computations, code, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this directory, use Lean 4.34.0 with Lake and the pinned Mathlib dependencies. Allow a few minutes on a first build with a populated Mathlib cache.

```sh
(cd lean && lake exe cache get $(awk '/^import Mathlib/{print $2}' *.lean | sort -u) && lake build)
```

For the exact controls, use Python 3.11 or newer, a C++17 compiler and a POSIX shell. The checks take about half a minute after installation.

```sh
python3 -m pip install -r checks/requirements.txt
sh checks/check.sh
```

The [Lean statements](lean/Challenge.lean) check the algebraic minimum and equal weights at the minimum. The [check descriptions](checks/README.md) give the expected determinants and the scope of the written proofs.

## Credits

Carlos Améndola, Kristian Ranestad and Bernd Sturmfels posed the dimension conjecture and proved the two-component case in three or more variables. Their Remark 15 states the bivariate dimensions, and their Table 1 records the computations through fifteen variables. Daniele Agostini, Carlos Améndola and Kristian Ranestad identified the dependent sums of cubes that arise when every component has the same covariance. Allowing different covariances supplies the quadratic cofactors in the present construction. [Posing paper](https://arxiv.org/abs/1612.01129v2) · [Common covariances, Lemma 18](https://arxiv.org/abs/1905.05141v2)

The dimension calculation uses the slice-rank geometry of Bik and Oneto, Ballico, Bik, Oneto and Ventura, Carlini, Chiantini and Geramita, Harris, and the maximal-rank theorem of Hochster and Laksov. Akihiro Koide treats the common-covariance model. Philipp J. di Dio gave the earlier bivariate bound of four. The formal proof uses Lean and Mathlib, and the exact checks use SymPy and NumPy. [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCubicGaussianLength2026,
  author       = {Graham, Peter},
  title        = {{Gaussian mixture length at order three equals one plus slice rank}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/cubic-gaussian-length-v1/results/cubic-gaussian-length}},
  doi          = {10.5281/zenodo.24758694}
}
```
