# Gaussian mixture moment varieties through order four

[![Checks](https://github.com/6/clank-lab/actions/workflows/quartic-gaussian-defect.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/quartic-gaussian-defect.yml)

A Gaussian mixture combines bell-shaped distributions, each with its own center and spread. How many of their moments through order four can vary independently? Améndola, Ranestad and Sturmfels predicted a dimension loss in 2016. For complex parameters we prove their formula in at least 944 variables whenever the model has at most as many parameters as moment coordinates. With three more components than variables, exactly one dimension is lost from eight variables onward. For 9 through 943 variables, the theorem leaves open the general prediction for admissible counts with at least four more components than variables. [Gaussian mixture models](https://en.wikipedia.org/wiki/Mixture_model#Gaussian_mixture_model) · [The conjecture](https://arxiv.org/abs/1612.01129v2)

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24782277](https://doi.org/10.5281/zenodo.24782277)

## Abstract

The moment variety records which moments of a Gaussian mixture can occur together. We compute its dimension through order four for $k$ components in $n$ variables, with complex parameters, unrestricted covariances and weights summing to one. For $m=\binom{n+2}{2}$, $n\ge944$ and $km\le\binom{n+4}{4}$, the dimension is $km-1-\binom{\max(0,k-n-1)}{2}$. This proves the defect formula of Améndola, Ranestad and Sturmfels in that range. We prove the defect-one assertion of their Conjecture 21 at $k=n+3$ for every $n\ge8$. Blomenhofer exhibited skew relations for homogeneous fourth moments and conjectured their completeness. The lower moments force the skew matrices to annihilate the constant and mean columns. Determinants on at most four blocks of eight variables exclude further relations for $n\ge944$. On the diagonal, the theorem of Hochster and Laksov on general quadrics lets us lift a single Jacobian computation from eight variables to all larger $n$.

This work has not yet been reviewed by experts. The proofs, computations, code, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this directory, use Lean with Lake and the Mathlib cache. Allow a few minutes for the first build after the cache downloads.

```sh
(cd lean && lake exe cache get $(awk '/^import Mathlib/{print $2}' Quartic/*.lean | sort -u) && lake build)
```

The determinant checks use Python, NumPy and python-flint. From a Python virtual environment, allow about a minute after installation.

```sh
python3 -m pip install -r checks/requirements.txt
sh checks/check.sh
```

The formal statements and their hypotheses are in the [Lean challenge](lean/Challenge.lean). The [check descriptions](checks/README.md) give the matrix sizes, determinant residues and scope of each argument.

## Credits

Table 2 of Carlos Améndola, Kristian Ranestad and Bernd Sturmfels lists defective examples through twelve variables, including dimension 493 at eight variables and eleven components. The text reports numerical verification through fourteen variables. They posed the quartic formula in Conjecture 20 of their December 2016 preprint, renumbered Conjecture 21 in the revision. Carlos Améndola, Jean-Charles Faugère and Bernd Sturmfels had proposed the expected dimension after Problem 17. Theorem 1 of Améndola, Ranestad and Sturmfels already exhibited defects at order three. [First version](https://arxiv.org/abs/1612.01129v1) · [Revised conjecture and Table 2](https://arxiv.org/abs/1612.01129v2) · [Problem 17](https://arxiv.org/abs/1510.04654v1)

Alexander Taveira Blomenhofer exhibited skew relations for homogeneous fourth moments in Section 4.1, equation (61), and conjectured in Conjecture 4.3 that they account for the full homogeneous defect. Here the lower moments force the skew matrices to annihilate the constant and mean columns. The diagonal proof uses the maximal rank of the linear multiples of general quadrics, due to Melvin Hochster and Dan Laksov and stated over an infinite field by Juan Migliore and Rosa Maria Miró-Roig in Proposition 2.1. Lean and Mathlib check the formal deductions. NumPy and FLINT supply the finite matrix arithmetic. [Blomenhofer](https://arxiv.org/abs/2307.03850v1) · [Hochster and Laksov](https://doi.org/10.1080/00927872.1987.10487449) · [Migliore and Miró-Roig](https://arxiv.org/abs/math/0205133v1) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamQuarticGaussianDefect2026,
  author       = {Graham, Peter},
  title        = {{Gaussian mixture moment varieties through order four}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/quartic-gaussian-defect-v1/results/quartic-gaussian-defect}},
  doi          = {10.5281/zenodo.24782277}
}
```
