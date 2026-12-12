# Failure of two Lefschetz properties for a relative coinvariant algebra

[![Checks](https://github.com/6/clank-lab/actions/workflows/relative-coinvariant-lefschetz.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/relative-coinvariant-lefschetz.yml)

How much information can multiplication by one linear form preserve? For a family of algebras built from [symmetric polynomials](https://mathworld.wolfram.com/SymmetricPolynomial.html), McDaniel, Chen, Iarrobino and Macias Marques conjectured in 2018 that one could attain the greatest possible rank between each pair of consecutive degrees. Abdallah and McDaniel asked a related question about multiplication across several degrees and proved it in two variables. In four variables, with seventh powers in the defining relations, the answer to both questions is negative. Two spaces have dimension 74 each, yet multiplication between them reaches just 73 dimensions. The same missing dimension obstructs multiplication across twelve degrees.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25135439](https://doi.org/10.5281/zenodo.25135439)

## Abstract

The relative coinvariant algebra $A(m,n)$ is the ring of symmetric polynomials in $n$ variables modulo the elementary symmetric polynomials in their powers of exponent $m$. We show that $A(7,4)$ fails the weak Lefschetz and Hilbert-function Lefschetz properties in characteristic zero. McDaniel, Chen, Iarrobino and Macias Marques conjectured that a linear form attains maximal rank between consecutive degrees in every $A(m,n)$. Abdallah and McDaniel proved in two variables that powers of a linear form attain the least dimension across each symmetric degree interval, and conjectured this for all $n$. In a quotient of $A(7,4)$, four monomials of degree 25 have at most three independent relations. This forces multiplication from degree 24 to 25 and, by factorization, from degree 24 to 36 to fall short of the required rank of 74. Exact computations give rank 73 for both maps for every nonzero linear form. Lean checks the finite obstruction and Hilbert coefficients.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

From this folder, run the rational checker with Python. With Singular installed, run its independent calculation as well. Both finish in seconds after installation. With elan installed, the Lean build checks the finite obstruction and the Hilbert coefficients in under a minute after the toolchain is available.

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/check.py
python3 checks/check.py --singular
(cd lean && lake build)
```

The [checking guide](checks/README.md) gives the required Singular version and explains how the exact ranks are computed. The [Lean guide](lean/README.md) states the two finite results and their role in the proof.

## Credits

McDaniel, Chen, Iarrobino and Macias Marques gave the relative coinvariant presentation and its Hilbert series. Their universal weak Lefschetz assertion supplies the older question. Abdallah and McDaniel formulated the second question using the least dimension over an entire interval and proved it for two variables. Their definition determines which thirteen coefficients enter the four-variable counterexample. [McDaniel, Chen, Iarrobino and Macias Marques](https://arxiv.org/abs/1807.05869v2) · [Abdallah and McDaniel](https://doi.org/10.5802/alco.414)

Newton computed a degree-two determinant and tested Hilbert-function conditions over ranges that include the same four-variable algebra. Mao, Shi and Zhu studied the unimodality of the underlying partition polynomial. Their results place the two multiplication maps in the context of earlier work on the same family. The [checking guide](checks/README.md#further-credits) gives the precise comparisons.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamRelativeCoinvariantLefschetz2026,
  author = {Graham, Peter},
  title = {{Failure of two Lefschetz properties for a relative coinvariant algebra}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/relative-coinvariant-lefschetz-v1/results/relative-coinvariant-lefschetz}},
  doi          = {10.5281/zenodo.25135439}
}
```
