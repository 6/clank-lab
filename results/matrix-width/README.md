# Waring-type width of polynomials on complex matrix algebras

[![Checks](https://github.com/6/clank-lab/actions/workflows/matrix-width.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/matrix-width.yml)

For a [matrix ring](https://en.wikipedia.org/wiki/Matrix_ring) $M_n(\mathbb{C})$ ($n \ge 2$), the matrix-algebra analog of [Waring's problem](https://en.wikipedia.org/wiki/Waring%27s_problem) asks for the least number $W(M_n(\mathbb{C}))$ (its Waring constant) such that, for every noncommutative polynomial $f$ over $\mathbb{C}$, every matrix in the linear span of $f(M_n(\mathbb{C}))$ is a sum of at most $W(M_n(\mathbb{C}))$ individually scaled values of $f$ (with inputs chosen anew for each term). Matej Brešar proved in 2020 that nine terms always suffice. Matej Brešar and Peter Šemrl's 2023 results lower this to five. Brešar and Šemrl asked in Question 4.4 whether linear combinations of three values suffice for all trace-zero matrices and in Question 4.6 whether linear combinations of five values can be lowered to four or three for full-span polynomials, and Brešar and Consuelo Martínez stated computing it as an open problem in their 2026 survey. Building on 2-central polynomials of Alexei Kanel-Belov, Sergey Malev, and Louis Rowen, William Crawley-Boevey's quiver criterion for sums in prescribed conjugacy classes, and Špela Špenko's trace polynomials (restating the Razmyslov–Formanek trace identity), we prove that $W(M_2(\mathbb{C})) = 2$, $W(M_n(\mathbb{C})) = 4$ when $n \ge 8$ and $M_n(\mathbb{C})$ admits a $2$-central (noncentral square-central) polynomial (condition $`P(n)`$), and $W(M_n(\mathbb{C})) = 3$ otherwise. Recalling from Kanel-Belov–Malev–Rowen and Brešar–Šemrl that $`P(n)`$ forces $n$ even, we establish the odd-factor reduction $P(2^a m) \iff P(2^a)$ for every $a \ge 1$ and odd $m \ge 1$ (extending Kanel-Belov–Malev–Rowen's tensor-product argument for the forward direction and proving the converse via a skew Laurent division algebra); together with our classification and Kanel-Belov–Malev–Rowen for $n = 2q$ and $n = 4q$ ($q$ odd), this gives $W(M_n(\mathbb{C})) = 3$ for odd $n \ge 3$ and for $n = 4, 6$, and $W(M_n(\mathbb{C})) = 4$ for every $n \ge 10$ with $n \equiv 2, 4, 6 \pmod 8$, while reducing every multiple of $8$ ($n = 2^a m$, $a \ge 3$, $m$ odd) to the open question $`P(2^a)`$. As corollaries, the sharp uniform width is $\sup_{n \ge 2} W(M_n(\mathbb{C})) = 4$ (attained at $n = 10$, since $`P(10)`$ holds by Kanel-Belov–Malev–Rowen), Question 4.4 of Brešar and Šemrl has a negative answer (counterexample at $n = 10$), and Question 4.6 has answer Yes for four terms at every $n \ge 2$ and No uniformly for three terms (three suffice exactly when $n < 8$ or $`P(n)`$ fails, with counterexamples at $n = 10$ both with and without a constant term).

Written proof, with the sharp bound checked in Lean, given five published theorems; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25343172](https://doi.org/10.5281/zenodo.25343172)

## Abstract

For $n\ge2$, the Waring constant $W(M_n(\mathbb{C}))$ is the least $h$ such that for every noncommutative polynomial $f$ over $\mathbb{C}$, each matrix in the linear span of its values is a sum of $h$ scaled values of $f$. Four suffice, and a $2$-central polynomial of Kanel-Belov, Malev, and Rowen requires four at $n=10$. Brešar and Šemrl asked whether three terms suffice for trace-zero matrices and whether four or three suffice for the whole algebra, and we show that three can fail in both settings. We use Crawley-Boevey's criterion to add conjugates, Špenko's trace identities to force three terms and traces of odd powers to force four. For Brešar and Martínez's problem we obtain $2$ for $n=2$, $4$ when $n\ge8$ admits a $2$-central polynomial, and $3$ otherwise, and reduce existence of $2$-central polynomials in even sizes to powers of two. The sharp uniform bound and its attainment at size ten are checked in Lean, given five published theorems.

This work has not yet been reviewed by experts. The proofs, Lean formalization, computations and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Requirements: Python 3 for the six-dimensional rational check, and Lean 4 with Lake for the formalization.

```sh
python3 checks/check_six.py
cd lean && lake exe cache get && lake build
```

The rational check verifies that three traceless involutions sum to the diagonal matrix with entries 1, −5, 1, 1, 1, 1. It takes under a second. The Lean build takes a few minutes once the Mathlib cache is available.

For any noncommutative polynomial over the complex numbers, every matrix in the span of its values on complex square matrices of size at least two is a complex linear combination of at most four values. Some cases at size ten require all four. This sharp bound is [checked in Lean](lean/Sharp.lean), given [these five published theorems](lean/README.md#five-published-inputs). Lean checks the implication from these five hypotheses. Comparing them with the published statements is a separate task.

Corollary 3(i) concerns complex matrices only. At size ten the proof starts with a homogeneous polynomial $g$ with zero constant term. Its full-span witness $1+g$ is neither homogeneous nor constant-free. The full classification by size and the reduction to powers of two still rely on written arguments.

## Credits

The trace-zero and full-span width questions were posed by Matej Brešar and Peter Šemrl, following Brešar's 2020 upper bound of nine terms; related span and fixed-polynomial width results are due to Brešar with Igor Klep and to Brešar with Jurij Volčič, respectively, and Brešar and Consuelo Martínez stated computing the per-size Waring constant as an open problem in their 2026 survey. The proof builds directly on 2-central polynomials of Alexei Kanel-Belov, Sergey Malev, and Louis Rowen, William Crawley-Boevey's quiver criterion for sums in prescribed conjugacy classes, and Špela Špenko's formulation of the Razmyslov–Formanek trace identity.

The remaining arguments use Amitsur's generic division algebra, Fillmore's prescribed-diagonal theorem, a finite trace-moment recurrence, explicit balanced-involution decompositions in small dimensions, and an iterated twisted Laurent series division algebra for the odd-factor reduction. Parts of the proof are formalized in Lean 4 with Mathlib, and the six-dimensional exceptional decomposition is checked in Python using exact rational arithmetic. Further credits, including Brešar and Šemrl's three-term theorem for $n \ge \deg f - 1$, are in [checks/README.md](checks/README.md#further-credits). Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamMatrixWidth2026,
  author = {Graham, Peter},
  title = {{Waring-type width of polynomials on complex matrix algebras}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/matrix-width-v2/results/matrix-width}},
  doi          = {10.5281/zenodo.25343172}
}
```
