# A quasilinear bound for positive roots of p-adic circuit systems

[![Checks](https://github.com/6/clank-lab/actions/workflows/padic-circuit-roots.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/padic-circuit-roots.yml)

A [p-adic number](https://en.wikipedia.org/wiki/P-adic_number) has a leading nonzero digit. An equation can have enormous degree even when it has just a few terms. In 2007 J. Maurice Rojas asked how many solutions a sparse system can have when every coordinate starts with the digit one. For $n$ equations in $n$ variables using $n+2$ distinct monomials in total, Phillipson and Rojas constructed examples with $n+1$ such nonsingular solutions. We bound their number for every odd prime and all choices of exponents and coefficients. For primes at least $n+1$, the upper bound is $512(n+1)$. For every odd prime it is $768(n+1)$ while $n$ is below about $1.8\cdot10^{40}$, and in general it grows at most as $n$ times the [iterated logarithm](https://en.wikipedia.org/wiki/Iterated_logarithm) of $n$, a function that grows more slowly than any number of repeated logarithms. Whether a bound linear in $n$ holds for all odd primes at once remains open. Over the 2-adic numbers the same count, multiplied by a power of two that the exponents determine, bounds all nonsingular roots.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24721535](https://doi.org/10.5281/zenodo.24721535)

## Abstract

Rojas's Local Fewnomial Conjecture (2007) predicts polynomial bounds, uniform over the real, complex and odd-prime $p$-adic fields, on the nonsingular roots of sparse systems with all coordinates of phase one. For $n$ polynomials in $n$ variables with $n+2$ monomials in total, we prove that over $\mathbb{Q}_p$, for every odd prime $p$, at most $256(n+1)(1+r)$ such roots exist, where $`r\le1+\log^{*}_2 n`$ (the iterated logarithm). This is at most $512(n+1)$ for $p\ge n+1$ and $768(n+1)$ when $2n+2<3^{85}$, against the earlier $(Cn)^n$ and the lower bound $n+1$ of Phillipson and Rojas; a linear bound uniform in $p$ remains open. Unlike the $2n+2$ bound of Goldstein, Rojas, Stone and Vera for $p\ge n+1$, ours needs no hypotheses on the coefficients. Over $\mathbb{Q}_2$ an extra power of $2$ appears, and a lower bound of Phillipson and Rojas shows that an exponential factor is needed. The bound for odd $p$ is formalized in Lean.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run these commands from this result's directory.

```sh
cd lean
lake exe cache get
lake build
```

Allow time for the initial Lean and mathlib download. With the dependencies cached, the proof and both examples build in a few minutes. The [challenge file](lean/Challenge.lean) displays the phase condition, Jacobian condition, root count with its iterated-logarithm constant, the earlier logarithmic count and the supremum in Lean.

## Credits

J. Maurice Rojas posed the Local Fewnomial Conjecture in 2007. Kaitlyn Phillipson and Rojas stated it over the real numbers, the complex numbers and the odd-prime p-adic fields, and constructed systems with $n+1$ positive nonsingular roots. Rojas's earlier arithmetic Descartes rule supplies the comparison with general bounds. Joshua Goldstein, Rojas, Henry Stone and Arnaldo Vera proved a smaller upper bound under two hypotheses on the Gale factors and wrote that in future work they hope to remove these hypotheses and give an explicit upper bound. Goldstein's dissertation treated pairwise distinct reductions. Their announced full version, also presented in Rojas's August 2025 talk, may overlap with this work. Phillipson and Rojas's lower bounds also show that an exponential factor is needed over the 2-adic numbers. [Phillipson and Rojas](https://arxiv.org/abs/1011.4128) · [Goldstein, Rojas, Stone and Vera](https://doi.org/10.1145/3832046.3832061) · [Goldstein](https://hdl.handle.net/1969.1/1612679)

Frédéric Bihan proved the sharp positive real circuit bound. Benoît Bertrand, Bihan and Frank Sottile bounded all real roots on primitive circuits. Martín Avendaño and Teresa Krick analyzed trinomials, and Avendaño and Ashraf Ibrahim counted roots of regular systems. The formalization uses Lean and mathlib's p-adic, polynomial and matrix libraries. OpenAI models wrote the first argument, formalization and paper under the author's direction, and Anthropic models reviewed them. Anthropic models wrote the iterated-logarithm count, its formalization and the 2-adic corollary. [Further credits and checks](checks/README.md)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPadicCircuitRoots2026,
  author       = {Graham, Peter},
  title        = {{A quasilinear bound for positive roots of p-adic circuit systems}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/padic-circuit-roots-v2/results/padic-circuit-roots}},
  doi          = {10.5281/zenodo.24721535}
}
```
