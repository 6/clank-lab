# A quasilinear bound for positive roots of p-adic circuit systems

[![Checks](https://github.com/6/clank-lab/actions/workflows/padic-circuit-roots.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/padic-circuit-roots.yml)

A [p-adic number](https://en.wikipedia.org/wiki/P-adic_number) has a leading nonzero digit. An equation can have enormous degree even when it has just a few terms. In 2007 J. Maurice Rojas asked how many solutions a sparse system can have when every coordinate starts with the digit one. For $n$ equations in $n$ variables using $n+2$ distinct monomials in total, Phillipson and Rojas constructed examples with $n+1$ such nonsingular solutions. We bound their number for every odd prime and all choices of exponents and coefficients. For primes at least $n+1$, the upper bound is $512(n+1)$. For all odd primes together, it grows at most as $n$ times a logarithm of $n$.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24721535](https://doi.org/10.5281/zenodo.24721535)

## Abstract

For every odd prime $p$, a square system of $n$ Laurent polynomials over the $p$-adic rationals with $n+2$ distinct exponent vectors has at most $256(n+1)(1+\lfloor\log_p(2n+2)\rfloor)$ nonsingular roots whose coordinates all have leading digit one. The bound is uniform in the exponents and coefficients. For $p\ge n+1$ it is linear in $n$, matching the order of the lower bound of Phillipson and Rojas. Goldstein, Rojas, Stone and Vera stated the sharper bound $2n+2$ for these primes under restrictions on the coefficients and their reductions. Goldstein proved $2n+2$ for a class with pairwise distinct reductions in his dissertation. Our theorem answers their 2025 question asking for a bound without these restrictions. Together with the known real and complex bounds, our result proves the $k=2$ case of the Local Fewnomial Conjecture, posed by Rojas in 2007. The logarithmic derivative of a one-variable rational function bounds how many $p$-adic disks can contain roots and how many roots each such disk contains. The $p$-adic upper bound is formalized in Lean.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run these commands from this result's directory.

```sh
cd lean
lake exe cache get
lake build
```

Allow time for the initial Lean and mathlib download. With the dependencies cached, the proof and both examples build in about a minute. The [challenge file](lean/Challenge.lean) displays the phase condition, Jacobian condition, root count and supremum in Lean.

## Credits

J. Maurice Rojas posed the Local Fewnomial Conjecture in 2007. Kaitlyn Phillipson and Rojas stated it over the real numbers, the complex numbers and the odd-prime p-adic fields, and constructed systems with $n+1$ positive nonsingular roots. Rojas's earlier arithmetic Descartes rule supplies the comparison with general bounds. Joshua Goldstein, Rojas, Henry Stone and Arnaldo Vera stated a smaller upper bound with restrictions on the Gale factors and asked for an unrestricted estimate. Goldstein's dissertation treated pairwise distinct reductions. [Phillipson and Rojas](https://arxiv.org/abs/1011.4128) · [Goldstein, Rojas, Stone and Vera](https://doi.org/10.1145/3832046.3832061) · [Goldstein](https://hdl.handle.net/1969.1/1612679)

Frédéric Bihan proved the sharp positive real circuit bound. Benoît Bertrand, Bihan and Frank Sottile bounded all real roots on primitive circuits. Martín Avendaño and Teresa Krick analyzed trinomials, and Avendaño and Ashraf Ibrahim counted roots of regular systems. The formalization uses Lean and mathlib's p-adic, polynomial and matrix libraries. OpenAI models wrote the argument, formalization and paper under the author's direction. Anthropic models reviewed the mathematical statement and proof. [Further credits and checks](checks/README.md)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPadicCircuitRoots2026,
  author       = {Graham, Peter},
  title        = {{A quasilinear bound for positive roots of p-adic circuit systems}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/padic-circuit-roots-v1/results/padic-circuit-roots}},
  doi          = {10.5281/zenodo.24721535}
}
```
