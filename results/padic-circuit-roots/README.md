# A quasilinear bound for positive roots of p-adic circuit systems

[![Checks](https://github.com/6/clank-lab/actions/workflows/padic-circuit-roots.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/padic-circuit-roots.yml)

A [p-adic number](https://en.wikipedia.org/wiki/P-adic_number) has a leading nonzero digit. An equation can have enormous degree even when it has just a few terms. In 2007 J. Maurice Rojas asked how many solutions a sparse system can have when every coordinate starts with the digit one. For $n$ equations in $n$ variables using $n+2$ distinct monomials in total, Phillipson and Rojas constructed examples with $n+1$ such nonsingular solutions. We bound their number for every odd prime and all choices of exponents and coefficients. For primes at least $n+1$, the upper bound is $512(n+1)$. For every odd prime it is $768(n+1)$ while $n$ is below about $1.8\cdot10^{40}$, and in general it grows at most as $n$ times the [iterated logarithm](https://en.wikipedia.org/wiki/Iterated_logarithm) of $n$, a function that grows more slowly than any number of repeated logarithms. Whether a bound linear in $n$ holds for all odd primes at once remains open. Over the 2-adic numbers the same count, multiplied by a power of two that the exponents determine, bounds all nonsingular roots.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24750633](https://doi.org/10.5281/zenodo.24750633)

## Abstract

Rojas's Local Fewnomial Conjecture (2007) predicts, for each fixed excess $k$ of monomials over variables, bounds polynomial in the dimension $n$ on the nonsingular roots with all coordinates of phase one, uniformly over the real, complex and odd-prime $p$-adic fields. Over $\mathbb{Q}_p$ phase one means leading $p$-adic digit $1$, and we call such roots positive. For $n$ polynomials in $n$ variables with $n+2$ monomials in total and every odd prime $p$, we prove that the number of positive nonsingular roots in $\mathbb{Q}_p^n$ is $`O(n\log^{*} n)`$ uniformly in $p$, and at most $512(n+1)$ for $p\ge n+1$; with the real and complex cases it gives the conjectured bounds for $k=2$. The proof reduces the system to one equation on a line, limits the residue disks that can contain roots by $p$-adic divisibility, and bounds the roots in each disk. Phillipson and Rojas constructed $n+1$ roots, and a linear bound uniform in $p$ remains open. The general bound stated earlier is $(Cn)^n$, and the bound $2n+2$ of Goldstein, Rojas, Stone and Vera for odd $p\ge n+1$ needs hypotheses on the coefficients. Over $\mathbb{Q}_2$ an exponential factor is needed and suffices. Lean checks the explicit bound behind these estimates, stated through a recurrence; the $`O(n\log^{*} n)`$ form is derived outside Lean.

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

J. Maurice Rojas posed the Local Fewnomial Conjecture in 2007. Kaitlyn Phillipson and Rojas stated it over the real numbers, the complex numbers and the odd-prime p-adic fields, and constructed systems with $n+1$ positive nonsingular roots. Rojas's earlier arithmetic Descartes rule states the general bound used for comparison. Rojas had proved finiteness over the p-adic numbers from results of Jan Denef and Lou van den Dries and of Leonard Lipshitz. Joshua Goldstein, Rojas, Henry Stone and Arnaldo Vera reduced circuit systems to one variable by the Gale duality of Bihan and Frank Sottile, proved a smaller upper bound for odd primes at least $n+1$ under two hypotheses on the Gale factors, building on Rojas and Yuyu Zhu's p-adic root counting for trinomials, and wrote that in future work they hope to remove these hypotheses and give an explicit upper bound. Goldstein's dissertation proved such a bound for odd primes larger than the dimension under further conditions. Zhu proved that a trinomial has at most four 3-adic roots with leading digit one, and Leann Kopp, Natalie Randall, Rojas and Zhu had already studied the trinomial with four. Their announced full version, also presented in Rojas's August 2025 talk, may overlap with this work. Hendrik Lenstra proved that a trinomial has at most six roots in the 2-adic numbers, and six occur; with this, a lower bound of Phillipson and Rojas shows that an exponential factor is needed there. [Phillipson and Rojas](https://arxiv.org/abs/1011.4128) · [Goldstein, Rojas, Stone and Vera](https://doi.org/10.1145/3832046.3832061) · [Goldstein](https://hdl.handle.net/1969.1/1612679) · [Rojas and Zhu](https://arxiv.org/abs/2107.09173) · [Zhu](https://hdl.handle.net/1969.1/191953) · [Kopp, Randall, Rojas and Zhu](https://doi.org/10.1090/mcom/3431) · [Lenstra](https://hdl.handle.net/1887/2155)

Frédéric Bihan proved the sharp positive real circuit bound and first constructed real circuit systems attaining it. Benoît Bertrand, Bihan and Frank Sottile bounded all real roots of generic systems on primitive circuits. Martín Avendaño and Teresa Krick analyzed trinomials, and Avendaño and Ashraf Ibrahim counted roots of regular systems. The formalization uses Lean and mathlib's p-adic, polynomial and matrix libraries. OpenAI models wrote the first argument, formalization and paper under the author's direction, and Anthropic models reviewed them. Anthropic models wrote the iterated-logarithm count, its formalization and the 2-adic corollary. [Bihan and Sottile](https://doi.org/10.17323/1609-4514-2007-7-3-387-407) · [Further credits and checks](checks/README.md)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPadicCircuitRoots2026,
  author       = {Graham, Peter},
  title        = {{A quasilinear bound for positive roots of p-adic circuit systems}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/padic-circuit-roots-v2/results/padic-circuit-roots}},
  doi          = {10.5281/zenodo.24750633}
}
```
