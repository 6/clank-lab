# Further credits

J. Maurice Rojas's arithmetic Descartes rule, Theorem 1 (2004), states an upper bound for geometrically isolated roots. The p-adic row of §1.2 in Phillipson and Rojas (2013) gives its order for a fixed number of excess monomials. Their Theorems 1.5 and 1.6 supply the lower examples, and Theorem 1.10 identifies the complex phase-one supremum with the real one. The improvements proved here concern the multivariate p-adic upper bound. Theorems 1.2(2),(3) and 1.5 of Phillipson and Rojas give $`Y_{\mathbb{Q}_2}(n,2)\ge 3\cdot 2^n`$, which shows that an exponential factor is needed over the 2-adic numbers, and their Proposition 5.1 relates counts of positive roots to counts of all torus roots. [Rojas](https://rojas-mathcs.github.io/ex.pdf) · [Phillipson and Rojas](https://rojas-mathcs.github.io/l.pdf)

Theorem 1.5 of Joshua Goldstein, J. Maurice Rojas, Henry Stone and Arnaldo Vera states $2n+2$ for primes at least $n+1$ when the Gale coefficients are nonzero and numerator and denominator centers have disjoint reductions. Their Example 1.7 gives a trinomial with four positive roots at the prime three. Their ISSAC 2025 poster was published online on August 18, 2026. On page 3 it states: "In future work, we hope to remove Hypotheses (a) and (b) and at last give an explicit upper bound for $`N_p^{n+2,n}`$, at least for $p\ge n+1$." Rojas's talk at Number Theory Down Under, August 25–29, 2025, announced "the first explicit upper bounds for the number of isolated roots (over Q_p) of n by n systems having a total of n + 2 distinct exponent vectors", joint with Goldstein, Stone and Vera. [Talk abstracts](https://www.math.canterbury.ac.nz/~f.voloch/Pdfs/Abstracts.pdf) Theorem 2.3.10 of Goldstein's May 2026 dissertation requires a nondegenerate circuit, nonzero maximal coefficient minors, pairwise distinct Gale ratios modulo the prime and a prime larger than the dimension. [Poster paper](https://doi.org/10.1145/3832046.3832061) · [Dissertation](https://hdl.handle.net/1969.1/1612679)

Bihan's Theorem A proves the sharp bound on positive solutions for generic real circuit systems. Bihan's Theorem B bounds real solutions with a factor $`2^{n-\mathrm{rk}}`$ set by the rank modulo 2 of the circuit, the same kind of factor as in the 2-adic corollary. Nonsingular positive solutions persist under small perturbations. Bertrand, Bihan and Sottile bounded all real solutions on primitive circuits. Phillipson and Rojas also record the positive upper bound in §1.2. Avendaño and Krick's Theorem 1.4, Example 1.5 and Theorem 1.6 underlie the univariate comparisons in Phillipson and Rojas, Theorem 1.2. Avendaño and Ibrahim's Theorem 1.1 bounds roots of regular systems. Their exact formula uses Corollary 3.13 and Proposition 4.4. [Bertrand, Bihan and Sottile](https://arxiv.org/abs/math/0502051) · [Bihan](https://doi.org/10.1112/jlms/jdl013) · [Avendaño and Krick](https://arxiv.org/abs/1008.4808) · [Avendaño and Ibrahim](https://arxiv.org/abs/1107.1162)

Koiran, Portier and Rojas bound the number of valuation vectors for finite circuit systems with support in general position in Theorem 1.10(2). For two products of powers of linear factors, Corollary 1.5 bounds valuations and multiplicities when the lower Newton hulls have no common vertex. The disk count in the present paper allows coincident Newton vertices. [Koiran, Portier and Rojas](https://arxiv.org/abs/1309.0486)

The disk count uses classical tools of p-adic analysis: the growth modulus and valuation polygon of power and Laurent series and the p-adic Rolle theorem, in Chapter 6 (§§1.4, 1.6, 1.7 and 2.4) of Alain M. Robert's *A Course in p-adic Analysis* (2000). [Robert](https://doi.org/10.1007/978-1-4757-3254-2)

## Formal checks

The [challenge](../lean/Challenge.lean) builds against the pinned Lean and mathlib versions in the Lake project. It checks the finite root set with the iterated-logarithm constant (`CircuitChallenge.bound_window`, Theorem 1 of the paper), the bounds $512(n+1)$ for primes at least $n+1$ and $768(n+1)$ when $2n+2<3^{85}$, the tower form, the earlier logarithmic bound (`CircuitChallenge.bound`) and the supremum inequality. The guarded axiom reports permit propositional extensionality, classical choice and quotient soundness. The phase-one examples use a quadratic with roots $1,4$ over the 3-adic rationals and a two-variable system whose first coordinates are $1,3,9$. The written deduction for the real and complex fields uses the cited theorems.

The inequality between the window count and the base-2 iterated logarithm, the sharper constant of the paper's Appendix A and the 2-adic corollary are written proofs and are not formalized.

An export of the headline theorems and their dependencies (lean4export v4.34.0, 38,190 declarations) was replayed with the independent kernel nanoda (nanoda_lib commit 68d5ca9db226849b41a6fff59d796ff19d0a8840), permitting only the three axioms above; it reported no type-checking errors. A control theorem using an added axiom was rejected.

## Rebuilding the paper

From the paper directory, run the following commands with pdfLaTeX, Latin Modern and the packages listed in the TeX source. The distributed PDF was typeset with TeX Live 2025.

```sh
export SOURCE_DATE_EPOCH=1796083200 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -interaction=batchmode paper.tex
pdflatex -halt-on-error -interaction=batchmode paper.tex
pdflatex -halt-on-error -interaction=batchmode paper.tex
```
