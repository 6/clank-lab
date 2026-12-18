# Stump's conjecture on determinantal diagonal coinvariants fails for $G_4$ and $H_3$

[![Checks](https://github.com/6/clank-lab/actions/workflows/stump-diagonal-catalan.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/stump-diagonal-catalan.yml)

A finite [complex reflection group](https://en.wikipedia.org/wiki/Complex_reflection_group) $W$ acts diagonally on polynomials in two sets of variables, and quotienting by positive-degree invariants produces its diagonal coinvariant ring. In 2008–2009 (published 2010), Christian Stump defined generalized $m$-diagonal coinvariants $\mathrm{DR}^{(m)}(W)$ and conjectured that for every well-generated group $W$ and positive integer $m$, the determinantal component $M^{(m)}(W) = e_\varepsilon \mathrm{DR}^{(m)}(W)$ has dimension equal to the $W$-[Fuss–Catalan number](https://en.wikipedia.org/wiki/Fuss%E2%80%93Catalan_number) $\mathrm{Cat}^{(m)}(W)$ (Conjecture 2; preprint Conjecture 3.4) and shifted $q, q^{-1}$-specializations equal to the $q$-Fuss–Catalan polynomial (hence palindromic; Conjecture 3, preprint Conjecture 3.9), together with a kernel-freeness conjecture for real reflection groups (Conjecture 5; preprint Conjecture 4.7, building on Mark Haiman's type $A$ theorems and real $m = 1$ Conjecture 7.2.5 and Proposition 7.2.6).

We disprove the universal Conjectures 2 and 3 via two explicit counterexamples and, under the explicit rational Cherednik surjection and character hypotheses of Stump's Theorems 9 and 10 stated below, also refute Conjecture 5 at $m = 2$. For the exceptional complex reflection group $G_4$ at $m = 1$, we prove the exact dimension $\dim M^{(1)}(G_4) = 6$ against $\mathrm{Cat}^{(1)}(G_4) = 5$ and exact bigraded Hilbert series $t^4 + q^2 t^2 + q^2 t^4 + q^3 t + q^5 t + q^8$, sharpening Stephen Griffeth's lower bound of $5$ and breaking palindromy with a single $+q^2$ excess term in the $q^4$-shifted specialization. For the real icosahedral group $H_3$ at $m = 2$, we exhibit an explicit $145$-dimensional $\mathrm{SL}_2(\mathbb{C})$-submodule of $M^{(2)}(H_3)$ against $\mathrm{Cat}^{(2)}(H_3) = 143$ (a lower bound only); this submodule's $q^{30}$-shifted specialization has exact symmetric excess $q^{28} + q^{32}$ over the predicted $q$-Fuss–Catalan polynomial, so the full module $M^{(2)}(H_3)$ exceeds it by at least $q^{28} + q^{32}$. For real $H_3$, $q, t$-symmetry gives Laurent symmetry about $q^{30}$ and pure-invariant support with the attained endpoints gives polynomial palindromy on $[0, 60]$, so of the two examples palindromy fails only for $G_4$. The full bigraded character of $M^{(2)}(H_3)$ remains unknown. Assuming for $H_3$ at $m = 2$ the bigraded $H_3$-equivariant (hence $(a-b)$-graded) surjection $\mathrm{DR}^{(2)}(H_3) \otimes \varepsilon \twoheadrightarrow \mathrm{gr}(L^{(2)})$ and exact $(a-b)$-graded trivial image character stated in Stump's Theorems 9 and 10, this forces at least two copies of the trivial representation, in difference degrees $\pm 2$, into the kernel, refuting Conjecture 5 at $m = 2$. These examples leave Haiman's type $A$ theorems, real $m = 1$ cases, and crystallographic Weyl-group cases untouched.

Written proof, with Reynolds reductions and G4 theorem checked in Lean; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25378248](https://doi.org/10.5281/zenodo.25378248)

## Abstract

Stump conjectured that the determinant-isotypic component of the generalized diagonal coinvariants of a well-generated complex reflection group $W$ has dimension $\mathrm{Cat}^{(m)}(W)$ and $q$-Fuss–Catalan shifted specialization, extending Haiman's theorem for symmetric groups. We show both conjectures fail for $G_4$ at $m = 1$, where the dimension is $6$ rather than $5$, and compute its exact bigraded Hilbert series; its $q^4$-shifted specialization is not palindromic. Both also fail for the real icosahedral group $H_3$ at $m = 2$, where we exhibit a $145$-dimensional submodule against $\mathrm{Cat}^{(2)}(H_3) = 143$ with excess $q^{28} + q^{32}$. Assuming Stump's rational Cherednik surjection and character theorems for $H_3$ at $m = 2$, this submodule forces at least two trivial summands into the kernel, refuting his conjecture that the kernel contains no trivial representation. The Reynolds reductions and explicit $G_4$ result are checked in Lean 4; the $H_3$ computations are checked by exact-arithmetic programs.

This work has not yet been reviewed by experts. The proofs, Lean formalization, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Python 3 with only the standard library (no third-party packages) runs the entire verification suite in about seven seconds on one core:

```sh
sh checks/verify.sh
```

The finite numerical bounds for both examples are verified by two separate exact-arithmetic algorithms each: for $G_4$, character orthogonality with evaluated orbit-sum upper bounds over $\mathbb{Z}[\zeta]$ and direct ideal-rank increments over $\mathbb{Q}(\zeta)$ both check all $81$ bidegrees in $`\{0,\dots,8\}^2`$ (while the direct ideal-rank script alone also checks full rank at the pure degree $9$ boundaries); for $H_3$, certified Reynolds evaluation ranks over $\mathbb{Z}[\varphi]$ and rationalized icosahedral axis products over $\mathbb{Z}$ both check the nine weight bounds. In addition, the axis script alone checks over $\mathbb{Z}$ that each of the nine named transvectants $\tau(i,j,k)$ increases the evaluated rank of $`B_+ D^2`$ by $1$ (proving nonvanishing modulo $`B_+ D^2`$); a fifth script checks the cleared-denominator $q$-polynomial specializations; the character script runs a built-in self-test confirming that its elimination routine rejects duplicate and scalar-multiple columns; and the runner performs negative corruption tests on both certificates.

Separately, the Lean 4 formalization under [`lean/`](lean/) (Lean 4.34.0 and Mathlib, zero `sorry`, zero `native_decide`, using only `propext`, `Classical.choice`, and `Quot.sound`, verified by `#guard_msgs in #print axioms` in [`lean/Challenge.lean`](lean/Challenge.lean)) checks Lemma 2(a)–(b), Proposition 3 (including the degree-9 cutoff and kernel-checked mod-1009 upper bounds), and Theorem 1(a) (order $24$, irreducibility, degrees $4, 6$, $h = 6$, $N = 8$, $`N^* = 4`$, exact dimension $6$, exact bigraded Hilbert series, both shifted specializations, and non-palindromy):

```sh
cd lean && lake exe cache get && lake build
```

The following six steps are proved in writing (not machine-checked in a proof assistant), with the finite $H_3$ computations verified by the exact-arithmetic Python scripts above:

- Theorem 1(b) (`thm:main(ii)`): $145$-dimensional $`\mathrm{SL}_2(\mathbb{C})`$-submodule of $M^{(2)}(H_3)$ and shifted excess $q^{28} + q^{32}$.
- Theorem 1(c) (`thm:main(iii)`): conditional $H_3$ kernel of dimension at least $2$ in difference degrees $\pm 2$.
- Proposition 4(a) (`prop:h3(i)`): nine $H_3$ weight multiplicity lower bounds and the $`\mathrm{SL}_2(\mathbb{C})`$ unimodality dimension bound $\ge 145$.
- Proposition 4(b) (`prop:h3(ii)`): nonvanishing of the nine explicit highest-weight transvectants $\tau(i,j,k)$ modulo $`B_+ D^2`$ and the explicit $145$-dimensional direct sum.
- Corollary 1 (`cor:h3-palindromy`): palindromy of the full $q^{30}$-shifted specialization for $H_3$ on $[0, 60]$.
- Proposition 5 (`prop:g4-id`): primitivity and Shephard–Todd classification identification of $G_4$.

## Credits

Christian Stump ([Journal of Algebraic Combinatorics, 2010](https://doi.org/10.1007/s10801-009-0205-0); [arXiv:0901.1574](https://arxiv.org/abs/0901.1574)) defined the generalized diagonal coinvariants $\mathrm{DR}^{(m)}(W)$, proved the dihedral and cyclic cases, and posed Conjectures 2, 3, and 5 (preprint Conjectures 3.4, 3.9, and 4.7), and first stated the dimension and one-shift specialization conjectures in a 2008 extended abstract ([arXiv:0806.2936](https://arxiv.org/abs/0806.2936), Conjectures 3.10 and 3.11). Stephen Griffeth ([Algebra & Number Theory, 2023, §1E](https://doi.org/10.2140/ant.2023.17.2033)) constructed a rational Cherednik algebra quotient establishing the lower bound $\dim M^{(1)}(W) \ge \mathrm{Cat}^{(1)}(W)$ (at least $5$ for $G_4$) for $G(r, 1, n)$ and for primitive complex reflection groups containing reflections of order greater than $2$.

The diagonal coinvariant program originates with Mark Haiman (1994, 2002, 2003), who proved the type $A$ theorems via the Hilbert scheme of points in the plane and posed Conjecture 7.2.5 and proved Proposition 7.2.6 for real groups at $m = 1$. Iain Gordon (2003) and Iain Gordon and Stephen Griffeth (2012) developed the rational Cherednik algebra quotients (for Weyl groups in Gordon 2003) and complex $q, t$-Catalan theory; Yuri Berest, Pavel Etingof, and Victor Ginzburg (2003) proved the spherical Cherednik Hilbert series formula for finite Coxeter groups; David Bessis (2015) and David Bessis and Victor Reiner (2011) studied the well-generated $W$-Fuss–Catalan numbers and their $q$-analogues; and Alexei Oblomkov ([arXiv:2609.11691](https://arxiv.org/abs/2609.11691), Theorem 9.4) proved Stump's Conjectures 2, 3, and 5 for type $B_n$ and all sufficiently large $m$ (using Stump's surjection theorem as proved). All computations use exact arithmetic in standard-library Python and Lean 4.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamStumpDiagonalCatalan2026,
  author = {Graham, Peter},
  title = {{Stump's conjecture on determinantal diagonal coinvariants fails for G4 and H3}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/stump-diagonal-catalan-v2/results/stump-diagonal-catalan}},
  doi          = {10.5281/zenodo.25378248}
}
```
