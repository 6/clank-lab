# Stump's conjecture on determinantal diagonal coinvariants fails for $G_4$ and $H_3$

[![Checks](https://github.com/6/clank-lab/actions/workflows/stump-diagonal-catalan.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/stump-diagonal-catalan.yml)

A finite [complex reflection group](https://en.wikipedia.org/wiki/Complex_reflection_group) $W$ acts diagonally on polynomials in two sets of variables, and quotienting by positive-degree invariants produces its diagonal coinvariant ring. In 2008–2009 (published 2010), Christian Stump defined generalized $m$-diagonal coinvariants $\mathrm{DR}^{(m)}(W)$ and conjectured that for every well-generated group $W$ and positive integer $m$, the determinantal component $M^{(m)}(W) = e_\varepsilon \mathrm{DR}^{(m)}(W)$ has dimension equal to the $W$-[Fuss–Catalan number](https://en.wikipedia.org/wiki/Fuss%E2%80%93Catalan_number) $\mathrm{Cat}^{(m)}(W)$ (Conjecture 2; preprint Conjecture 3.4) and shifted $q, q^{-1}$-specializations equal to the $q$-Fuss–Catalan polynomial (hence palindromic; Conjecture 3, preprint Conjecture 3.9), together with a kernel-freeness conjecture for real reflection groups (Conjecture 5; preprint Conjecture 4.7, building on Mark Haiman's type $A$ theorems and real $m = 1$ Conjecture 7.2.5 and Proposition 7.2.6).

We disprove the universal Conjectures 2 and 3 via two explicit counterexamples and, under the explicit rational Cherednik surjection and character hypotheses of Stump's Theorems 9 and 10 stated below, also refute Conjecture 5 at $m = 2$. For the exceptional complex reflection group $G_4$ at $m = 1$, we prove the exact dimension $\dim M^{(1)}(G_4) = 6$ against $\mathrm{Cat}^{(1)}(G_4) = 5$ and exact bigraded Hilbert series $t^4 + q^2 t^2 + q^2 t^4 + q^3 t + q^5 t + q^8$, sharpening Stephen Griffeth's lower bound of $5$ and breaking palindromy with a single $+q^2$ excess term in the $q^4$-shifted specialization. For the real icosahedral group $H_3$ at $m = 2$, we exhibit an explicit $145$-dimensional $\mathrm{SL}_2(\mathbb{C})$-submodule of $M^{(2)}(H_3)$ against $\mathrm{Cat}^{(2)}(H_3) = 143$ (a lower bound only); this submodule's $q^{30}$-shifted specialization has exact symmetric excess $q^{28} + q^{32}$ over the predicted $q$-Fuss–Catalan polynomial, so the full module $M^{(2)}(H_3)$ exceeds it by at least $q^{28} + q^{32}$. For real $H_3$, $q, t$-symmetry gives Laurent symmetry about $q^{30}$ and pure-invariant support with the attained endpoints gives polynomial palindromy on $[0, 60]$, so of the two examples palindromy fails only for $G_4$. The full bigraded character of $M^{(2)}(H_3)$ remains unknown. Assuming for $H_3$ at $m = 2$ the bigraded $H_3$-equivariant (hence $(a-b)$-graded) surjection $\mathrm{DR}^{(2)}(H_3) \otimes \varepsilon \twoheadrightarrow \mathrm{gr}(L^{(2)})$ and exact $(a-b)$-graded trivial image character stated in Stump's Theorems 9 and 10, this forces at least two copies of the trivial representation, in difference degrees $\pm 2$, into the kernel, refuting Conjecture 5 at $m = 2$. These examples leave Haiman's type $A$ theorems, real $m = 1$ cases, and crystallographic Weyl-group cases untouched.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25328740](https://doi.org/10.5281/zenodo.25328740)

## Abstract

We disprove Christian Stump's universal Fuß–Catalan dimension and specialization conjectures for the determinantal component $M^{(m)}(W) = e_\varepsilon \mathrm{DR}^{(m)}(W)$ of the generalized diagonal coinvariants of well-generated complex reflection groups, via both a non-real rank-two group at $m = 1$ and a real rank-three group at $m = 2$. For the exceptional complex reflection group $G_4$ at $m = 1$, we determine the exact dimension $\dim M^{(1)}(G_4) = 6 > 5 = \mathrm{Cat}^{(1)}(G_4)$ and exact bigraded Hilbert series $t^4 + q^2 t^2 + q^2 t^4 + q^3 t + q^5 t + q^8$, whose $q^4$-shifted specialization equals $[10]_q [12]_q / ([4]_q [6]_q) + q^2$, breaking palindromy and sharpening Stephen Griffeth's lower bound of $5$. For the real icosahedral group $H_3$ at $m = 2$, we exhibit an explicit $145$-dimensional $\mathrm{SL}_2(\mathbb{C})$-submodule of $M^{(2)}(H_3)$ against $\mathrm{Cat}^{(2)}(H_3) = 143$; this submodule's $q^{30}$-shifted specialization has exact symmetric excess $q^{28} + q^{32}$ over the predicted $q$-Fuß–Catalan polynomial (so the full module $M^{(2)}(H_3)$ exceeds it by at least $q^{28} + q^{32}$), while $q, t$-symmetry gives Laurent symmetry about $q^{30}$ and pure-invariant support with the attained endpoints gives polynomial palindromy on $[0, 60]$, leaving $G_4$ as the only failure of palindromy here. The full bigraded character of $M^{(2)}(H_3)$ remains unknown. Assuming for $H_3$ at $m = 2$ the bigraded $H_3$-equivariant (hence $(a-b)$-graded) surjection $\mathrm{DR}^{(2)}(H_3) \otimes \varepsilon \twoheadrightarrow \mathrm{gr}(L^{(2)})$ and exact $(a-b)$-graded trivial image character stated in Stump's Theorems 9 and 10, this forces at least two copies of the trivial representation, in difference degrees $\pm 2$, into the kernel, refuting Stump's kernel-freeness conjecture at $m = 2$ while leaving Mark Haiman's type $A$ theorems and real $m = 1$ conjectures untouched. The finite numerical bounds for both groups (via character orthogonality, direct ideal ranks, orbit-sum ranks, and certified evaluation ranks) are verified by two separate exact-arithmetic algorithms each, while one program checks the nonvanishing of the nine named icosahedral transvectants modulo the denominator space; the algebraic bridges are proved in writing.

This work has not yet been reviewed by experts. The proofs, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Python 3 with only the standard library (no third-party packages) runs the entire verification suite in about seven seconds on one core:

```sh
sh checks/verify.sh
```

The finite numerical bounds for both examples are verified by two separate exact-arithmetic algorithms each: for $G_4$, character orthogonality with evaluated orbit-sum upper bounds over $\mathbb{Z}[\zeta]$ and direct ideal-rank increments over $\mathbb{Q}(\zeta)$ both check all $81$ bidegrees in $`\{0,\dots,8\}^2`$ (while the direct ideal-rank script alone also checks full rank at the pure degree $9$ boundaries); for $H_3$, certified Reynolds evaluation ranks over $\mathbb{Z}[\varphi]$ and rationalized icosahedral axis products over $\mathbb{Z}$ both check the nine weight bounds. In addition, the axis script alone checks over $\mathbb{Z}$ that each of the nine named transvectants $H(i,j,k)$ increases the evaluated denominator rank by $1$ (proving nonvanishing modulo $B_+ D^2$); a fifth script checks the cleared-denominator $q$-polynomial specializations; the character script runs a built-in self-test confirming that its elimination routine rejects duplicate and scalar-multiple columns; and the runner performs negative corruption tests on both certificates. The algebraic bridges (Reynolds reduction, regular-sequence cutoff, $E H(i,j,k) = 0$, $\mathrm{SL}_2(\mathbb{C})$ semisimplicity, and the conditional kernel deduction) are proved in writing in the paper and are not formally checked in a proof assistant.

## Credits

Christian Stump ([Journal of Algebraic Combinatorics, 2010](https://doi.org/10.1007/s10801-009-0205-0); [arXiv:0901.1574](https://arxiv.org/abs/0901.1574)) defined the generalized diagonal coinvariants $\mathrm{DR}^{(m)}(W)$, proved the dihedral and cyclic cases, and posed Conjectures 2, 3, and 5 (preprint Conjectures 3.4, 3.9, and 4.7), and first stated the dimension and one-shift specialization conjectures in a 2008 extended abstract ([arXiv:0806.2936](https://arxiv.org/abs/0806.2936), Conjectures 3.10 and 3.11). Stephen Griffeth ([Algebra & Number Theory, 2023, §1E](https://doi.org/10.2140/ant.2023.17.2033)) constructed a rational Cherednik algebra quotient establishing the lower bound $\dim M^{(1)}(W) \ge \mathrm{Cat}^{(1)}(W)$ (at least $5$ for $G_4$) for $G(r, 1, n)$ and for primitive complex reflection groups containing reflections of order greater than $2$.

The diagonal coinvariant program originates with Mark Haiman (1994, 2002, 2003), who proved the type $A$ theorems via the Hilbert scheme of points in the plane and posed Conjecture 7.2.5 and proved Proposition 7.2.6 for real groups at $m = 1$. Iain Gordon (2003) and Iain Gordon and Stephen Griffeth (2012) developed the rational Cherednik algebra quotients (for Weyl groups in Gordon 2003) and complex $q, t$-Catalan theory, Yuri Berest, Pavel Etingof, and Victor Ginzburg (2003) proved the spherical Cherednik Hilbert series formula for finite Coxeter groups, and David Bessis (2015) and David Bessis and Victor Reiner (2011) studied the well-generated $W$-Fuss–Catalan numbers and their $q$-analogues. All computations use exact arithmetic in standard-library Python.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamStumpDiagonalCatalan2026,
  author = {Graham, Peter},
  title = {{Stump's conjecture on determinantal diagonal coinvariants fails for G4 and H3}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/stump-diagonal-catalan-v1/results/stump-diagonal-catalan}},
  doi          = {10.5281/zenodo.25328740}
}
```
