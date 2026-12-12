# Cyclic resultants of generic reciprocal polynomials

[![Checks](https://github.com/6/clank-lab/actions/workflows/sturmfels-zworski-cyclic-resultants.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/sturmfels-zworski-cyclic-resultants.yml)

A reciprocal polynomial has the same coefficients when read in reverse order. For each positive integer $n$, the cyclic resultant of order $n$ is the product of the polynomial’s values at the roots of unity of order dividing $n$. A monic reciprocal polynomial of degree $2g$ has $g$ free coefficients. We prove that its first $g+1$ cyclic resultants recover all of them, except when those coefficients satisfy a particular polynomial equation. Every polynomial outside that exceptional set is uniquely determined even among rivals inside it.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25133531](https://doi.org/10.5281/zenodo.25133531)

## Abstract

A generic monic reciprocal polynomial of degree $2g$ over an algebraically closed field of characteristic zero is determined among all monic reciprocal polynomials of that degree by its first $g+1$ cyclic resultants. Hillar and Levine proved generic recovery with $2\cdot 3^g$ cyclic resultants. The bound $g+1$ is the prediction of Sturmfels and Zworski in the generic formulation stated by Chidambaram and Keller. Writing $f(X)=X^g h(X+X^{-1})$ expresses the resultants through products of values of $h$ at traces $\zeta+\zeta^{-1}$ of roots of unity. We perturb a polynomial $h$ that vanishes at one chosen trace for each order $2,\ldots,g+1$. A valuation argument and a density argument give uniqueness on a nonempty Zariski-open set of coefficients. Lean checks the theorem using Mathlib's resultant of $f$ and $X^n-1$.

This work has not yet been reviewed by experts. The proof, Lean formalization, verification code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean with [elan](https://github.com/leanprover/elan). The first build downloads the pinned toolchain and Mathlib dependencies. Allow several minutes after the download and about 8 GB of memory for a clean build.

```sh
cd lean
lake exe cache get
lake build
```

[Lean details](lean/README.md) explain the formal theorem and [the kernel replay](checks/README.md) checks the exported proof with Nanoda.

## Credits

Bernd Sturmfels and Maciej Zworski predicted recovery from $g+1$ cyclic resultants. Christopher J. Hillar and Lionel Levine recorded the conjecture and gave an earlier finite bound for generic recovery. Shiva Chidambaram and Timo Keller stated the generic problem explicitly and proved recovery from the first $g$ point counts for $g$-dimensional abelian varieties over sufficiently large finite fields. Abhinav Kumar pointed out the obstruction from a root at $1$, and David E. Speyer clarified that the prediction concerns generic roots. [Hillar–Levine](https://doi.org/10.1090/S0002-9939-06-08672-2) · [Chidambaram–Keller, v2, p. 2 and Theorem 1.1](https://arxiv.org/pdf/2606.28989v2) · [Kumar's comment](https://mathoverflow.net/questions/66084/open-problems-with-monetary-rewards#comment265318_66137) · [Speyer's reply](https://mathoverflow.net/questions/66084/open-problems-with-monetary-rewards#comment265349_66137)

David Fried proved recovery from the absolute values of the full nonzero cyclic-resultant sequence for real reciprocal polynomials of even degree with positive leading coefficient. Christopher J. Hillar characterized equal nonzero cyclic-resultant sequences and obtained recovery from the full sequence. Kiran S. Kedlaya proved finite recovery under arithmetic hypotheses. Lean 4 and Mathlib supply the formal definitions and libraries, and Nanoda supplies the independent kernel. [Fried](https://doi.org/10.1007/BFb0081399) · [Further credits](checks/README.md)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamSturmfelsZworskiCyclicResultants2026,
  author = {Graham, Peter},
  title = {{Cyclic resultants of generic reciprocal polynomials}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/sturmfels-zworski-cyclic-resultants-v1/results/sturmfels-zworski-cyclic-resultants}},
  doi          = {10.5281/zenodo.25133531}
}
```
