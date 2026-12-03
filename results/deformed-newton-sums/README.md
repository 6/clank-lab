# Freeness and first relations for deformed Newton sums

[![Checks](https://github.com/6/clank-lab/actions/workflows/deformed-newton-sums.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/deformed-newton-sums.yml)

Square the numbers in a list and add them, then do the same with cubes, fourth powers and so on. These [power sums](https://en.wikipedia.org/wiki/Power_sum_symmetric_polynomial) satisfy polynomial relations. Now combine the sums from two lists using weights. Which weights give a basis over the first sums and preserve the usual count of independent expressions in each degree? In 2015 Etingof and Rains answered this for two one-entry lists and for generic parameters in larger lists. They predicted the full set of exceptions. For nonzero complex parameters of infinite order, we identify every exception to this joint property. Wherever the count changes, we find the first degree affected and prove there is exactly one independent relation in that degree. On most of those exceptional curves the weighted sums also lose the [Cohen–Macaulay](https://en.wikipedia.org/wiki/Cohen%E2%80%93Macaulay_ring) property, which Etingof and Rains studied.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24744385](https://doi.org/10.5281/zenodo.24744385)

## Abstract

For two lists of $r,s\ge1$ variables and nonzero complex $q,t$ that are not roots of unity, form the deformed Newton sums $P_j=\frac{q^j-1}{1-t^j}\sum_{i=1}^r x_i^j+\sum_{i=1}^s y_i^j$ for $j\ge1$. Their algebra is free of finite rank over $\mathbb C[P_1,\ldots,P_{r+s}]$, with the dimension in degree $k$ counting partitions $\lambda$ of $k$ with $\lambda_{r+1}\le s$, exactly when $q^m\ne t^{\pm n}$ for $1\le m\le r$, $1\le n\le s$. This confirms an expectation of Etingof and Rains, who proved it for $r=s=1$ and for generic parameters. The dimensions change exactly when $q^mt^n=1$ in this range. For the least positive solution $(m,n)$, the least degree of a relation is $nr+ms+1-(m-1)(n-1)$, with $P_j$ of degree $j$, and that relation is unique up to scale. An exact complex proves freeness, Macdonald operator eigenvalues bound the degree, and reversing polynomials gives a relation attaining it.

On these curves the algebra is a polynomial ring if $(m,n)=(1,1)$. For other least pairs except $(1,2),(2,1)$ it fails Serre's condition $S_2$, so it is not Cohen–Macaulay, and Sergeev and Veselov's shifted-diagonal algebra is its $S_2$-ification. At $(1,2)$ the algebra is free when $r=1$, at $(2,1)$ when $s=1$, and in every case computed; freeness in all ranks remains open.

This work has not yet been reviewed by experts. The proofs, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

The general theorem has a written proof. There is no Lean proof. The explicit degree-eight formula and the module structure at $qt=-1$ in the paper have computer-assisted proofs. With Python 3.9 or later, the following command checks its coefficients and four finite rank examples in a few seconds.

```sh
python3 checks/relations.py
```

The module structures behind the second theorem's examples, at eleven parameter points, and the free bases at the pairs $(1,2)$ and $(2,1)$ in small ranks are computed exactly by two [Singular](https://www.singular.uni-kl.de) programs in a few minutes.

```sh
sh checks/inverse_curves.sh
```

It exits with status 2 if Singular reports an error or a case does not run, and `sh checks/wrapper_controls.sh` tests this with damaged copies of the programs.

## Credits

Sergeev and Veselov introduced the sums. Their Theorem 5.1 and Lemma 5.2 give the finite-generation criterion and its common-zero test. Etingof and Rains transferred the criterion to these sums in Proposition 3.1 and Theorem 3.2(i). Their Theorem 2.4(i) gives the pointwise two-variable basis $1,P_3$ away from $q=t^{\pm1}$, and Theorem 3.2(ii) proves freeness with the expected dimensions in all ranks outside a countable union of curves. Remark 3.4(1) predicts the exceptional set. For coprime exponent pairs, Brookner, Corwin, Etingof and Sam's Proposition 4.7 proves the rational analogue of the failure of the Cohen–Macaulay property. At the rational counterpart of the pairs $(1,2)$ and $(2,1)$, Etingof, Gorsky and Losev's Proposition 3.11 gives the Cohen–Macaulay property. [Sergeev and Veselov](https://arxiv.org/abs/0707.3129v2) · [Etingof and Rains](https://arxiv.org/abs/1507.07485v1) · [Etingof, Gorsky and Losev](https://arxiv.org/abs/1304.3412v3)

Sergeev and Veselov's Theorems 5.6 and 5.8 identify the relations and the shifted-diagonal algebra when $q^it^j\ne1$ for all $i,j>0$. Their remark after Corollary 5.7 gives the finite-string factorization at $q^mt=1$. Macdonald's scalar product and operators enter the proof of the lower bound. Appendix C of the paper records the first relations implied by earlier bases of Feigin, Jimbo, Miwa and Mukhin and of Kasatani, Miwa, Sergeev and Veselov, and the dimensions we infer from Yangcheng Li's September 2026 work. [Li, Section 6.6 and Appendix B.1](https://arxiv.org/abs/2609.12854v1) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamDeformedNewtonSums2026,
  author       = {Graham, Peter},
  title        = {{Freeness and first relations for deformed Newton sums}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/deformed-newton-sums-v2/results/deformed-newton-sums}},
  doi          = {10.5281/zenodo.24744385}
}
```
