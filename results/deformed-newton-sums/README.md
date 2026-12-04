# Freeness and first relations for deformed Newton sums

[![Checks](https://github.com/6/clank-lab/actions/workflows/deformed-newton-sums.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/deformed-newton-sums.yml)

Square the numbers in a list and add them, then do the same with cubes, fourth powers and so on. These [power sums](https://en.wikipedia.org/wiki/Power_sum_symmetric_polynomial) satisfy polynomial relations. Now combine the sums from two lists using weights. Which weights give a basis over the first sums and preserve the usual count of independent expressions in each degree? In 2015 Etingof and Rains answered this for two one-entry lists away from two exceptional curves, and for generic parameters in larger lists. They predicted the full set of exceptions. For nonzero complex parameters of infinite order, we identify every exception to this joint property. Wherever the count changes, we find the first degree affected and prove there is exactly one independent relation in that degree. On most of those exceptional curves the weighted sums also lose the [Cohen–Macaulay](https://en.wikipedia.org/wiki/Cohen%E2%80%93Macaulay_ring) property, which Etingof and Rains studied. On one family of these curves the weighted sums become power sums of single numbers and of geometric strings $z,qz,\ldots,q^{m-1}z$. There we show that, for every $q$ of infinite order, the count in every degree is the one obtained when each string is replaced by $m$ equal numbers. The strings keep the Cohen–Macaulay property exactly when the equal blocks do, which settles freeness on two more curves in all sizes.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24784654](https://doi.org/10.5281/zenodo.24784654)

## Abstract

For two lists of $r,s\ge1$ variables and nonzero complex $q,t$ that are not roots of unity, Sergeev and Veselov's deformed Newton sums are $P_j=a_j\sum_{i=1}^r x_i^j+\sum_{i=1}^s y_i^j$ with $a_j=\frac{q^j-1}{1-t^j}$. Sergeev and Veselov described the relations and the algebra of these sums when $q^it^j\ne1$ for all $i,j>0$. We show that the algebra has the generic Hilbert series, counting partitions $\lambda$ with $\lambda_{r+1}\le s$, if and only if $q^it^j\ne1$ for $1\le i\le r$, $1\le j\le s$. It is then free over $\mathbb C[P_1,\ldots,P_{r+s}]$ exactly when also $q^i\ne t^j$ in this range, confirming an expectation of Etingof and Rains, who proved this for generic parameters. If instead $q^it^j=1$ in this range, every positive solution is a multiple of the least one, $(m,n)$. Giving $P_j$ weight $j$, there is exactly one relation of least weight up to scale, of weight $nr+ms+1-(m-1)(n-1)$. The algebra is Cohen–Macaulay exactly when $(m,n)$ is $(1,1)$, $(1,2)$ or $(2,1)$.

Now let $m\ge2$ and $t=q^{-m}$, so that the $P_j/a_j$ are the power sums of $r$ single entries and $s$ geometric strings of length $m$. We prove that as $q\to1$ the ideal of the strings specializes to that of $s$ blocks of $m$ equal entries, a degeneration stated by Etingof and Stoica and by Feigin and Silantyev. At every $q$ of infinite order the algebra has the Hilbert series of the symmetric functions on the blocks, and the coordinate ring of the strings is Cohen–Macaulay exactly when $m=2$ or $r<m$, as Etingof, Gorsky and Losev proved for blocks, with depth independent of $q$. Hence on $q^2t=1$ and $qt^2=1$ the algebra is free in all ranks. Earlier bases of Feigin, Jimbo, Miwa and Mukhin and of Kasatani, Miwa, Sergeev and Veselov gave special cases at generic $q$.

This work has not yet been reviewed by experts. The proofs, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

The theorems have written proofs. There is no Lean proof. The explicit degree-eight formula and the module structure at $qt=-1$ in the paper have computer-assisted proofs. With Python 3.9 or later, the following command checks its coefficients and four finite rank examples in a few seconds.

```sh
python3 checks/relations.py
```

The module structures behind the second theorem's examples, at eleven parameter points, and the free bases at the pairs $(1,2)$ and $(2,1)$ in small ranks are computed exactly by two [Singular](https://www.singular.uni-kl.de) programs in a few minutes.

```sh
sh checks/inverse_curves.sh
```

It exits with status 2 if Singular reports an error or a case does not run, and `sh checks/wrapper_controls.sh` tests this with damaged copies of the programs.

The finite case analysis behind a second, independent proof of the string theorem for three single entries and two strings of length three runs in about half a minute with Python 3.9 or later, including two controls that must fail.

```sh
python3 checks/strings_cases.py
```

## Credits

Sergeev and Veselov introduced the sums. Their Theorem 5.1 and Lemma 5.2 give the finite-generation criterion, and their Theorems 5.6 and 5.8 identify the relations and the shifted-diagonal algebra when $q^it^j\ne1$ for all $i,j>0$. Etingof and Rains transferred the criterion to these sums in Proposition 3.1 and Theorem 3.2(i). Their Theorem 2.4(i) gives the pointwise two-variable basis $1,P_3$ away from $q=t^{\pm1}$, Theorem 3.2(ii) proves freeness with the expected dimensions in all ranks outside a countable union of curves, and Remark 3.4(1) predicts the exceptional set. Macdonald's scalar product and operators enter the proof of the lower bound. [Sergeev and Veselov](https://arxiv.org/abs/0707.3129v2) · [Etingof and Rains](https://arxiv.org/abs/1507.07485v1)

For geometric strings, the proof rests on Etingof and Stoica's classification of the submodules of the polynomial representation of the rational Cherednik algebra (Lemma 5.13 and Theorem 5.10, conjectured and partially proved by Dunkl and proved by Enomoto for most parameters), on Dunkl's singular polynomials, which generate these ideals, and on Kasatani's wheel ideals. Baker and Forrester's $q$-Dunkl operator and its rational limit drive the degeneration, and Dunkl's weight argument for singular polynomials underlies the finite search behind the last theorem. Etingof and Stoica's Remark 5.11 and Feigin and Silantyev's Remark 3.3 state the degeneration that the paper proves, and earlier bases of Feigin, Jimbo, Miwa and Mukhin and of Kasatani, Miwa, Sergeev and Veselov give the equal-string series for one string and for two strings of length two. Etingof, Gorsky and Losev's Propositions 3.9 and 3.11 classify the Cohen–Macaulay arrangements of equal blocks, and their Lemma 3.4 gives the rational action on local cohomology that the paper's argument adapts. Brookner, Corwin, Etingof and Sam's Theorem 1.2(2)(a) classifies the Cohen–Macaulay symmetric quotients of these blocks, the rational counterpart of the classification for the sums on these curves, and the string version uses Braverman, Etingof and Finkelberg's cyclotomic double affine Hecke algebra at its first level, whose Theorem 6.2 is the analogue for $q$-deformed quasi-invariants off a countable set. Enomoto's composition factors give the Laurent form of the pointwise statement for $m\ge3$. [Etingof and Stoica](https://arxiv.org/abs/0901.4595v3) · [Kasatani](https://arxiv.org/abs/math/0501272v1) · [Dunkl](https://arxiv.org/abs/math/0501494v1) · [Baker and Forrester](https://arxiv.org/abs/q-alg/9701039v1) · [Feigin and Silantyev](https://arxiv.org/abs/1102.3903v2) · [Etingof, Gorsky and Losev](https://arxiv.org/abs/1304.3412v3) · [Brookner, Corwin, Etingof and Sam](https://arxiv.org/abs/1410.5096v2) · [Braverman, Etingof and Finkelberg](https://arxiv.org/abs/1611.10216v5) · [Enomoto](https://arxiv.org/abs/math/0604368v1) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamDeformedNewtonSums2026,
  author       = {Graham, Peter},
  title        = {{Freeness and first relations for deformed Newton sums}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/deformed-newton-sums-v3/results/deformed-newton-sums}},
  doi          = {10.5281/zenodo.24784654}
}
```
