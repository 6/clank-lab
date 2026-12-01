# The p-primary Tate–Shafarevich groups of elliptic curves in cyclic extensions and their invariant parts

[![Checks](https://github.com/6/clank-lab/actions/workflows/cyclic-fixed-sha.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/cyclic-fixed-sha.yml)

An equation associated with an [elliptic curve](https://en.wikipedia.org/wiki/Elliptic_curve) can have solutions in every local number system and still have no solution in the number field itself. These failures form the [Tate–Shafarevich group](https://en.wikipedia.org/wiki/Tate%E2%80%93Shafarevich_group). Ray showed how the part belonging to a prime $p$ can vanish over larger cyclic fields, and how ramification can make it nonzero. Which groups occur? For an eligible fixed curve and prime, over the cyclic fields of $p$-power degree built here, we determine the whole $p$-part past an explicit degree: each ramified prime $q$ at which the reduced curve has a point of order $p$ contributes copies of one cyclic group, and the number of copies is set by the power of $p$ dividing $q-1$. Under a mild condition on the curve, met for all large $p$, the groups that occur are exactly those in which each cyclic group of order $p^a$ appears a multiple of $2p^{a-1}$ times. We also determine the part fixed by every symmetry of such a field. For a curve without [complex multiplication](https://en.wikipedia.org/wiki/Complex_multiplication) and all large primes, every finite abelian group of order a power of $p$ occurs, with half as many ramified primes as the group needs generators, rounded up. For a curve with complex multiplication, exactly the doubled groups $B\oplus B$ occur.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24729689](https://doi.org/10.5281/zenodo.24729689)

## Abstract

Let $E/\mathbb Q$ be an elliptic curve with $L(E,1)\ne0$, and let $p\ge7$ be a good ordinary prime with $`p\nmid\#E(\mathbb F_p)`$; finitely many such $p$ are excluded for each $E$. For a cyclic field $L$ of $p$-power degree that is unramified at the bad primes, with $E(L)$ finite and the local norm at $p$ onto, we show that the part of $\mathrm{Sha}(E/L)[p^\infty]$ fixed by $\mathrm{Gal}(L/\mathbb Q)$ is a direct sum, over the ramified primes $q\ne p$, of the fixed modules on $E[p^k]$ of a Frobenius element at $q$, where $p^k$ is the ramification index. Every such sum occurs in all large degrees for fields with $L(E/L,1)\ne0$. Without complex multiplication and for large $p$ this gives every finite abelian $p$-group, on the fewest possible ramified primes; with complex multiplication, exactly the groups $B\oplus B$. For the fields we construct we also determine the whole group past an explicit degree: a ramified $q$ of ramification index $p^a$ contributes $2p^{v_p(q-1)-1}$ copies of $\mathbb Z/p^a\mathbb Z$ if $`p\mid\#E(\mathbb F_q)`$, and nothing otherwise. For these fields and large $p$, the groups that occur are those in which each multiplicity of $\mathbb Z/p^a\mathbb Z$ is divisible by $2p^{a-1}$. Ray showed that such a $q$ forces nonzero classes at rank zero. We use the descent of González–Avilés and of Vavasour and Wuthrich, Serre's open image theorem, theorems of Rohrlich and Kato, and Greenberg's Euler characteristic formula with Mazur's control theorem. Lean checks the counting, congruence and matrix steps from stated arithmetic inputs.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code, text and mathematical reviews were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Python 3 and [elan](https://github.com/leanprover/elan) installed, run the following commands from this result's directory.

```sh
python3 checks/check_local.py
python3 checks/independent_local.py
cd lean
lake build
```

Both Python programs compute three local groups. Lean assumes the two initial values and the recurrence for modular-symbol sums modulo the prime. It derives the closed form and nonvanishing of primitive differences, checks character orders and the number of primes, and deduces both corollaries from stated arithmetic hypotheses. For curves with complex multiplication it proves the two local matrix calculations, but the square shape of the local terms enters the deduction as a hypothesis rather than being derived from them. For the whole group it proves the counting lemmas: the number of places above a ramified prime and both directions of the multiplicity count. The two main theorems are not formalized. The commands take a few seconds once Lean is installed. The check notes also give the optional programs behind the paper's Frobenius statistics and its central-value computations. [Formal statement](lean/Challenge.lean) · [Check notes](checks/README.md)

## Credits

For non-CM rank-zero curves with finite base Tate–Shafarevich group, Ray's Theorem 4.7 and Remark 4.8 give full primary vanishing for a density-one set of primes. Ray's Proposition 5.7 detects nonzero classes at ramified good primes when rank stays zero. Vavasour and Wuthrich's Theorem 2 gives a lower bound in degree $p$, and their descent sequence and norm calculations give the local description used here. Ouyang and Xie's Theorems 4.11 and 5.4 give unbounded $p^k$-rank, including for their potential subgroup, whose primary part is the fixed group here. [Ray, numbered version](https://arxiv.org/abs/2109.00830v2) · [Vavasour–Wuthrich](https://arxiv.org/abs/2306.13365v2) · [Ouyang–Xie](https://doi.org/10.1112/S0010437X22007734)

González–Avilés gave the descent sequence, Mazur the formal norm calculation and the control theorem, Greenberg the Euler characteristic over the cyclotomic $\mathbb Z_p$-extension, and Serre's open image theorem the Frobenius elements for curves without complex multiplication. Rohrlich and Kato supply nonvanishing and finiteness. Hachimori and Matsuno's Kida-type formula gives the corresponding $\lambda$-invariant. We determine the whole $p$-primary group over the fields we construct, by a method that is standard once the Selmer group over the cyclotomic $\mathbb Z_p$-extension vanishes, and the possible fixed groups, with one minimal tame set across all large degrees; the square obstruction for complex multiplication may be known to experts. OpenAI models wrote the first version's proof, formalization, first checker and text under the author's direction. Anthropic models wrote an independent checker, reviewed the mathematics and wrote the later extensions, their Lean modules and text. [Greenberg](https://doi.org/10.1007/BFb0093453) · [Serre](https://doi.org/10.1007/BF01405086) · [Further credits](checks/README.md)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCyclicFixedSha2026,
  author       = {Graham, Peter},
  title        = {{The p-primary Tate--Shafarevich groups of elliptic curves in cyclic extensions and their invariant parts}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/cyclic-fixed-sha-v3/results/cyclic-fixed-sha}},
  doi          = {10.5281/zenodo.24729689}
}
```
