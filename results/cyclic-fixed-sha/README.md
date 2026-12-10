# The p-primary Tate–Shafarevich groups of elliptic curves in cyclic extensions and their invariant parts

[![Checks](https://github.com/6/clank-lab/actions/workflows/cyclic-fixed-sha.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/cyclic-fixed-sha.yml)

An equation associated with an [elliptic curve](https://en.wikipedia.org/wiki/Elliptic_curve) can have solutions in every local number system and still have no solution in the number field itself. These failures form the [Tate–Shafarevich group](https://en.wikipedia.org/wiki/Tate%E2%80%93Shafarevich_group). Ray showed how the part belonging to a prime $p$ can vanish over larger cyclic fields, and how ramification can make it nonzero. Which groups occur? For an eligible fixed curve and prime, over the cyclic fields of $p$-power degree built here, we determine the whole $p$-part past an explicit degree: each ramified prime $q$ at which the reduced curve has a point of order $p$ contributes copies of one cyclic group, and the number of copies is set by the power of $p$ dividing $q-1$. Under a mild condition on the curve, met for all large $p$, the groups that occur are exactly those in which each cyclic group of order $p^a$ appears a multiple of $2p^{a-1}$ times. We also determine which groups occur as the part fixed by every symmetry of such a field, which Vavasour and Wuthrich had expressed through local data. For a curve without [complex multiplication](https://en.wikipedia.org/wiki/Complex_multiplication) and all large primes, every finite abelian group of order a power of $p$ occurs, with half as many ramified primes other than $p$ as the group needs generators, rounded up. For a curve with complex multiplication, exactly the doubled groups $B\oplus B$ occur. Kurihara showed how modular symbols control these groups over abelian fields. A corollary of Kurihara's theorem gives the group over some fields ramified at a single prime: for the curve 11a1 and $p=7$ it is two copies of $\mathbb Z/7^j\mathbb Z$ over the subfield of degree $7^j$ of $\mathbb Q(\zeta_{3294173})$, for $j$ from 1 to 7.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24732208](https://doi.org/10.5281/zenodo.24732208)

## Abstract

We determine which $p$-primary Tate–Shafarevich groups occur over cyclic extensions of $p$-power degree at analytic rank zero. For a curve without complex multiplication and sufficiently large eligible $p$, every finite abelian $p$-group occurs as the fixed group on the fewest possible primes ramified away from $p$. With complex multiplication, exactly the groups $B\oplus B$ occur, for finite abelian $p$-groups $B$. In our extensions of sufficiently large degree, a prime $q\ne p$ of ramification index $p^k$ contributes $2p^{v_p(q-1)-1}$ cyclic factors of order $p^k$ to the whole group when $p$ divides the number of points of the reduction at $q$. Other primes contribute nothing. In a single-prime cyclotomic tower, Kurihara's Fitting ideal formula determines the group from a modular symbol element and gives the $p$-part of Birch–Swinnerton-Dyer under explicit hypotheses. The proofs use local norms and Selmer descent. Lean checks the counting and matrix steps.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code, text and reviews were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With Python 3 and [elan](https://github.com/leanprover/elan) installed, run the following commands from this result's directory.

```sh
python3 checks/check_local.py
python3 checks/independent_local.py
cd lean
lake build
```

Both Python programs compute three local groups. Lean assumes the two initial values and the recurrence for modular-symbol sums modulo the prime. It derives the closed form and nonvanishing of primitive differences, checks character orders and the number of primes, and deduces both corollaries from stated arithmetic hypotheses. For curves with complex multiplication it proves the two local matrix calculations, but the deduction assumes the square shape of the local terms. For the whole group it proves the counting lemmas: the number of places above a ramified prime and both directions of the multiplicity count. For the subfields of $\mathbb Q(\zeta_q)$ it proves the inequality behind the length count. The main theorems are not formalized. The commands take a few seconds once Lean is installed. The check notes also give the optional programs behind the paper's Frobenius statistics, its central-value computations and the example over subfields of $\mathbb Q(\zeta_q)$. [Formal statement](lean/Challenge.lean) · [Lean inputs](lean/README.md) · [Check notes](checks/README.md)

## Credits

For non-CM rank-zero curves with finite base Tate–Shafarevich group, Ray's Theorem 4.7 and Remark 4.8 give full primary vanishing for a density-one set of primes. Ray's Proposition 5.7 shows that, when the ramified primes other than $p$ are good, one at which the reduced curve has a point of order $p$ makes the $p$-part nonzero if the rank stays zero. Vavasour and Wuthrich's Theorem 2 gives a lower bound in degree $p$, and their Lemma 37, Propositions 15 and 30 and Corollary 12 already express the fixed group through local norm quotients; our description reads these through Frobenius. Ouyang and Xie's Theorems 4.11 and 5.4 give unbounded $p^k$-rank, including for their potential subgroup, whose primary part is the fixed group here. [Ray, numbered version](https://arxiv.org/abs/2109.00830v2) · [Vavasour–Wuthrich](https://doi.org/10.2140/ant.2026.20.2215) · [Ouyang–Xie](https://doi.org/10.1112/S0010437X22007734)

González–Avilés gave the descent sequence, Mazur the formal norm calculation and the control theorem, Greenberg the Euler characteristic over the cyclotomic $\mathbb Z_p$-extension, and Serre's open image theorem the Frobenius elements for curves without complex multiplication. Rohrlich and Kato supply nonvanishing and finiteness. Hachimori and Matsuno's Kida-type formula (their Theorem 3.1) gives the corresponding $\lambda$-invariant. Kurihara's Theorem 2.2.2 (2014) gives, under the cyclotomic main conjecture, the Fitting ideal of the Selmer group relaxed at the tame primes over abelian $p$-extensions unramified at the bad primes, tamely ramified ones included, in terms of modular symbols. Our descent for the whole group follows Kurihara's 2014 lemmas and 2002 remark on the ordinary case. The theorem on subfields of $\mathbb Q(\zeta_q)$ is a corollary of Kurihara's 2014 theorem, with the cyclicity argument of Kurihara's 2002 Proposition 5.2, and Mazur and Tate's functional equation, in Ota's form, shows that its number of cyclic factors is even. We add a formula for the whole $p$-primary group over the fields we construct, from local data alone past an explicit degree, and the possible fixed groups, with one minimal tame set across all large degrees; the square obstruction for complex multiplication may be known to experts. OpenAI models wrote the first version's proof, formalization, first checker and text under the author's direction. Anthropic models wrote an independent checker, reviewed the mathematics and wrote the later extensions, their Lean modules and text. Google models reviewed the writing. [Greenberg](https://doi.org/10.1007/BFb0093453) · [Serre](https://doi.org/10.1007/BF01405086) · [Kurihara 2014](https://doi.org/10.1007/978-3-642-55245-8_11) · [Kurihara 2002](https://doi.org/10.1007/s002220100206) · [Further credits](checks/README.md)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCyclicFixedSha2026,
  author       = {Graham, Peter},
  title        = {{The p-primary Tate–Shafarevich groups of elliptic curves in cyclic extensions and their invariant parts}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/cyclic-fixed-sha-v4/results/cyclic-fixed-sha}},
  doi          = {10.5281/zenodo.24732208}
}
```
