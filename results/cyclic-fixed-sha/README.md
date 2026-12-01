# Galois-fixed p-primary parts of Tate–Shafarevich groups of elliptic curves in cyclic extensions

[![Checks](https://github.com/6/clank-lab/actions/workflows/cyclic-fixed-sha.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/cyclic-fixed-sha.yml)

An equation associated with an [elliptic curve](https://en.wikipedia.org/wiki/Elliptic_curve) can have solutions in every local number system and still have no solution in the number field itself. These failures form the [Tate–Shafarevich group](https://en.wikipedia.org/wiki/Tate%E2%80%93Shafarevich_group). Ray showed how the part belonging to a prime can vanish, and how ramification can make it nonzero. Which groups can be fixed by every symmetry of a larger cyclic field? For an eligible fixed curve and prime, the possible groups are exactly the sums of one local group for each tamely ramified prime, read off from the curve's Galois symmetries, and each occurs in all sufficiently large prime-power degrees. For a curve without [complex multiplication](https://en.wikipedia.org/wiki/Complex_multiplication) and all large primes, every finite abelian group of order a power of that prime occurs, with half as many ramified primes as the group needs generators, rounded up. For a curve with complex multiplication, exactly the doubled groups $B\oplus B$ occur.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24720913](https://doi.org/10.5281/zenodo.24720913)

## Abstract

Let $E/\mathbb Q$ be an elliptic curve with $L(E,1)\ne0$, and let $p\ge7$ be a good ordinary prime with $`p\nmid\#E(\mathbb F_p)`$, outside a finite set depending on $E$. Consider cyclic extensions $L/\mathbb Q$ of $p$-power degree, unramified at the bad primes, with $E(L)$ finite and the local norm from $L$ to $\mathbb Q_p$ surjective on points. We show that the Galois-invariant part of the $p$-primary Tate–Shafarevich group of $E$ over $L$ is a direct sum, over the ramified primes $q\ne p$, of fixed submodules $\ker(g-1)$ on $E[p^k]$, where $p^k$ is the ramification index at $q$ and $g$ has determinant one in the image of Galois acting on $E[p^k]$. Every such sum occurs over cyclic fields of every sufficiently large degree $p^n$, with analytic rank zero. For curves without complex multiplication and all but finitely many $p$, every finite abelian $p$-group occurs, with $\lceil d/2\rceil$ ramified primes $q\ne p$ for a group needing $d$ generators, the minimum. For curves with complex multiplication the invariant parts are exactly the groups $B\oplus B$. For non-CM curves and a density-one set of $p$, Ray showed that the $p$-primary group vanishes over infinitely many such fields of each degree, and that it is nonzero when the rank stays zero and a ramified good prime $q$ has $`p\mid\#E(\mathbb F_q)`$; we determine its invariant part exactly. The proof uses the descent of González–Avilés and of Vavasour and Wuthrich, Chebotarev, and theorems of Rohrlich and Kato. Lean checks the combinatorial, congruence and complex-multiplication matrix steps from stated arithmetic inputs; the main theorem is not formalized.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code, text and mathematical reviews were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Python 3 and [elan](https://github.com/leanprover/elan) installed, run the following commands from this result's directory.

```sh
python3 checks/check_local.py
python3 checks/independent_local.py
cd lean
lake build
```

Both Python programs compute three local groups. Lean assumes the two initial values and the recurrence for modular-symbol sums modulo the prime. It derives the closed form and nonvanishing of primitive differences, checks character orders and the number of primes, and deduces both corollaries from stated arithmetic hypotheses. For curves with complex multiplication it proves the two local matrix calculations, but the square shape of the local terms enters the deduction as a hypothesis rather than being derived from them. The general theorem is not formalized. The commands take a few seconds once Lean is installed. The check notes also give the optional programs behind the paper's Frobenius statistics. [Formal statement](lean/Challenge.lean) · [Check notes](checks/README.md)

## Credits

For non-CM rank-zero curves with finite base Tate–Shafarevich group, Ray's Theorem 4.7 and Remark 4.8 give full primary vanishing for a density-one set of primes. Ray's Proposition 5.7 detects nonzero classes at ramified good primes when rank stays zero. Vavasour and Wuthrich's Theorem 2 gives a lower bound in degree $p$, and their descent sequence and norm calculations give the local description used here. Ouyang and Xie's Theorems 4.11 and 5.4 give unbounded $p^k$-rank, including for their potential subgroup, whose primary part is the fixed group here. [Ray, numbered version](https://arxiv.org/abs/2109.00830v2) · [Vavasour–Wuthrich](https://arxiv.org/abs/2306.13365v2) · [Ouyang–Xie](https://doi.org/10.1112/S0010437X22007734)

González–Avilés gave the descent sequence, Mazur the formal norm calculation, and Serre's open image theorem the Frobenius elements for curves without complex multiplication. Rohrlich and Kato supply nonvanishing and finiteness. We determine the possible fixed groups, with one minimal tame set across all large degrees, and find the square obstruction for complex multiplication, which may be known to experts. OpenAI models wrote the first version's proof, formalization, first checker and text under the author's direction. Anthropic models wrote an independent checker, reviewed the mathematics and wrote this version's extension, its Lean module and text. [Serre](https://doi.org/10.1007/BF01405086) · [Further credits](checks/README.md)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCyclicFixedSha2026,
  author       = {Graham, Peter},
  title        = {{Galois-fixed p-primary parts of Tate--Shafarevich groups of elliptic curves in cyclic extensions}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/cyclic-fixed-sha-v2/results/cyclic-fixed-sha}},
  doi          = {10.5281/zenodo.24720913}
}
```
