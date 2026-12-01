# Galois-fixed p-primary parts of Tate–Shafarevich groups of elliptic curves in cyclic extensions

[![Checks](https://github.com/6/clank-lab/actions/workflows/cyclic-fixed-sha.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/cyclic-fixed-sha.yml)

An equation associated with an [elliptic curve](https://en.wikipedia.org/wiki/Elliptic_curve) can have solutions in every local number system and still have no solution in the number field itself. These failures form the [Tate–Shafarevich group](https://en.wikipedia.org/wiki/Tate%E2%80%93Shafarevich_group). Ray showed how the part belonging to a prime can vanish, and how ramification can make it nonzero. Which groups can be fixed by every symmetry of a larger cyclic field? For an eligible fixed curve and prime, every finite abelian group of order a power of that prime occurs. One set of tame ramified primes works in all sufficiently large prime-power degrees. Its size is half the number of generators needed, rounded up.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24720913](https://doi.org/10.5281/zenodo.24720913)

## Abstract

Fix an elliptic curve $E/\mathbb Q$ with $L(E,1)\ne0$ and multiplicative reduction at some prime. For each sufficiently large good ordinary prime $p$ with $p\nmid |E(\mathbb F_p)|$, every nonzero finite abelian $p$-group occurs as the Galois-fixed part of the $p$-primary Tate–Shafarevich group over cyclic fields of every sufficiently large degree $p^n$, over which $E$ has analytic rank zero. If the group needs $d$ generators, the same $\lceil d/2\rceil$ primes away from $p$ ramify throughout. This is minimal among cyclic $p$-power extensions unramified at bad primes, with finite Mordell–Weil group and every $p$-adic point a norm. For non-CM rank-zero curves with finite base Tate–Shafarevich group, Ray obtained full primary vanishing for a density-one set of primes. He also detected nonzero classes when rank stays zero and a ramified good prime $q\ne p$ satisfies $p\mid |E(\mathbb F_q)|$. Vavasour and Wuthrich gave lower bounds in degree $p$. Ouyang and Xie proved unbounded $p^k$-rank for potential classes. Descent of González–Avilés and Vavasour and Wuthrich expresses the fixed group through local norm quotients. Mazur's ordinary norm calculation and prescribed Frobenius determine these quotients. Rohrlich's theorem and a modular-symbol congruence give nonvanishing, and Kato's theorem gives finiteness. Lean checks consequences of the congruence, character orders and the prime count.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code, text and mathematical reviews were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Python 3 and [elan](https://github.com/leanprover/elan) installed, run the following commands from this result's directory.

```sh
python3 checks/check_local.py
python3 checks/independent_local.py
cd lean
lake build
```

Both Python programs compute three local groups. Lean assumes the two initial values and the recurrence for modular-symbol sums modulo the prime. It derives the closed form and nonvanishing of primitive differences, checks character orders and the number of primes, and deduces the theorem from the stated arithmetic hypotheses. The commands take a few seconds once Lean is installed. The formal statement and check notes give the quantifiers and the negative controls. [Formal statement](lean/Challenge.lean) · [Check notes](checks/README.md)

## Credits

For non-CM rank-zero curves with finite base Tate–Shafarevich group, Ray's Theorem 4.7 and Remark 4.8 give full primary vanishing for a density-one set of primes. His Proposition 5.7 detects nonzero classes at ramified good primes when rank stays zero. His Theorem 5.2 gives Selmer growth, and Corollary 5.5 gives conditional primary growth in degree $p$. Vavasour and Wuthrich's Theorem 2 gives a lower bound in degree $p$. Ouyang and Xie's Theorems 4.11 and 5.4 give unbounded $p^k$-rank, including for their potential subgroup, whose primary part is the fixed group here. [Ray, numbered version](https://arxiv.org/abs/2109.00830v2) · [Vavasour–Wuthrich](https://arxiv.org/abs/2306.13365v2) · [Ouyang–Xie](https://doi.org/10.1112/S0010437X22007734)

Mazur and Rubin, with an appendix by Larsen, and Fischer and Nordentoft studied rank stability. González–Avilés and Vavasour and Wuthrich give the descent sequence. The latter compute the tame and ordinary wild norms, with Mazur's formal norm calculation. Rohrlich and Kato supply nonvanishing and finiteness. We prescribe each nonzero fixed group on one minimal tame set across all large degrees. OpenAI models wrote the proof, formalization, first checker and text under the author's direction. Anthropic models wrote an independent checker and reviewed the mathematics. [Mazur–Rubin](https://arxiv.org/abs/1503.04642) · [Fischer–Nordentoft](https://arxiv.org/abs/2606.31646) · [Further credits](checks/README.md)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCyclicFixedSha2026,
  author       = {Graham, Peter},
  title        = {{Galois-fixed p-primary parts of Tate--Shafarevich groups of elliptic curves in cyclic extensions}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/cyclic-fixed-sha-v1/results/cyclic-fixed-sha}},
  doi          = {10.5281/zenodo.24720913}
}
```
