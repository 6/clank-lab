# Elliptic curves with large Tate–Shafarevich 2-torsion over quadratic fields of least discriminant

[![Checks](https://github.com/6/clank-lab/actions/workflows/least-quadratic-sha.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/least-quadratic-sha.yml)

An equation associated with an [elliptic curve](https://en.wikipedia.org/wiki/Elliptic_curve) can have solutions at every completion of a number field and still have no solution in the field itself. The Tate–Shafarevich group records these failures. In a 2021 preprint (published online in 2023), Beneish, Kundu and Ray asked how small a quadratic field can be if the curve acquires $n$ independent classes of order two. We determine the first-order growth asked about in Question 5.5 on a logarithmic scale. For every fixed curve over the rationals, the logarithm of the smallest absolute discriminant grows like half of $n\log n$. Real quadratic fields already attain this rate.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24699723](https://doi.org/10.5281/zenodo.24699723)

## Abstract

Beneish, Kundu and Ray asked in 2021 for the least conductor of a quadratic field over which a fixed elliptic curve acquires many independent classes of order two. For every elliptic curve $E$ over the rationals, let $K$ range over the quadratic fields for which $\mathrm{Sha}(E/K)[2]$ has dimension at least $n$. We prove that the logarithm of the least absolute discriminant is asymptotic to $\frac{1}{2} n\log n$. The same law holds over real quadratic fields and for a subspace of $\mathrm{Sha}(E/K)[2]$ of dimension at least $n$ fixed pointwise by Galois and nondegenerate for the Cassels–Tate pairing. Qualitative unboundedness was proved by Matsuno and also by Clark and Sharif. Mazur and Rubin's twisting method underlies Ouyang and Xie's qualitative construction. Our unconditional lower bound, using Kramer's norm indices and Morgan and Paterson's Selmer comparison, rules out the rate $\log |\Delta_K|\sim n\log\log n$ asserted in Beneish, Kundu and Ray's Theorems 5.6 and 5.7. For the upper bound we take $K=\mathbb Q(\sqrt{Mb})$, where $M$ is the product of about $n/2$ suitable split primes. Graham and Ringrose's character estimate in Goldmakher's form supplies a positive $b\le M^\varepsilon$ realizing the required Legendre signs.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code, text and mathematical reviews were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run these commands from this result's directory.

```sh
cd lean
lake exe cache get $(awk '/^import Mathlib/{print $2}' *.lean | sort -u)
lake build
```

The first run downloads the pinned Lean toolchain and Mathlib dependencies. The build checks avoidance of a ramified plane, the finite Walsh expansion and rank loss under restriction of an alternating form. [Challenge.lean](lean/Challenge.lean) checks the statements and their axioms. The local arithmetic, character-sum bound, pairing on the Tate–Shafarevich group and passage to the limit are justified in the written proof.

## Credits

Beneish, Kundu and Ray posed Question 5.5. Clark and Sharif (Theorem 3) and Matsuno (Proposition B) proved qualitative unboundedness by different methods. Mazur and Rubin developed the successive choice of ramified local conditions. Ouyang and Xie used it in the proof of Theorem 4.10 to allow arbitrarily many ramified primes with bounded twist Selmer group. Shiga noted the quadratic case. Together with Shiga’s Theorem 4.4 and restriction and corestriction, their construction already implies unbounded dimension for the fixed nondegenerate summand. [Beneish–Kundu–Ray](https://doi.org/10.1017/S1446788723000034) · [Mazur–Rubin (2010)](https://doi.org/10.1007/s00222-010-0252-0) · [Mazur–Rubin (2018)](https://doi.org/10.1353/ajm.2018.0014) · [Ouyang–Xie](https://doi.org/10.1112/S0010437X22007734) · [Shiga](https://arxiv.org/abs/2411.12316v3)

The new result is the sharp discriminant cost. Kramer’s local norm indices and Morgan and Paterson’s comparison bound the contribution from each prime. The proof realizes two dimensions per chosen split prime using Klagsbrun, Mazur and Rubin’s local conditions and Graham and Ringrose’s estimate in Goldmakher’s form. Poonen and Rains supply the local quadratic theory, and the pairing argument uses Cassels–Tate duality and Poonen and Stoll’s alternation result. Work of Ono and Skinner, and of Ono independently, supplies the related nonvanishing results. The finite proofs use Lean and Mathlib. OpenAI models wrote the proofs, code and text. Anthropic models reviewed the mathematics. [Morgan–Paterson](https://doi.org/10.1112/jlms.12533) · [Goldmakher](https://doi.org/10.4153/CJM-2010-047-9) · [Ono–Skinner](https://doi.org/10.1007/s002220050275) · [Mathlib](https://github.com/leanprover-community/mathlib4)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamLeastQuadraticSha2026,
  author       = {Graham, Peter},
  title        = {{Elliptic curves with large Tate--Shafarevich 2-torsion over quadratic fields of least discriminant}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/least-quadratic-sha-v1/results/least-quadratic-sha}},
  doi          = {10.5281/zenodo.24699723}
}
```
