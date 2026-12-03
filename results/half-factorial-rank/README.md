# Bounded rank for indecomposable half-factorial sets in elementary p-groups

[![Checks](https://github.com/6/clank-lab/actions/workflows/half-factorial-rank.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/half-factorial-rank.yml)

Add vectors coordinate by coordinate modulo a prime. A sequence is a minimal zero sum if it adds to zero and no proper nonempty part does. Terms may repeat. In 2005 Wolfgang Schmid asked how many independent directions a half-factorial set can have when it cannot be split into two parts spanning independent spaces. Half-factorial means that every way of breaking a given zero sum into minimal pieces uses the same number of pieces. We prove that the number of directions has a bound depending only on the prime whenever each minimal piece has fewer than twice the prime number of terms. The cross-number criterion of Skula and Zaks then gives Schmid’s conjecture. At exactly twice the prime, sets of unbounded rank exist for every prime. The earlier classifications give the best half-factorial bound through prime seven. Whether one less than the prime suffices for primes eleven and above remains open. [Elementary abelian groups](https://en.wikipedia.org/wiki/Elementary_abelian_group) · [Schmid’s conjecture](https://www.math.univ-paris13.fr/~schmid/personal/schmid_11.pdf)

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24784425](https://doi.org/10.5281/zenodo.24784425)

## Abstract

In 2005 Schmid asked whether an indecomposable half-factorial set in a finite elementary abelian $p$-group has rank bounded in terms of the prime $p$. The rank is the dimension of the span over the field of $p$ elements. Indecomposable means that the set cannot be partitioned into two nonempty parts whose spans meet only at zero. A minimal zero-sum sequence is a nonempty sequence, with repetitions allowed, whose sum is zero and whose proper nonempty subsequences all have nonzero sum. Half-factoriality means that every factorization of a given zero-sum sequence into minimal ones uses the same number of factors. We give an explicit rank bound whenever every minimal zero-sum sequence has length less than $2p$. At equality, the complete bipartite graphs $K_{2,n}$ give sets of unbounded rank for every prime. The cross-number criterion gives length $p$ in the half-factorial case away from zero, proving Schmid's conjecture. Whether $p-1$ suffices remains open for primes $p\ge 11$. The rank proof uses the sunflower lemma. Lean checks a general form of the concatenation lemma used in the hand proof.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Lean’s toolchain manager elan and Git installed, run these commands from this folder. Allow several minutes for the first dependency download. The build checks `Petals.petal_atom` and its four-term binary example. Both have empty axiom lists. The three general statements in `Challenge.lean` are proposition definitions, with hand proofs in the paper. [Lean statements and checks](lean/README.md)

```sh
cd lean
lake exe cache get Mathlib.Algebra.Module.Pi Mathlib.Data.ZMod.Basic Mathlib.LinearAlgebra.Span.Defs Mathlib.Algebra.BigOperators.Group.Multiset.Basic
lake build
```

<img src="data/paths.svg" width="460" alt="Three directed two-edge paths from a common source to a common sink, with edge pairs labeled a and b.">

Each path contributes the same vector. Choosing exactly as many paths as the prime, with repetition allowed and fewer than that many copies of any single path, gives a minimal zero sum of length twice the prime.

## Credits

Wolfgang A. Schmid posed the conjecture and proposed one less than the prime as the best possible bound. The classifications of the half-factorial sets give this optimal bound for primes two, three, five and seven. The binary classification is due to W. Narkiewicz, the ternary one independently to M. Radziejewski and Schmid, and the cases five and seven to Schmid. Alain Plagne and Schmid determined the maximum cardinality and described the structure near that maximum. [Schmid’s survey, Theorem 6.3 and Conjecture 6.4](https://www.math.univ-paris13.fr/~schmid/personal/schmid_11.pdf) · [Narkiewicz](https://doi.org/10.4064/cm-42-1-319-330) · [Schmid on small primes](https://www.math.univ-paris13.fr/~schmid/personal/schmid_12.pdf) · [Plagne and Schmid](https://www.math.univ-paris13.fr/~schmid/personal/schmid_8.pdf)

The circuit atom in Lemma 3 is classical. Jan Śliwa uses the construction in the proof of Lemma 1(iv), on p. 401. Weidong Gao and Alfred Geroldinger use it in Lemma 3.6(1), and Schmid gives it as the atom $W_1$ in Proposition 2.8. Our proof combines atoms from many circuits whose spans can be separated in a quotient. [Śliwa, Lemma 1](https://doi.org/10.4064/aa-31-4-399-417) · [Gao and Geroldinger](https://www.math.uh.edu/~hjm/pdf24%284%29/02GAO.pdf) · [Schmid, Propositions 2.8 and 4.7](https://www.math.univ-paris13.fr/~schmid/personal/schmid_12.pdf)

Ladislav Skula and Abraham Zaks characterized half-factoriality by requiring every atom to have cross number one. Alfred Geroldinger and Franz Halter-Koch state the criterion on p. 415 in terms of integral atom cross numbers whose maximum is strictly less than two. For nonzero elements of order $p$, an atom’s cross number is its length divided by $p$. [Skula](https://doi.org/10.4064/aa-31-3-247-257) · [Zaks](https://doi.org/10.1090/S0002-9904-1976-14130-4) · [Geroldinger and Halter-Koch, §6.7](https://doi.org/10.1201/9781420003208)

The proof uses the common-circuit characterization of matroid connectedness as presented by James Oxley and a distinct-set form of the sunflower lemma of Paul Erdős and Richard Rado. The examples at equality use the oriented incidence representation of complete bipartite graphs. [Oxley](https://doi.org/10.1093/acprof:oso/9780198566946.001.0001) · [Erdős and Rado](https://users.renyi.hu/~p_erdos/1960-04.pdf)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamHalfFactorialRank2026,
  author       = {Graham, Peter},
  title        = {{Bounded rank for indecomposable half-factorial sets in elementary p-groups}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/half-factorial-rank-v1/results/half-factorial-rank}},
  doi          = {10.5281/zenodo.24784425}
}
```
