# Counting words equivalent to powers

[![Checks](https://github.com/6/clank-lab/actions/workflows/huova-saarela-counting.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/huova-saarela-counting.yml)

In [combinatorics on words](https://en.wikipedia.org/wiki/Combinatorics_on_words), a power is a block repeated several times. Mari Huova and Aleksi Saarela asked in 2013 how many words look like powers when they are compared by the counts of their short blocks. We give an exact counting formula for every length and determine the limiting fraction at lengths divisible by the number of repeats. The proof builds on an Euler-trail description of classes and a residue test for powers. [Huova and Saarela's paper](https://amsaar.gitlab.io/articles/husa13words.pdf) · [Néraud's problem list](https://bulletin.eatcs.org/index.php/beatcs/article/view/540)

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25123254](https://doi.org/10.5281/zenodo.25123254)

## Abstract

Two words are $k$-abelian equivalent if they have the same occurrence counts for every nonempty factor (contiguous subword) of length at most $k$. A strongly $k$-abelian power with exponent $p$ is a nonempty word equivalent in this sense to $p$ copies of a nonempty word. Huova and Saarela proved that every infinite word contains such a factor and asked how many words of each length have this property. For each fixed alphabet size $q$, maximum factor length $k$, and exponent $p$, we give a rational generating function for the count. The count is zero at lengths not divisible by $p$. Along multiples of $p$, the proportion of strongly $k$-abelian powers with exponent $p$ tends to $1/p^{(q-1)q^{k-1}}$. We use the Euler-trail description of $k$-abelian classes due to Karhumäki, Saarela, and Zamboni and the join residues of Huova and Saarela to construct a finite-state automaton for the exact count. For the limit, we show that the edge counts modulo $p$ of the de Bruijn walk induced by a uniformly random word approach the uniform distribution on the allowed states. Lean verifies both conclusions from the word definitions.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install [Lean through elan](https://lean-lang.org/install/). Allow a few minutes to fetch dependencies and build the proof, depending on the connection and machine.

```bash
cd lean
lake exe cache get Mathlib.Tactic Mathlib.LinearAlgebra.Matrix.Adjugate \
  Mathlib.RingTheory.PowerSeries.Basic Mathlib.Data.List.OfFn \
  Mathlib.Analysis.SpecificLimits.Basic Mathlib.Data.Nat.Find Mathlib.Data.ZMod.Basic
lake build
```

## Credits

Juhani Karhumäki, Aleksi Saarela, and Luca Q. Zamboni gave the directed multigraph and Euler-trail description of $k$-abelian classes in Lemma 2.12. Huova and Saarela recalled that characterization in Lemma 8 of their WORDS 2013 paper. Our walk test uses that description with the endpoints included in the connectivity condition, together with Huova and Saarela's join counts and residue test from Lemmas 7 and 11. [Karhumäki, Saarela, and Zamboni, 2013](https://doi.org/10.1016/j.jcta.2013.08.008) · [Huova and Saarela, 2013](https://amsaar.gitlab.io/articles/husa13words.pdf)

Huova and Saarela introduced strongly $k$-abelian powers, proved that every infinite word contains one, and posed the counting question in Section 4. The word-count question appears as Question 1.6.13.2 in Néraud's survey of problems from the WORDS conferences. [Néraud, 2018](https://bulletin.eatcs.org/index.php/beatcs/article/view/540)

The [further credits](checks/README.md) describe related class-counting results and their relationship to the word count.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamHuovaSaarelaCounting2026,
  author = {Graham, Peter},
  title = {{Counting words equivalent to powers}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/huova-saarela-counting-v1/results/huova-saarela-counting}},
  doi          = {10.5281/zenodo.25123254}
}
```
