# Disproof of Drápal's conjecture on quarter-distance chains of 2-groups at order 64

[![Checks](https://github.com/6/clank-lab/actions/workflows/quarter-distance-groups.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/quarter-distance-groups.yml)

A [group](https://en.wikipedia.org/wiki/Group_(mathematics)) with finitely many elements can be written as a [multiplication table](https://en.wikipedia.org/wiki/Cayley_table). Aleš Drápal proved in 2000 that if two groups have the same size, a power of two, and their tables can be labeled to differ in fewer than a quarter of the entries, then they are isomorphic: the same group up to relabeling. The same paper asked whether any two groups of the same 2-power size, taken up to isomorphism, can be joined by a chain in which neighboring groups have tables that differ, for a suitable labeling, in exactly a quarter of the entries. That they always can became known as a conjecture, stated in 2001 by [Natalia Zhukavets](https://dml.cz/handle/10338.dmlcz/119240) and in a [survey by Drápal](https://ka.karlin.mff.cuni.cz/preprint/alg01_12.ps), which credits the computations up to 32 elements to Zhukavets and Martin Bálek. It fails for groups of 64 elements: no such step leads out of a set of six groups. Drápal had [reported in 2003](https://dml.cz/handle/10338.dmlcz/119414) that two known constructions, the cyclic and the dihedral one, do not lead out of a block of six. The survey also announced a weaker description of all steps between non-isomorphic groups. Here we show that every such step comes from one of these two constructions, for groups of every 2-power size.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25856246](https://doi.org/10.5281/zenodo.25856246)

## Abstract

In 2000 Aleš Drápal asked whether joining two isomorphism types of groups of order $n$ whenever their multiplication tables can be labeled to differ in exactly $n^2/4$ entries gives a connected graph for every $n = 2^k$, a conjecture stated in 2001 by Drápal and separately by Natalia Zhukavets. We disprove this at $n = 64$. Drápal proved that tables of non-isomorphic $2$-groups never differ in fewer entries, and classified the pairs at this distance under a restriction on where the differences occur. We show that every such pair comes from Drápal's cyclic or dihedral construction, with no further condition. In agreement with Drápal's 2003 report, a finite check shows that six types of order $64$ form a set closed under both constructions, so no path leaves it. The proof, formalized in Lean 4 and replayed in an independent kernel, encodes the agreement of two tables by signs on a central double cover of the first group, and shows that in a cyclic or dihedral quotient the positive rotations form one consecutive run of half the rotations.

This work has not yet been reviewed by experts. The proof, computations, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run:

```sh
cd lean
lake exe cache get
lake build
```

This downloads Mathlib and then takes a few minutes. The [Lean notes](lean/README.md) match each statement of the paper with its Lean theorem. The names of the six groups come from GAP, outside Lean; the [script in `checks`](checks/README.md) confirms them in a few seconds.

Every theorem, lemma and corollary of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. In review, before the last fixes, an independent AI reader compared the main results' wording with their Lean statements. One Lean statement is too long to print with our definitions written out in full, so that form is left out of the check's output: Challenge.six_groups. The Lean files state each with the definitions by name.

## Credits

Aleš Drápal raised the question, proved the bound of a quarter that it rests on, and introduced the general cyclic and dihedral constructions; their simplest cases are [joint work with Natalia Zhukavets](https://doi.org/10.1017/S0017089503001253). Drápal [reported in 2002](https://doi.org/10.1006/eujc.2002.0615) a computation by Martin Bálek showing that the two constructions do not connect all groups of order 64, and gave the size six in 2003. Petr Vojtěchovský and Ian Wanless, who studied the graph that the constructions define, also attribute this calculation to Zhukavets. This work proves that every pair of non-isomorphic 2-groups at quarter distance arises from the cyclic or the dihedral construction.

Drápal came close to this before. The survey of 2001 announced that the differences of any such pair are spread evenly over cosets of a subgroup, and the paper of 2002 proved that a stronger pattern forces the cyclic or dihedral form. The proof here does not use these results. Zhukavets proved the conjecture for several classes of groups, among them the abelian ones, and up to order 32. Drápal and Vojtěchovský later presented both constructions with modular arithmetic.

The proof uses averages of sign functions on finite groups. It is formalized in [Lean](https://lean-lang.org/) with [Mathlib](https://github.com/leanprover-community/mathlib4), and the six groups are identified with [GAP](https://www.gap-system.org/) and its library of small groups.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamQuarterDistanceGroups2026,
  author       = {Graham, Peter},
  title        = {{Disproof of Drápal's conjecture on quarter-distance chains of 2-groups at order 64}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/quarter-distance-groups-v1/results/quarter-distance-groups}},
  doi          = {10.5281/zenodo.25856246}
}
```
