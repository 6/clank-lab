# Lean proof

Run `lake build` here with the pinned Lean toolchain. There are no third-party Lean dependencies.

[Challenge.lean](Challenge.lean) gives the degree of each spine vertex and the strict star comparisons for the family with a five-vertex spine in Theorem 1. With the paper's choice of parameter, it also gives the lower bound on every maximal independent set. [ZrhCaterpillar.lean](ZrhCaterpillar.lean) defines the caterpillar as a list of leaf counts along a path and counts stars by enumerating independent subsets. It proves that the generator lists every independent subset exactly once and that generating polynomials give the same counts, checks concrete witnesses, and proves the arithmetic inequalities used in the written proof for small ranks.

[AxiomCheck.lean](AxiomCheck.lean) is part of the default build. It guards the axiom reports for the challenge and the proof lemmas. The reported axioms are propext, Classical.choice, and Quot.sound.
