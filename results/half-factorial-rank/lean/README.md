# Lean statements and proofs

[Challenge.lean](Challenge.lean) states the bound, sharpness, and Schmid’s conjecture using multisets and submodule spans in Mathlib. A basis identifies the span of the given set with the full coordinate space, so the dimension parameter is its rank. These are proposition definitions. The paper supplies their hand proofs.

[Petal.lean](Petal.lean) proves `Petals.petal_atom`. A list records individual occurrences, including equal terms. Each block projects to a minimal zero-sum list of nonzero terms, its projection sends every term in the other blocks to zero, and each lifted block has the same sum of order equal to the number of blocks. Under precisely these hypotheses the concatenation is an atom at least twice that long. The other proved declaration, `Petals.BinaryExample.two_petals`, checks the four-term atom on the two paths of the binary example. Both declarations have empty axiom lists.

The [toolchain](lean-toolchain) pins Lean 4.19.0. The [manifest](lake-manifest.json) pins Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records its dependencies. Run the commands in the [result README](../README.md#check-it). The build guards the empty axiom lists for the concatenation theorem, three supporting lemmas and the binary example.
