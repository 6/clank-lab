# Lean check

From this directory, run `lake exe cache get` and `lake build`. The project pins Lean v4.34.0 and Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`. Allow about 8 GB of memory and several minutes for a clean build after the download. [Challenge.lean](Challenge.lean) restates the three propositions with their definitions, proves each from the library theorem, and prints and guards their axiom sets.

[ReadingCd/Statements.lean](ReadingCd/Statements.lean) gives the library statements to compare with the paper and with the challenge. It defines the Bruhat order using the reflections and length function of Mathlib's Coxeter system.

- `ClaimInterval3` gives the rank vector `1 7 28 51 38 10 1` for the interval in the universal Coxeter group on three generators.
- `ClaimInterval6` gives the rank vector `1 22 55 60 35 10 1` for Reading's comparison interval in the universal Coxeter group on six generators.
- `ClaimBridge` is the degree-five linear identity for the coefficient of `ccdc`. Under the ab-to-cd expansion, the difference between the coefficients of the words with sole `b` in positions four and five extracts this coefficient. With the flag-number interpretation this gives the difference of the two highest proper rank sizes.

The interval proofs reduce the rank-level cardinalities to distinct reduced subwords and evaluate the finite counts in Lean. They use propositional extensionality, classical choice and quotient soundness. The coefficient identity uses propositional extensionality. The written proof in the [paper](../paper/paper.pdf) supplies the general family and the identification of the comparison interval with the conjectured polytope bound via Reading's Proposition 7.2.
