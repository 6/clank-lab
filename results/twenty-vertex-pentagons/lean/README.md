# Lean proof

With [elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake exe cache get
lake build
```

[Challenge.lean](Challenge.lean) states the paper's results, writes out the definitions they use and lists the axioms. The definitions themselves are in [DW/Defs.lean](DW/Defs.lean).

- `Challenge.ice_eq_tilings` is Theorem 2, for all `n` and `k`.
- `Challenge.alternating` is Theorem 3, proved in the files `DW/Core*.lean`.
- `Challenge.column_formula` is Lemma 4, proved in the files `DW/Ice*.lean`.
- `Challenge.tiling_determinant` is Lemma 5. The Lindström–Gessel–Viennot step is in [DW/LGV.lean](DW/LGV.lean) and the reflection in [DW/Reflect.lean](DW/Reflect.lean).
- `Challenge.node_spaces` is Proposition 6, for the nodes of the paper. It is proved in the files `DW/Nodes*.lean` for any nodes that satisfy the conditions `Generic` in [DW/Defs.lean](DW/Defs.lean).
- `Challenge.coalescing` is Proposition 7, proved in the files `DW/Limit*.lean`.

## What Lean does not cover

Proposition 1, the step from domino tilings to families of nonintersecting Schröder paths, is cited from Section 6.3.2 of Di Francesco and Guitter's paper. In Lean, `tilingCount` counts the families of paths.

## Where the proofs differ from the paper

- For Lemma 4, the induction step scans one column row by row and keeps two sums, one for each state of the vertical edge. The paper sums over departures and cancels marked pairs.
- For Proposition 6, the independence of the two classes in Appendix A is proved from the degree bounds alone. The paper uses the symmetry of the nodes.
- For Theorem 3, a continuity argument replaces the complementary minors of Appendix B.

The build pins Lean 4.34.0 and one Mathlib commit. It fails if a result uses any axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
