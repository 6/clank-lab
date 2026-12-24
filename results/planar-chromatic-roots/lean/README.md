# Lean proof

With [elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake exe cache get
lake build
```

[Challenge.lean](Challenge.lean) writes out planarity, chromatic polynomials and the set of real chromatic roots using only Mathlib, states the results and lists the axioms they use.

- `Challenge.thomassen_conjecture` is Theorem 1.
- `Challenge.negative_values` is Theorem 2.
- `Challenge.dense_two_four` is Corollary 3.
- `Challenge.dense_full` is Corollary 4. It takes Thomassen's theorem for the interval from 32/27 to 2 as a hypothesis.
- `Challenge.not_positive` is Corollary 5.
- `Challenge.negative_of_disks` is Proposition 8. Its hypothesis `MactabiDisks` is the part we use of Proposition 2.2 of [Mactabi's preprint](https://arxiv.org/abs/2610.23989), which is not checked here.
- `Challenge.chromatic_unique` and `Challenge.chromatic_ne_zero` say that every finite graph has exactly one chromatic polynomial and that it is not zero.
- `PCD.exists_real_eigenvalue_ge` in [PCD/Positivity.lean](PCD/Positivity.lean) is Lemma 6.
- `PCD.near_root` in [PCD/Density.lean](PCD/Density.lean) is Proposition 7.

The proof is in the `PCD` folder.

- [Planar.lean](PCD/Planar.lean), [Glue.lean](PCD/Glue.lean) and [AddVertex.lean](PCD/AddVertex.lean) handle straight-line drawings and gluing rings around a drawn graph.
- [Count.lean](PCD/Count.lean), [Fast.lean](PCD/Fast.lean) and [State.lean](PCD/State.lean) count colorings by their pattern on the rim.
- [Rings.lean](PCD/Rings.lean), [RightTable.lean](PCD/RightTable.lean), [RightMatrix.lean](PCD/RightMatrix.lean), [Caps.lean](PCD/Caps.lean), [Inequality.lean](PCD/Inequality.lean) and [Tower.lean](PCD/Tower.lean) prove Section 2 of the paper.
- [Upper.lean](PCD/Upper.lean) proves Appendix A, and [Paths.lean](PCD/Paths.lean) and [Density.lean](PCD/Density.lean) prove Section 3 and Appendix B. [Below.lean](PCD/Below.lean) has the complete graphs for Corollary 5.
- [Double.lean](PCD/Double.lean), [DoubleSum.lean](PCD/DoubleSum.lean) and [DiskCount.lean](PCD/DiskCount.lean) prove Appendix C.

In [Upper.lean](PCD/Upper.lean) the graph has one more vertex, a leaf outside the strip, so the values there are those of the paper times $x-1$.

The build pins Lean 4.34.0 and one Mathlib commit. It fails if a result uses any axiom beyond `propext`, `Classical.choice` and `Quot.sound`. Tutte's theorem and the general three-term form in Section 2 of the paper are not formalized; Lean computes the matrices of the rings used directly.
