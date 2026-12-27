# Lean proof: counting graphs of bounded tree-width

Lean 4.34.0 with Mathlib 4.34.0. `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` pin Lean and every dependency. There is no `sorry`, no `native_decide` and no added axiom. The build checks that the theorems below use only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake exe cache get
lake build
```

## Statements

`Challenge.lean` states the main results and writes out every definition that Mathlib lacks. Start there.

| Paper | Lean | Published theorem assumed |
| --- | --- | --- |
| Theorem 1, both parts with the same growth constant (`ρ` in Lean) | `Challenge.unlabelled_count` | `Theorem13` |
| Theorem 2, subcriticality | `Challenge.labelled_subcritical` | none |
| Theorem 2 with the count | `Challenge.labelled_count` | `Theorem8` |
| Corollary 1 | `Challenge.scaling_limit` | `Theorem51` |
| Section 6, block-stable and every condition of the published definition | `Challenge.unlabelled_subcritical` | none |
| Lemma 3(a), (b), (c) | `BTW.expCount`, `BTW.orderedCliques`, `BTW.balancedBag` | none |
| Lemma 4(i), (ii) | `BTW.cutLabelled`, `BTW.cutDecorated` | none |
| Lemma 5(a), (b) | `BTW.pairsCritical`, `BTW.orbitsCritical` | none |
| Proposition 6 | `BTW.fewOrbitsCritical` | none |
| Lemmas 7 to 11 | `BTW.piecesCritical`, `BTW.selectComponents`, `BTW.splitLemma`, `BTW.decodeLemma`, `BTW.manyCopied` | none |

All of this holds for every `t ≥ 1`. Lemma 4(ii) and Lemma 10 are stated for colors from any set, and `blkWeight_eq` in `CutUnl.lean` identifies the decorated blocks. The lemmas are in `Steps.lean`, `Count.lean` and `Facts.lean`.

## The published theorems

They are assumptions, visible in the types of the results that use them.

- `Theorem8` and `Theorem13` are Theorems 8 and 13 of M. Drmota, É. Fusy, M. Kang, V. Kraus and J. Rué, *Asymptotic study of subcritical graph classes*, SIAM J. Discrete Math. 25 (2011), 1615–1651, arXiv:1003.4699.
- `Theorem51` is Theorem 5.1 of K. Panagiotou, B. Stufler and K. Weller, *Scaling limits of random graphs from subcritical classes*, Ann. Probab. 44 (2016), 3291–3334, in the numbering of arXiv:1411.1865.

Each is stated for all block-stable classes. None mentions tree-width, and applying them needs the proof that this class is block-stable and subcritical. `Theorem51` asserts less than the published theorem, which also gives the constant.

The Brownian tree is described by `IsCRT`: a random compact metric space coded by the norm of a Brownian bridge in dimension three, which has the law of the normalized Brownian excursion. The theorems `CodedBy.unique` and `space_spec` in `Scaling.lean` check that a function codes at most one compact metric space, and that a graph gives the metric space it should.

## Subcriticality in the paper and in Lean

The paper compares the radii of convergence of `C` and `B`. `LabelledSubcritical` uses `C•` and `B'`, which have the same radii, since differentiating a power series and multiplying it by the variable keep its radius. The value at the radius is the limit from below, because the coefficients are nonnegative. For unlabeled graphs the paper asks that `Φ_y` be analytic at `(r, R(r))`. `UnlabelledSubcritical` asks that this series be finite at a point that is larger in both coordinates. As its coefficients are nonnegative, it then converges absolutely on an open polydisc around the origin that contains `(r, R(r))`, and is analytic there.

## Where Lean takes another route than the paper

- The labeled second moment, `∑ k (k - 1) b_k ≤ τ`, comes from an injection that joins rooted graphs along a labeled block. The paper differentiates equation (1.1) instead, which Lean neither states nor uses (`LabMoment`, `Labelled`).
- The total weight of descriptions is bounded by one induction on the size of a piece, without skeletons of descriptions (`Step`, `Few`).
- The split of a piece has other constants (`Splits`). `Rec` records only the conditions in Lemma 11(a) and (b), for any splitting in the sense of Appendix A. A splitting has a fixed number of parts there, and some of them may be empty.
- For automorphisms without fixed vertices, the block that is mapped to itself is found by component sizes and not in the tree of blocks (`Centre`).
- The inequality between `Z_C(0, x², x³, …)` and `Φ(x, 0)` is proved for the values at every `x` in `[0, ∞]`, which is enough for the radius of convergence. The paper proves it for each coefficient (`q_le` in `Fixed`).

## Where the steps are

| Step | Files |
| --- | --- |
| Tree-width, blocks, pieces | `Basic`, `Width`, `Facts`, `Count`, `Pieces` |
| Cutting a block at a bag | `Cut`, `CutUnl`, `LabCut`, `Bootstrap` |
| Second moments | `Moment`, `LabMoment` |
| Few orbits | `Splits`, `Decode`, `Select`, `Many`, `Step`, `Few` |
| Block-stable and subcritical | `Stable`, `Crit`, `Beyond`, `Labelled`, `Radius`, `Burnside`, `Centre`, `Fixed` |
| Connected graphs | `Transfer`, `Multi`, `Connected` |
| Published theorems and conclusions | `Published`, `Scaling`, `MainLab`, `Main` |
