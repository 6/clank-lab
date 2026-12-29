# The triangle packings in Lean

With [elan](https://github.com/leanprover/elan) installed, run these commands in this directory.

```sh
lake exe cache get
lake build TrianglePacking.KernelTable1
lake build TrianglePacking.KernelTable2
lake build
```

The project pins Lean 4.34.0 and Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`.
[Challenge.lean](Challenge.lean) states both headline theorems, including the definitions of the triangular number `T`, the packing predicate `Fits`, the least side `L` and the contacts. The side measures the triangle of centers. The points must be at mutual distances of at least one.

## Statements and axioms

[PaperAudit.lean](PaperAudit.lean) and [Challenge.lean](Challenge.lean) contain the output of `#print axioms` next to each command. The build fails if that output changes. For example,

```text
'TrianglePacking.tight' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All eleven numbered statements use only these standard axioms. The parameter check `table_parameters` uses no axioms. Names in the table are relative to `TrianglePacking`.

| Paper | File | Declaration |
| --- | --- | --- |
| Theorem 1, cost of extra disks | [Graham.lean](Graham.lean) | `tight`, `fixed` |
| Theorem 2, T(2k) + 1, k ≥ 734 | [Explicit.lean](Explicit.lean) | `even_packing` |
| Theorem 2, T(2k + 1) + 1, k ≥ 734 | [Explicit.lean](Explicit.lean) | `odd_packing` |
| Theorem 2, T(3k + 1) + 2, k ≥ 759 | [Explicit.lean](Explicit.lean) | `two_packing` |
| Lemma 3, distances across an edge | [Edge.lean](Edge.lean) | `Slit.edge_a`, `Slit.edge_b` |
| Lemma 4, chain in a slit | [Chain.lean](Chain.lean) | `Slit.chain`, `Slit.wide` |
| Lemma 5, nesting | [Nest.lean](Nest.lean) | `Slit.nest` |
| Lemma 6, stretching a layer | [RealLayer.lean](RealLayer.lean) | `RealLayer.stretch` |
| Proposition 7, 23 certificate rows | [Certificates.lean](Certificates.lean) | `table_parameters`, `table_layers` |
| Proposition 8, rippled patterns | [Props.lean](TrianglePacking/Props.lean) | `Pattern.prop` |
| Proposition 9, cage in the odd family | [Explicit.lean](Explicit.lean) | `odd_excess` |
| Lemma 10, monotonicity | [Props.lean](TrianglePacking/Props.lean) | `z_lemma` |
| Proposition 11, 1,037,521 disks | [Single.lean](Single.lean), [Explicit.lean](Explicit.lean) | `single`, `single_packing` |

[Oler.lean](Oler.lean) proves the triangle case of Oler's inequality used in Theorem 1. The area estimate in [OlerGeometry.lean](OlerGeometry.lean) follows [Folkman and Graham, Lemma 1](https://doi.org/10.4153/CMB-1969-096-7). For Proposition 11, [SingleData.lean](SingleData.lean) supplies the 12,925 points in the bottom nine rows. The kernel checks these rows before scaling. The proof adds the lifted lattice rows analytically.

[Main.lean](TrianglePacking/Main.lean) uses [KernelTable1.lean](TrianglePacking/KernelTable1.lean) and [KernelTable2.lean](TrianglePacking/KernelTable2.lean) to check all 23 rows in the kernel. [TableParser.lean](TrianglePacking/TableParser.lean) supports the second table. [KernelOdd.lean](TrianglePacking/KernelOdd.lean) and [KernelCage.lean](TrianglePacking/KernelCage.lean) prove the odd ripple and cage bounds in the kernel.

Only the seven tests in [Controls.lean](TrianglePacking/Controls.lean) use `native_decide`, which trusts Lean's compiler. They accept one layer and reject six alterations. No theorem listed above depends on these tests.

The three comparisons in `Challenge` assume nonnegative excess. `Fits.excess_nonneg`, defined in [Graham.lean](Graham.lean#L30) and applied in [Explicit.lean](Explicit.lean), derives it from feasibility using Oler's inequality. Each comparison applies to any feasible packing satisfying the stated contacts. The proof neither asserts existence of such a pattern nor identifies its contacts with the 1995 drawings. That identification requires reading the original paper.
