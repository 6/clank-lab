# Checking the packings

Install [elan](https://github.com/leanprover/elan), then run here

```sh
lake exe cache get
lake build
```

The pins are Lean 4.34.0 and Mathlib at `5ed2965256430c3649e86755f9576b54eca72435`.
Only the imported part of Mathlib is needed. To download less, replace the first command with

```sh
lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' *.lean Rectangle/*.lean | sort -u)
```

Start with [Challenge.lean](Challenge.lean). It restates the disk and grid tests, applies the proofs, checks one tangent pair and one overlapping pair, and fails if the reported axiom lists change.

* [Disks](Rectangle/Disks.lean) defines containment and disjoint interiors pointwise. This file divides the density by π. It includes the strict example for eleven. [Rectangle.lean](Rectangle.lean) joins the upper bounds and the attaining examples.
* [Near](Near.lean) defines a matching by a bijection and proves the local estimate. [Nine](Nine.lean) and [Ten](Ten.lean) give the two global estimates. [Margin](Margin.lean) supplies the rational inequalities as Lean proofs. No generator or external table is needed.
* [Deductions](Deductions.lean) uses Lebesgue measure to compute the covered fraction. It proves the constructions for every positive radius, applies the stability bounds to disks and classifies equality by the dimensions and centers of each grid. The build fails if any of the 28 guarded axiom lists changes.

## Independent checks

The original area proof passed `leanchecker --fresh` and all 26 file hashes matched. A separate Nanoda check covered 10,148 declarations for the stability proofs and local rigidity.

A later check of the combined package used `lean4export` and Nanoda 0.4.33. Nanoda replayed all 10,373 declarations needed for the 214 project declarations, including the area and stability proofs. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. That replay predates the addition of Deductions.lean and does not cover it.
