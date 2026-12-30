# Checking the packings

Install [elan](https://github.com/leanprover/elan), then run here

```sh
lake exe cache get
lake build
```

The pins are Lean 4.34.0 and Mathlib at `5ed2965256430c3649e86755f9576b54eca72435`.
Only the imported part of Mathlib is needed. To download less, replace the first command with

```sh
lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' *.lean Rectangle/*.lean Eleven/*.lean | sort -u)
```

Start with [Challenge.lean](Challenge.lean). It restates the disk and grid tests, applies the proofs, writes out the sides and centers of the optimal packing of eleven disks, checks one tangent pair and one overlapping pair, and fails if the reported axiom lists change.

* [Disks](Rectangle/Disks.lean) defines containment and disjoint interiors pointwise. This file divides the density by π. It includes the strict example for eleven. [Rectangle.lean](Rectangle.lean) joins the upper bounds and the attaining examples.
* [Near](Near.lean) defines a matching by a bijection and proves the local estimate. [Nine](Nine.lean) and [Ten](Ten.lean) give the two global estimates. [Margin](Margin.lean) supplies the rational inequalities as Lean proofs. No generator or external table is needed.
* [Deductions](Deductions.lean) uses Lebesgue measure to compute the covered fraction. It proves the constructions for every positive radius, applies the stability bounds to disks and classifies equality by the dimensions and centers of each grid. The build fails if any of the 28 guarded axiom lists changes.
* [Eleven](Eleven.lean) collects the results for eleven disks. [Statement](Eleven/Statement.lean) defines the packing and reduces the theorem to four parts. [Ends](Eleven/Ends.lean) gives the construction and excludes narrow rectangles. [Checker](Eleven/Checker.lean) defines the interval steps in whole ten-thousandths of a diameter, [Sound](Eleven/Sound.lean) proves that they never discard a real packing, and [Certificates](Eleven/Certificates.lean) lists them for all 252 cases. [Cover](Eleven/Cover.lean) shows that the cases cover every packing. [Rigidity](Eleven/Rigidity.lean) identifies the packing exactly, and [Coverage](Eleven/Coverage.lean) gives the covered fraction. A search program found the steps. The proof does not depend on it.

## Independent checks

The whole package, including Deductions.lean and the proofs for eleven disks, was exported with `lean4export` (at 076e8e57) and replayed in Nanoda 0.4.33, a separate implementation of Lean's kernel. Nanoda accepted all 49,928 declarations that the package needs. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. It rejected an export in which the statement of `Eleven.optimalEleven` had been replaced by another.

Lean rejects the list of cases when one interval of widths is removed, and rejects the steps when the first column of one division is made wider.
