# Lean statements

Run `lake build` in this directory after fetching the Mathlib cache as described in the [result README](../README.md). The toolchain is Lean 4.34.0. The Lake manifest pins Mathlib at `5ed2965256430c3649e86755f9576b54eca72435`.

| File | What Lean checks |
| --- | --- |
| [BoundaryComparison.lean](BoundaryComparison.lean) | For an integral map and compatible sublattices, the kernel of the quotient map modulo the reduced integral kernel is the torsion of the restricted cokernel under the stated finiteness and torsion-freeness hypotheses. |
| [PointRelations.lean](PointRelations.lean) | The local point columns give exactly the zero-sum condition and the pairwise congruences. |
| [IntegralPointPresentation.lean](IntegralPointPresentation.lean) | Integral representatives give the same local quotient and kernel. |
| [PlumbingString.lean](PlumbingString.lean) | The integral continued-fraction operations preserve determinant and span and give the endpoint coordinates, including a single edge. |
| [ArrangementOrder.lean](ArrangementOrder.lean) | The order, incidence and Euler hypotheses imply the inequalities used in the classification. Two finite-set arguments give small-degree multiplicity bounds. |
| [Challenge.lean](Challenge.lean) | The build checks named theorem types, two six-line endpoint examples and the axiom reports. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. |

Each theorem is a stand-alone statement whose hypotheses the written proof supplies. Lean checks only the arithmetic implications in the classification. The written proof supplies their inputs: the order bound, the Euler characteristic identity and the count at a point of largest multiplicity, the bound on outside lines, the inequality on the number of points, and Langer's bound. The following steps also have written proofs only. They are the identification of the restricted cokernel with Sugawara's plumbing matrix (Lean checks the string identities it uses), the computation of the integral kernel and cokernel of $D$ and of the global incidence kernel, the free direct-summand splitting in part (1), and the reduction of part (3) to arrangements with no point on all but one or two lines. Section 4 of the paper lists the theorems and these written steps, and Appendix A states the cited topological and incidence theorems. [Paper](../paper/paper.pdf)
