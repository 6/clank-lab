import BoundaryComparison
import IntegralPointPresentation
import PlumbingString
import ArrangementOrder

/-! Local statements used in the written proof of Sugawara's conjecture.
The four global incidence arguments are given in the paper. -/

-- At a quadruple crossing of six lines the terminal slope is (0,3).
example : (PlumbingString.finish (PlumbingString.digits 6 (6 - 4))
    (PlumbingString.first 6) (PlumbingString.second 6 4)).2 = (0, 3) := by
  have h := PlumbingString.normalized_string 6 4 (by decide) (by decide)
  apply Prod.ext
  · exact h.1
  · have e := h.2.2.1
    change 2 * _ = 6 at e
    omega

-- For a pencil the string is a single edge.
example : (PlumbingString.finish (PlumbingString.digits 6 (6 - 6))
    (PlumbingString.first 6) (PlumbingString.second 6 6)).2 = (0, 1) := by
  have h := PlumbingString.normalized_string 6 6 (by decide) (by decide)
  apply Prod.ext
  · exact h.1
  · have e := h.2.2.1
    change 6 * _ = 6 at e
    omega

#check BoundaryComparison.quotientKernelEquivTorsion
#check BoundaryComparison.integralPointQuotient_mk_eq_zero_iff
#check BoundaryComparison.pointQuotient_double_mk_eq_zero_iff
#check ArrangementOrder.noRich_large
#check ArrangementOrder.rich_k_two
#check ArrangementOrder.rich_k_ge_three

/-- info: 'PlumbingString.normalized_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PlumbingString.normalized_string

/-- info: 'BoundaryComparison.quotientKernelEquivTorsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BoundaryComparison.quotientKernelEquivTorsion

/-- info: 'BoundaryComparison.integralPointQuotient_mk_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BoundaryComparison.integralPointQuotient_mk_eq_zero_iff

/-- info: 'ArrangementOrder.rich_k_ge_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArrangementOrder.rich_k_ge_three
