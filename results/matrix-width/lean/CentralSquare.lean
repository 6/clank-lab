import Transfer
import Primary
import Mathlib.Algebra.Central.Basic

namespace Width.Division
variable {F D : Type} [Field F] [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]

theorem central_iff_range (x : D) : x ∈ Set.center D ↔ x ∈ Set.range (algebraMap F D) := by
  change x ∈ Subalgebra.center F D ↔ _
  rw [Algebra.IsCentral.mem_center_iff]
  exact exists_congr fun a => eq_comm

theorem square_center_iff :
    (∃ x : D, x ∉ Set.center D ∧ x ^ 2 ∈ Set.center D) ↔ SquareNoncentral F D := by
  simp only [SquareNoncentral, central_iff_range (F := F)]

theorem quadratic_of_test [Algebra ℂ D] {n : ℕ} (piD : SamePI D n)
    (t : Challenge.test n) : QuadraticSubfield F D :=
  quadraticSubfield_of_squareNoncentral (square_center_iff.mp (element_of_test piD t))

theorem element_of_quadratic [CharZero F] (h : QuadraticSubfield F D) :
    ∃ x : D, x ∉ Set.center D ∧ x ^ 2 ∈ Set.center D :=
  (square_center_iff (F := F)).mpr (squareNoncentral_of_quadraticSubfield h)

end Width.Division
