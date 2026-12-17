import CentralSquare
import SplitTransfer

namespace Width.Division
theorem all_of_test (G : GSInputs) {n : ℕ} (h : Challenge.test n) : AllQuadratic n := by
  intro F D _ _ _ _ _ _ dim
  let _ : Algebra ℂ D := Algebra.compHom D (algebraMap ℂ F)
  have : IsScalarTower ℂ F D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact quadratic_of_test (PI_division_iff G dim) h

/-- info: 'Width.Division.all_of_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_of_test
end Width.Division
