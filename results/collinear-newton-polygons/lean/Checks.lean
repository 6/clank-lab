import Challenge
import Tau
import TauExt

/-!
# Checks: the three theorems, their axioms, and small tests of the definitions
-/

namespace Challenge

theorem theoremA : TheoremA := by
  intro K _ m f g hf hg
  exact TauNewton.claim m f g hf hg

theorem theoremB : TheoremB := by
  intro K _ m f g hf hg
  exact TauNewton.claimB m f g hf hg

theorem theoremC : TheoremC := by
  intro K _ u v huv k m f hf
  exact TauNewton.claimC u v huv k m f hf

/-- info: 'Challenge.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theoremA

/-- info: 'Challenge.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theoremB

/-- info: 'Challenge.theoremC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theoremC

/-! Small tests of the vertex definition. -/

/-- A corner of the unit square is a vertex. -/
example : IsVertex {(0, 0), (1, 0), (0, 1), (1, 1)} (0, 0) :=
  ⟨by decide, (1, 1), by decide⟩

/-- The midpoint of a segment is not a vertex. -/
example : ¬ IsVertex {(0, 0), (1, 0), (2, 0)} (1, 0) := by
  rintro ⟨-, w, hw⟩
  have h0 := hw (0, 0) (by decide) (by decide)
  have h2 := hw (2, 0) (by decide) (by decide)
  simp only [mul_zero, add_zero, mul_one] at h0 h2
  omega

end Challenge
