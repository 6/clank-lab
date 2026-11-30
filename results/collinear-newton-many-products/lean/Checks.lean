import Challenge
import Tau
import TauW

/-!
# Checks: the theorem, its axioms, and small tests of the definitions
-/

namespace Challenge

theorem theoremW : TheoremW := by
  obtain ⟨V, hV⟩ := TauNewton.claimW
  exact ⟨V, fun K _ k m f hf => hV K k m f hf⟩

/-- info: 'Challenge.theoremW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theoremW

/-! Small tests of the definitions. -/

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

/-- The definitions in this file are the ones the development uses. -/
example : @IsVertex = @TauNewton.IsVertex := by
  funext S p
  rfl

example {K : Type} [Field K] (F : AddMonoidAlgebra K (ℤ × ℤ)) :
    numVertices F = TauNewton.numVertices F := rfl

example {K : Type} [Field K] (f : AddMonoidAlgebra K (ℤ × ℤ)) :
    IsCollinear f ↔ TauNewton.IsCollinear f := Iff.rfl

end Challenge
