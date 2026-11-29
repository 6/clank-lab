import TauExt.InputsC
import Tau.Exposure

namespace TauNewton

/-- A vertex admits an integral exposing weight in an open quadrant. -/
theorem exposureC (S : Finset PointC) (p : PointC) (hp : IsVertex S p) :
    ∃ σ, ExposedInC S σ p := by
  let axis (b : Bool) : Point := if b then (0, 1) else (1, 0)
  have haxis : ∀ b, axis b ≠ 0 := by
    intro b
    cases b <;> norm_num [axis, Prod.mk_eq_zero]
  obtain ⟨w, hadm, hw⟩ := expose_input axis haxis S p hp
  have hx : w.1 ≠ 0 := by simpa [axis, wt] using hadm false
  have hy : w.2 ≠ 0 := by simpa [axis, wt] using hadm true
  have hsign (x : ℤ) (h : x ≠ 0) : 0 < signedC (decide (x < 0)) x := by
    by_cases hneg : x < 0
    · simp [signedC, hneg]
    · simp [signedC, hneg]
      omega
  exact ⟨(decide (w.1 < 0), decide (w.2 < 0)), hp.1, w, hsign _ hx, hsign _ hy, hw⟩

end TauNewton
