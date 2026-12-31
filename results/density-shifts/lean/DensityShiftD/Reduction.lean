import DensityShiftD.CutPaste
import DensityShiftD.Planar

/-!
# The final statement from the construction, and the control `a ≥ d`
-/

namespace DensityShiftD

/-- The reduction: for `d ≥ 3` the construction is the only thing left to supply; `d = 2` is the
finished planar theorem. -/
theorem main_of_inputs
    (h : ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, (d : ℝ) - 1 < a → a < d → Inputs (densityShift d a)) :
    ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, (d : ℝ) - 1 < a → a < d → ¬ IsSofic (densityShift d a) := by
  intro d hd a h1 h2
  rcases hd.eq_or_lt with rfl | hd
  · exact not_sofic_two (by push_cast at h1; linarith) (by exact_mod_cast h2)
  · exact not_sofic_of_inputs (h d hd a h1 h2)

/-- A control on the definitions: for `a ≥ d` the density shift is the full shift, which is
sofic. -/
theorem densityShift_sofic_of_le (d : ℕ) (a : ℝ) (ha : (d : ℝ) ≤ a) :
    IsSofic (densityShift d a) := by
  refine ⟨Bool, inferInstance, fun _ _ _ => True, id, ?_⟩
  ext x
  refine ⟨fun _ => ⟨x, by simp, rfl⟩, fun _ n hn u => ?_⟩
  have h1 : cubeCount x u n ≤ n ^ d := by
    refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
    simp [cube, Fintype.card_piFinset]
  calc (cubeCount x u n : ℝ) ≤ ((n ^ d : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (n : ℝ) ^ (d : ℝ) := by push_cast; rw [Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha

end DensityShiftD
