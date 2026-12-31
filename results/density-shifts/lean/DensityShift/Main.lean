import DensityShift.Params
import DensityShift.General

/-!
# Density shifts of exponent strictly between 1 and 2 are not sofic
-/

namespace DensityShift

/-- **Main theorem.** For every real `a` with `1 < a < 2`, the density shift `S_a` is not the
letter-to-letter image of a nearest-neighbour shift of finite type. -/
theorem densityShift_not_sofic : ∀ a : ℝ, 1 < a → a < 2 → ¬ IsSofic (densityShift a) :=
  main_of_inputs fun _ h1 h2 => inputs_densityShift h1 h2

/-- The same with the general definition of sofic: arbitrary finite sets of forbidden finite
patterns, arbitrary block codes. -/
theorem densityShift_not_soficGeneral :
    ∀ a : ℝ, 1 < a → a < 2 → ¬ IsSoficGeneral (densityShift a) :=
  fun a h1 h2 h => densityShift_not_sofic a h1 h2 h.isSofic

/-- A control on the definitions: for `a ≥ 2` the density shift is the full shift, which is
sofic. -/
theorem densityShift_sofic_of_two_le (a : ℝ) (ha : 2 ≤ a) : IsSofic (densityShift a) := by
  refine ⟨Bool, inferInstance, fun _ _ => True, fun _ _ => True, id, ?_⟩
  ext x
  refine ⟨fun _ => ⟨x, by simp, by simp, rfl⟩, fun _ n hn u v => ?_⟩
  have h1 : squareCount x u v n ≤ n * n := by
    refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
    simp
  have h2 : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ a :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha
  calc (squareCount x u v n : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (n : ℝ) ^ (2 : ℝ) := by push_cast; norm_num; ring
    _ ≤ _ := h2

end DensityShift
