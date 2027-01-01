import NBody.Main

namespace NBody

open MeasureTheory

/-- Corollary 1 (cor:five). The Newtonian ranges in arbitrary dimension and
the two strict power ranges in dimension three, for all positive masses. -/
theorem corollary_one :
    (∀ (d : ℕ), 4 ≤ d → ∀ (m : Fin 5 → ℝ), (∀ i, 0 < m i) →
      ∀ᵐ z : (Fin 5 → EuclideanSpace ℝ (Fin d)) × (Fin 5 → EuclideanSpace ℝ (Fin d)),
        ∃ q p : ℝ → Fin 5 → EuclideanSpace ℝ (Fin d), (q 0, p 0) = z ∧ GlobalSolution 1 m q p) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ (m : Fin 4 → ℝ), (∀ i, 0 < m i) →
      ∀ᵐ z : (Fin 4 → EuclideanSpace ℝ (Fin d)) × (Fin 4 → EuclideanSpace ℝ (Fin d)),
        ∃ q p : ℝ → Fin 4 → EuclideanSpace ℝ (Fin d), (q 0, p 0) = z ∧ GlobalSolution 1 m q p) ∧
    (∀ (α : ℝ), 0 < α → α < 10 / 11 → ∀ (m : Fin 5 → ℝ), (∀ i, 0 < m i) →
      ∀ᵐ z : (Fin 5 → EuclideanSpace ℝ (Fin 3)) × (Fin 5 → EuclideanSpace ℝ (Fin 3)),
        ∃ q p : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 3), (q 0, p 0) = z ∧ GlobalSolution α m q p) ∧
    (∀ (α : ℝ), 0 < α → α < 10 / 17 → ∀ (m : Fin 6 → ℝ), (∀ i, 0 < m i) →
      ∀ᵐ z : (Fin 6 → EuclideanSpace ℝ (Fin 3)) × (Fin 6 → EuclideanSpace ℝ (Fin 3)),
        ∃ q p : ℝ → Fin 6 → EuclideanSpace ℝ (Fin 3), (q 0, p 0) = z ∧ GlobalSolution α m q p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd m hm
    have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have h₁ : min 1 d = 1 := min_eq_left (by omega)
    have h₂ : min 2 d = 2 := min_eq_left (by omega)
    have h₃ : min 3 d = 3 := min_eq_left (by omega)
    have hr : rankSum d 2 = 3 := by
      norm_num [rankSum_eq, sumMin, Finset.sum_range_succ, h₁, h₂]
    apply almost_every_motion_global (N := 5) (d := d) (α := 1)
      (by decide) (by omega) (by norm_num) (by norm_num) m hm
    norm_num [max_lt_iff, exponent₁, exponent₂, exponent₃, hr, h₃]
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro d hd m hm
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h₁ : min 1 d = 1 := min_eq_left (by omega)
    have h₂ : min 2 d = 2 := min_eq_left hd
    have hr : rankSum d 1 = 1 := by
      norm_num [rankSum_eq, sumMin, Finset.sum_range_succ, h₁]
    apply almost_every_motion_global (N := 4) (d := d) (α := 1)
      (by decide) hd (by norm_num) (by norm_num) m hm
    norm_num [max_lt_iff, exponent₁, exponent₂, exponent₃, hr, h₂]
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro α hα hbound m hm
    have hσ : 11 / 5 < 2 / α := (lt_div_iff₀ hα).2 (by linarith)
    have hr : rankSum 3 2 = 3 := by decide
    apply almost_every_motion_global (N := 5) (d := 3) (α := α)
      (by decide) (by decide) hα (by linarith) m hm
    norm_num [max_lt_iff, exponent₁, exponent₂, exponent₃, hr]
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro α hα hbound m hm
    have hσ : 17 / 5 < 2 / α := (lt_div_iff₀ hα).2 (by linarith)
    have hr : rankSum 3 3 = 6 := by decide
    apply almost_every_motion_global (N := 6) (d := 3) (α := α)
      (by decide) (by decide) hα (by linarith) m hm
    norm_num [max_lt_iff, exponent₁, exponent₂, exponent₃, hr]
    exact ⟨by linarith, by linarith, by linarith⟩

end NBody

#print axioms NBody.corollary_one
