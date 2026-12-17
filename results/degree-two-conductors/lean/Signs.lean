import Reduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace KPR

theorem plus_allowed : Allowed ((3 + Real.sqrt 5) / 2) := by
  refine Or.inr ⟨5, by decide, ?_⟩
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem allowed_ge_one {q : ℝ} (hq : Allowed q) : 1 ≤ q := by
  rcases hq with large | ⟨m, hm, rfl⟩
  · linarith
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp := Real.pi_pos
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0 ≤ Real.pi / (m : ℝ)) (by linarith : Real.pi / 3 ≤ Real.pi)
    (div_le_div_of_nonneg_left hp.le (by norm_num) hm')
  rw [Real.cos_pi_div_three] at hcos
  nlinarith [sq_nonneg (Real.cos (Real.pi / m) - 1/2)]

theorem minus_excluded : ¬ Allowed ((3 - Real.sqrt 5) / 2) := by
  intro h
  nlinarith [allowed_ge_one h, Real.sqrt_nonneg 5,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

#print axioms plus_allowed
#print axioms minus_excluded
end KPR
