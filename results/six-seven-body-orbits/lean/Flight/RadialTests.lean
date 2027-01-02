import Flight.FlatRate

/-! # The speed tests supplying the radial cap for each charge -/

noncomputable section
namespace SixSeven.Flight.Charge
open NBody Set
variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
  {v C D Q : ℝ} {x y : Config (Fin n)}

def allowance (C D : ℝ) :=
  max (max 1 (Real.sqrt (2*d.upper hm))) (max (C*Real.sqrt (2*d.upper hm)) (Real.sqrt (D*d.upper hm)))

omit [Setting] in
lemma allowance_one (C D : ℝ) : 1 ≤ allowance d hm C D :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma radius_cap (hv : 0 < v) (hs : d.S hm x ≤ 2*s n v) :
    Real.sqrt ‖d.y hm x‖ ≤ Real.sqrt (2*d.upper hm) * v^(-a n/2) := by
  have hu := upper_pos hm d
  have h : ‖d.y hm x‖ ≤ 2*d.upper hm*s n v := by
    linarith [mul_le_mul_of_nonneg_left hs hu.le,d.xy_le hm x,norm_nonneg (d.x x)]
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (by positivity),s,Real.sqrt_eq_rpow (v^(-a n)),
    ← Real.rpow_mul hv.le,show -a n * (1/2) = -a n / 2 by ring]

lemma capped_radial (D : ℝ) (i : Charge) (hi : i = drift ∨ i = boundary)
    (hv : 0 < v) (hs : d.S hm x ≤ 2*s n v) (hp : ‖d.p hm y‖ ≤ C*v) (Q : ℝ) :
    ‖d.p hm y‖ * Real.sqrt ‖d.y hm x‖ ≤ radialCap n i (allowance d hm C D) v Q := by
  have hc : C*Real.sqrt (2*d.upper hm) ≤ allowance d hm C D :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  refine (mul_le_mul hp (radius_cap d hm hv hs) (Real.sqrt_nonneg _)
    ((norm_nonneg _).trans hp)).trans ?_
  refine le_trans ?_ (b := allowance d hm C D * (v*v^(-a n/2))) ?_
  · rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  rcases hi with rfl|rfl <;> simp [radialCap,extra,cap,Real.rpow_sub hv,Real.rpow_one,
    Real.rpow_neg hv.le,div_eq_mul_inv]

lemma slow_radial (C Q : ℝ) (hp : d.S hm x * ‖d.p hm y‖^2 ≤ D) (v : ℝ) :
    ‖d.p hm y‖ * Real.sqrt ‖d.y hm x‖ ≤ radialCap n slow (allowance d hm C D) v Q := by
  have hc : Real.sqrt (D*d.upper hm) ≤ allowance d hm C D :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  simp only [radialCap,cap,extra,pow_zero,Real.rpow_zero,mul_one,div_one]
  refine le_trans (Real.le_sqrt_of_sq_le ?_) hc
  rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
  have hy : ‖d.y hm x‖ ≤ d.upper hm * d.S hm x := by linarith [d.xy_le hm x,norm_nonneg (d.x x)]
  linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg ‖d.p hm y‖),
    mul_le_mul_of_nonneg_right hp (upper_pos hm d).le]

lemma fast_radial (C D : ℝ) (hv : 0 < v) (hq : 0 < Q) (hs : d.S hm x ≤ 2*s n v)
    (hp : Q*‖d.p hm y‖ ≤ v^(0.32:ℝ)) :
    ‖d.p hm y‖ * Real.sqrt ‖d.y hm x‖ ≤ radialCap n fast (allowance d hm C D) v Q := by
  have hc : Real.sqrt (2*d.upper hm) ≤ allowance d hm C D :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  simp only [radialCap,cap,extra,pow_one]
  rw [le_div_iff₀' hq,← mul_assoc]
  refine (mul_le_mul hp (radius_cap d hm hv hs) (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [show (0.32:ℝ)-a n/2 = 0.32+ -a n/2 by ring, Real.rpow_add hv,mul_left_comm]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end SixSeven.Flight.Charge
