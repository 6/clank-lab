import Flight.Impact

/-! # Inverse square budgets with a corrected velocity

The angular estimate concerns X, whereas Z has derivative U. Only the
accumulated correction between those two curves enters the projection. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped RealInnerProductSpace

variable [Setting] {X Z U : ℝ → Space} {L V : Space} {a b J A R T : ℝ}

lemma constant_budget (hab : a ≤ b) (hx : ContinuousOn X (Icc a b)) (hr : 0 < R)
    (h : ∀ t ∈ Icc a b, R ≤ ‖X t‖) :
    (∫ t in a..b, 1 / ‖X t‖^2) ≤ (b-a)/R^2 := by
  have hc : ContinuousOn (fun t => 1 / ‖X t‖^2) (Icc a b) :=
    continuousOn_const.div (hx.norm.pow 2) fun t ht => pow_ne_zero _ (hr.trans_le (h t ht)).ne'
  refine (intervalIntegral.integral_mono_on hab (by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hab])
    (intervalIntegrable_const (c := 1/R^2)) (fun t ht => by have := h t ht; gcongr)).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one_div]

lemma corrected_budget (hab : a ≤ b) (hx : ContinuousOn X (Icc a b))
    (hj : 0 < J) (ha : 0 < A)
    (hz : ∀ t ∈ Icc a b, HasDerivAt Z (U t) t)
    (hu : ∀ t ∈ Icc a b, 2 * ‖U t - V‖ ≤ ‖V‖)
    (he : ∀ t ∈ Icc a b, A * ‖V‖ * ‖Z t - X t‖ ≤ J)
    (hm : ∀ t ∈ Icc a b, J ≤ A * ‖V‖ * ‖X t‖) :
    (∫ t in a..b, 1 / ‖X t‖^2) ≤ (2*(A^2+4))*Real.pi / J := by
  have hv : 0 < A * ‖V‖ := pos_of_mul_pos_left
    (hj.trans_le (hm _ (left_mem_Icc.mpr hab))) (norm_nonneg _)
  apply angle_budget (d := fun t => ⟪Z t,V⟫) (D := fun t => ⟪U t,V⟫)
    hab hj (by positivity) hx
  · intro t ht
    simpa using (hz t ht).inner ℝ (hasDerivAt_const t V)
  intro t ht
  have hd : ‖V‖^2 ≤ 2*⟪U t,V⟫ := by
    have h := (abs_le.mp (abs_real_inner_le_norm (U t - V) V)).1
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
    nlinarith [mul_le_mul_of_nonneg_right (hu t ht) (norm_nonneg V)]
  have hs := le_of_mul_le_mul_left ((he t ht).trans (hm t ht)) hv
  have hq : |⟪Z t,V⟫| ≤ 2*‖X t‖*‖V‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (by linarith [norm_sub_norm_le (Z t) (X t)]) (norm_nonneg _))
  refine (add_le_add (pow_le_pow_left₀ hj.le (hm t ht) 2)
    (show ⟪Z t,V⟫^2 ≤ (2*‖X t‖*‖V‖)^2 by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2)).trans ?_
  linear_combination (A^2+4)*‖X t‖^2 * hd

def turnFactor : ℝ := 8 * Setting.d

lemma turn_pos : 0 < turnFactor := by
  have hd : 0 < Setting.d := Nat.lt_of_succ_lt Setting.two_le
  unfold turnFactor
  positivity

lemma turn_floor (hj : 0 < area L V) (hu : 2 * ‖U a - V‖ ≤ R) (hv : ‖V‖ ≤ R)
    (he : ∀ i j, 2 * Setting.d * |minor (X a) (U a) i j - minor L V i j| ≤ area L V) :
    area L V ≤ turnFactor * R * ‖X a‖ := by
  have hh : ‖U a‖ ≤ 2*R := by linarith [norm_sub_norm_le (U a) V,norm_nonneg V]
  refine (impact_floor hj he).trans ?_
  unfold turnFactor
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 4*(Setting.d:ℝ))).trans_eq (by ring)) (norm_nonneg _)

end SixSeven.Flight
