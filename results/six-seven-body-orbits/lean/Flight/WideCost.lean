import Flight.Wide

/-! # Extra tight pair. Keep the last gap at scale h in the matching chart. -/

noncomputable section
namespace SixSeven.Flight
open NBody NBody.Matching Set MeasureTheory Filter
open scoped ENNReal
set_option synthInstance.maxSize 4096
local notation "δ" => Setting.d

variable [Setting] {n : ℕ} {m : Fin n → ℝ}
    (μ : Matching (Fin n)) (hm : ∀ i, 0 < m i) {K E L v : ℝ}

omit [Setting] in
lemma wide_power {d : ℕ} (hl : Low n d) (hv : 1 ≤ v) :
    v^3 * (v^eps n)^(d-2) * (h n v ^ ((d:ℝ) - 1*(d-2)/2)) *
      (v^2)^sumMin d (n-4) * (h n v*v)^d ≤ v^(-0.02:ℝ) := by
  have hv₀ := zero_lt_one.trans_le hv
  rw [← Real.rpow_natCast v 3,← Real.rpow_natCast v 2]
  simp only [h,← Real.rpow_mul hv₀.le,← Real.rpow_add_one hv₀.ne',
    ← Real.rpow_mul_natCast hv₀.le,← Real.rpow_add hv₀]
  apply Real.rpow_le_rpow_of_exponent_le hv
  rcases hl with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [sumMin,Finset.sum_range_succ,eps]

def multi (K E L : ℝ) (v : ℝ) (z : FullPhase (Fin n)) :=
  ENNReal.ofReal (L*v^3) *
    (wide μ hm K v (K*(E*h n v)) (K*h n v) (v^eps n)).indicator
      (fun w => μ.gain v w.1) (μ.chart hm z)

theorem small_multi (hl : Low n δ) (hα : α = 1) (hK : 1 ≤ K) (he : 0 < E) (hl' : 0 ≤ L)
    (hf : μ.F.Nonempty) : SmallRate (multi μ hm K E L) := by
  have hK₀ := zero_lt_one.trans_le hK
  obtain ⟨c,hc,hc'⟩ := μ.chart_integral hm
  obtain ⟨C,hC,hC'⟩ := wide_integral μ hm hK
  let r := (δ:ℝ) - 1*(δ-2)/2
  refine ⟨L*c.toReal*C*(K*E)^r*K^δ,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with v hv
  have hv₀ := zero_lt_one.trans_le hv
  have hh := h_pos n hv₀
  have hw : Measurable ((wide μ hm K v (K*(E*h n v)) (K*h n v) (v^eps n)).indicator
      (fun w => μ.gain v w.1)) :=
    ((μ.measurable_gain v).comp measurable_fst).indicator (measurable_wide μ hm _ _ _ _ _)
  refine ⟨measurable_const.mul (hw.comp (μ.chart hm).toContinuousLinearEquiv.continuous.measurable),?_⟩
  unfold multi
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hc' _ hw]
  refine (mul_le_mul_right (mul_le_mul_right (hC' v _ _ _ (by positivity) hv
    (by positivity) (by positivity)) _) _).trans ?_
  rw [← ENNReal.ofReal_toReal hc,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hμ : μ.rest ≤ n-4 := by
    have := Finset.card_pos.mpr hf
    rw [Matching.rest,Fintype.card_fin]; omega
  have hou : μ.outerSize v (K*h n v) ≤ (v^2)^sumMin δ (n-4) * (K*h n v*v)^δ :=
    mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ hv) (sumMin_mono δ hμ)) (min_le_left _ _)
      (by positivity) (by positivity)
  rw [hα,← mul_assoc K E,Real.mul_rpow (by positivity) hh.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wide_power hl hv) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hou (by positivity)) (by positivity))
    (by positivity)) (by positivity))
  unfold r
  rw [mul_assoc K (h n v),mul_pow K]
  exact le_of_eq (by ring)

end SixSeven.Flight
