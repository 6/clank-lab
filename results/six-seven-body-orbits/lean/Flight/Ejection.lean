import Flight.Estimate
import Flight.Scales

/-! # Transfer to an arbitrarily high ejection speed

The lower binary scale and the short continuation estimates are uniform in
the dyadic index. The payment lemma uses only a compact regular prefix and
does not assume a global extension of any ending orbit. -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Set MeasureTheory
open scoped ENNReal Topology

variable {v V w : ℝ}

lemma qScale_drop (n : ℕ) (hv : 0 < v) (hV : 8*v ≤ V) :
    qScale n V < qScale n v / 2 := by
  have hg : -gamma n ≤ -(1/2:ℝ) := by unfold gamma; split <;> norm_num
  have h₈ : (8:ℝ)^(-gamma n) < 1/2 := by
    refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hg) ?_
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8), ← Real.sqrt_eq_rpow, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num)
  unfold qScale
  refine lt_of_le_of_lt (Real.rpow_le_rpow_of_nonpos (by positivity) hV (by linarith)) ?_
  rw [Real.mul_rpow (by norm_num) hv.le]
  linarith [mul_lt_mul_of_pos_right h₈ (Real.rpow_pos_of_pos hv (-gamma n))]

lemma s_antitone (n : ℕ) (hv : 0 < v) (hV : v ≤ V) : s n V ≤ s n v := by
  apply Real.rpow_le_rpow_of_nonpos hv hV
  unfold a
  split <;> norm_num

/-- The factors K may absorb any fixed continuation time, acceleration
or velocity constants. Increasing the lower threshold works for all V. -/
theorem ejection_scales (n : ℕ) {K A : ℝ} (hK : 0 < K) (hA : 0 < A) :
    ∀ᶠ v in atTop, ∀ V : ℝ, 8*v ≤ V →
      qScale n V < qScale n v / 2 ∧ A / V^2 ≤ h n v ∧
      A / V^2 ≤ s n V ∧ K * v * s n V / V ≤ qScale n v ∧
      K * s n V / (V * qScale n v ^ 2) ≤ v ∧
      s n V ^ 3 / (V * qScale n v ^ 3) ≤ V⁻¹ ∧ V⁻¹ ≤ lam n V := by
  have hr : -a n < -gamma n := by unfold a gamma; split <;> norm_num
  have h₂ : -a n < 2 + -gamma n * 2 := by unfold a gamma; split <;> norm_num
  obtain ⟨b,hb⟩ := eventually_atTop.mp (binary_small n A)
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 1,
    h_above_binary n A, eventually_power hr K, eventually_power hr 1,
    eventually_power h₂ K] with v h₀ hv ha h₁ hs h₃ V hV
  have hv' : 0 < v := by linarith
  have hx : v ≤ V := by linarith
  have hV' := hv'.trans_le hx
  have hq : 0 < qScale n v := Real.rpow_pos_of_pos hv' _
  have hs' : s n V ≤ qScale n v := (s_antitone n hv' hx).trans (by simpa [s,qScale] using hs)
  have hk : K * s n V ≤ K * s n v := mul_le_mul_of_nonneg_left (s_antitone n hv' hx) hK.le
  have hp : 0 < s n V := Real.rpow_pos_of_pos hV' _
  refine ⟨qScale_drop n hv' hV, le_trans ?_ ha, hb V (h₀.trans hx), ?_, ?_, ?_,
    inverse_le_lam n (hv.trans hx)⟩
  · gcongr
  · rw [div_le_iff₀ hV', mul_right_comm]
    exact mul_le_mul (hk.trans h₁) hx hv'.le hq.le
  · rw [Real.rpow_add hv', Real.rpow_two, Real.rpow_mul hv'.le, Real.rpow_two] at h₃
    rw [div_le_iff₀ (by positivity)]
    refine (hk.trans h₃).trans ?_
    change v^2 * qScale n v ^ 2 ≤ _
    rw [sq v, mul_assoc]
    gcongr
  rw [div_le_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ hV'.ne', one_mul]
  gcongr

variable [Setting] {n : ℕ} {m : Fin n → ℝ} {hm : ∀ i, 0 < m i}
    {M T c C : ℝ}

/-- A single exception for all speeds, including speeds unbounded in units
of v. At each time the ordered triple witnessing the rate may vary. -/
theorem no_ejection_slab (hd : DepartureEstimate hm M T c C) {K : ℝ} (hK : 0 < K) :
    ∃ bad : ℝ → Set (FullPhase (Fin n)), Tendsto (fun v => volume (bad v)) atTop (𝓝 0) ∧
    ∀ᶠ v in atTop, ∀ z ∈ Ending m M T, z ∉ bad v →
      ∀ (τ : ℝ) (q u : ℝ → Config (Fin n)), τ ∈ Icc 0 T → (q 0,u 0) = z →
      Regular m q u (Icc 0 τ) → ∀ j : ℕ, let V := scale v j
        ∀ l r : ℝ, 0 ≤ l → r ≤ τ → s n V ≤ K * V * (r-l) →
        ¬ (∀ t ∈ Ioc l r, ∃ d : Triple n, outgoing hm c C V d (q t,u t) ∧
          V / 2 ≤ ‖d.p hm (u t)‖) := by
  obtain ⟨η,bad,hη,hb,ho⟩ := hd
  refine ⟨bad,hb,?_⟩
  filter_upwards [ho, eventually_gt_atTop 0, hη.eventually_lt_const
    (show (0:ℝ) < 1/(8*K) by positivity)] with v hv hv' he z hz hg τ q u hτ h₀ hr j
  dsimp
  intro l r hl hu ht h
  have hp := scale_pos hv' j
  have hpay := crossing_payment (Real.rpow_pos_of_pos hp (-a n)) hp hp hK ht
    (f := fun t => rate hm c C (scale v j) (q t,u t)) (by
      intro t htr
      obtain ⟨d,hd,hp'⟩ := h t htr
      exact shell_payment hm c C _ hp hp hd hp')
  rw [div_self hp.ne', one_pow] at hpay
  have hle := hpay.trans ((lintegral_mono_set
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc hl hu))).trans (hv z hz hg τ q u hτ h₀ hr j))
  exact (not_lt_of_ge hle) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr he)

end SixSeven.Flight
