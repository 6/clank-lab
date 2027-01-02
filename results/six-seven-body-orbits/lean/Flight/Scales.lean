import Common.Basic

/-! # Strict scale inequalities for the two low-dimensional regimes -/

noncomputable section
namespace SixSeven.Flight
open Filter
open scoped Topology

theorem eventually_power {r t : ℝ} (hrt : r < t) (K : ℝ) :
    ∀ᶠ v : ℝ in atTop, K * v ^ r ≤ v ^ t := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hrt)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with v h hv
  rw [neg_sub, Real.rpow_sub hv, ← mul_div_assoc] at h
  simpa using ((div_lt_iff₀ (Real.rpow_pos_of_pos hv _)).mp h).le

lemma lam_eq (n : ℕ) {v : ℝ} (hv : 0 < v) : lam n v = v ^ (-1 + eps n) := by
  rw [lam, h, mul_comm, ← Real.rpow_add_one hv.ne']
  ring_nf

lemma inverse_le_lam (n : ℕ) {v : ℝ} (hv : 1 ≤ v) : v⁻¹ ≤ lam n v := by
  rw [lam_eq n (zero_lt_one.trans_le hv), ← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hv
  unfold eps
  split <;> norm_num

lemma lam_small (n : ℕ) (K : ℝ) :
    ∀ᶠ v in atTop, K * lam n v ≤ s n v * speedCut v := by
  have hr : -1 + eps n < -a n + 0.40 := by unfold eps a; split <;> norm_num
  filter_upwards [eventually_power hr K, eventually_gt_atTop 0] with v h hv
  rw [lam_eq n hv, s, speedCut, ← Real.rpow_add hv]
  exact h

lemma binary_small (n : ℕ) (K : ℝ) :
    ∀ᶠ v in atTop, K / v^2 ≤ s n v := by
  have hr : (-2:ℝ) < -a n := by unfold a; split <;> norm_num
  filter_upwards [eventually_power hr K, eventually_gt_atTop 0] with v h hv
  rwa [Real.rpow_neg hv.le, Real.rpow_two, ← div_eq_mul_inv] at h

lemma h_above_binary (n : ℕ) (A : ℝ) :
    ∀ᶠ v in atTop, A / v^2 ≤ h n v := by
  have hr : (-2:ℝ) < -2 + eps n := by unfold eps; split <;> norm_num
  filter_upwards [eventually_power hr A, eventually_gt_atTop 0] with v h hv
  rwa [Real.rpow_neg hv.le, Real.rpow_two, ← div_eq_mul_inv] at h

lemma fast_impulse (n : ℕ) (K : ℝ) :
    ∀ᶠ v in atTop, K ≤ s n v * speedCut v ^ 2 := by
  have hr : 0 < -a n + 0.40 * 2 := by unfold a; split <;> norm_num
  filter_upwards [eventually_power hr K, eventually_gt_atTop 0] with v h hv
  rw [s, speedCut, ← Real.rpow_mul_natCast hv.le, ← Real.rpow_add hv]
  simpa using h

end SixSeven.Flight
