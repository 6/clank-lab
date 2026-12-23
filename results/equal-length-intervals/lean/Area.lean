import Game

/-! Machine use in terms of the value held at weights at most `z`. -/

open MeasureTheory Set
namespace IntervalScheduling
noncomputable section
open Classical

theorem pos_of_mem {p q z : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hz : z ∈ uIcc p q) : 0 < z := by
  rw [uIcc_of_le hpq] at hz; exact hp.trans_le hz.1

theorem inv_sq_cont {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ContinuousOn (fun z : ℝ => (z^2)⁻¹) (uIcc p q) :=
  ContinuousOn.inv₀ (by fun_prop) fun _ hz => (pow_pos (pos_of_mem hp hpq hz) 2).ne'

theorem mono_int {L : ℝ → ℝ} (hL : Monotone L) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    IntervalIntegrable (fun z => L z * (z^2)⁻¹) volume p q :=
  hL.intervalIntegrable.mul_continuousOn (inv_sq_cont hp hpq)

theorem line_cont {p q α β : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    IntervalIntegrable (fun z : ℝ => (α + β*z) * (z^2)⁻¹) volume p q :=
  (ContinuousOn.mul (by fun_prop) (inv_sq_cont hp hpq)).intervalIntegrable

theorem line {p q α β : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∫ z in p..q, (α + β*z) * (z^2)⁻¹ = α*(1/p - 1/q) + β*(Real.log q - Real.log p) := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p) (b := q)
    (f := fun z => -α * z⁻¹ + β * Real.log z) (f' := fun z => (α + β*z) * (z^2)⁻¹)
    (fun z hz => by
      have h0 := (pos_of_mem hp hpq hz).ne'
      have := ((hasDerivAt_inv h0).const_mul (-α)).add ((Real.hasDerivAt_log h0).const_mul β)
      refine this.congr_deriv ?_
      field_simp) (line_cont hp hpq)
  rw [this]; simp only [one_div]; ring

/-- A linear lower bound on `L` gives a lower bound on its integral. -/
theorem piece {L : ℝ → ℝ} (hL : Monotone L) {p q α β : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (h : ∀ z, p ≤ z → z < q → α + β*z ≤ L z) :
    α*(1/p - 1/q) + β*(Real.log q - Real.log p) ≤ ∫ z in p..q, L z * (z^2)⁻¹ := by
  rw [← line hp hpq]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (line_cont hp hpq) (mono_int hL hp hpq)
    fun z hz => mul_le_mul_of_nonneg_right (h z hz.1.le hz.2) (by positivity)

theorem join {L : ℝ → ℝ} (hL : Monotone L) {p q t : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hqt : q ≤ t) :
    ∫ z in p..t, L z * (z^2)⁻¹ =
      (∫ z in p..q, L z * (z^2)⁻¹) + ∫ z in q..t, L z * (z^2)⁻¹ :=
  (intervalIntegral.integral_add_adjacent_intervals (mono_int hL hp hpq)
    (mono_int hL (hp.trans_le hpq) hqt)).symm

/-- Value held at weights at most `z`. -/
def below (S : Finset ℕ) (W K : ℕ → ℝ) (z : ℝ) : ℝ := ∑ i ∈ S.filter (fun i => W i ≤ z), W i * K i

theorem below_mono {S : Finset ℕ} {W K : ℕ → ℝ} (h : ∀ i ∈ S, 0 ≤ W i * K i) :
    Monotone (below S W K) := fun a b hab =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => by
      rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans hab⟩)
    fun i hi _ => h i (Finset.mem_filter.1 hi).1

theorem step_mono {v t : ℝ} (hv : 0 ≤ v) : Monotone fun z => if t ≤ z then v else 0 := by
  intro a b hab
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hab) h2
  · exact hv
  · exact le_rfl

theorem one_job {t v m B : ℝ} (hm : 0 < m) (hB : m ≤ B) (hv : 0 ≤ v) (ht : t ≤ B) :
    ∫ z in m..B, (if t ≤ z then v else 0) * (z^2)⁻¹ ≤ v * (1/max t m - 1/B) := by
  have h1 : m ≤ max t m := le_max_right _ _
  have h2 : max t m ≤ B := max_le ht hB
  rw [join (step_mono hv) hm h1 h2]
  have a1 : ∫ z in m..max t m, (if t ≤ z then v else 0) * (z^2)⁻¹ ≤ 0 := by
    have := line (α := 0) (β := 0) hm h1
    simp only [zero_mul, add_zero] at this
    refine le_of_le_of_eq ?_ this
    refine intervalIntegral.integral_mono_on_of_le_Ioo h1 (mono_int (step_mono hv) hm h1)
      (by simp) fun z hz => ?_
    have : ¬ t ≤ z := not_le.2 ((lt_max_iff.1 hz.2).resolve_right (not_lt.2 hz.1.le))
    simp [this]
  have a2 : ∫ z in max t m..B, (if t ≤ z then v else 0) * (z^2)⁻¹ ≤ v * (1/max t m - 1/B) := by
    have h0 : 0 < max t m := hm.trans_le h1
    have := line (α := v) (β := 0) h0 h2
    rw [zero_mul, add_zero] at this
    rw [← this]
    refine intervalIntegral.integral_mono_on_of_le_Ioo h2 (mono_int (step_mono hv) h0 h2)
      (line_cont h0 h2) fun z hz => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs <;> simp [hv]
  linarith

/-- The machine use of the jobs in `S`. Jobs lighter than `m` are charged as if of weight `m`. -/
theorem area {S : Finset ℕ} {W K : ℕ → ℝ} {m B : ℝ} (hm : 0 < m) (hB : m ≤ B)
    (hK : ∀ i, 0 ≤ K i) (hW : ∀ i ∈ S, 0 ≤ W i ∧ W i ≤ B) :
    (∑ i ∈ S, W i * K i) / B + ∫ z in m..B, below S W K z * (z^2)⁻¹ ≤ ∑ i ∈ S, K i := by
  have e : ∀ z, below S W K z * (z^2)⁻¹ =
      ∑ i ∈ S, (if W i ≤ z then W i * K i else 0) * (z^2)⁻¹ := fun z => by
    rw [below, Finset.sum_filter, Finset.sum_mul]
  have nn : ∀ i ∈ S, 0 ≤ W i * K i := fun i hi => mul_nonneg (hW i hi).1 (hK i)
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum fun i hi => mono_int (step_mono (nn i hi)) hm hB,
    Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 := one_job hm hB (nn i hi) (hW i hi).2
  have h0 : 0 < max (W i) m := hm.trans_le (le_max_right _ _)
  have h2 : W i * K i * (1 / max (W i) m) ≤ K i := by
    rw [mul_one_div, div_le_iff₀ h0, mul_comm (K i)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hK i)
  have h3 : W i * K i * (1/max (W i) m - 1/B) = W i * K i * (1/max (W i) m) - W i * K i / B := by
    ring
  linarith

/-! Numerical estimates. -/

theorem log_near {x : ℝ} (h : |x| ≤ 0.002) : Real.log (1 - x) ≤ -x - x^2/2 + 1/10^8 := by
  have h1 : |x| < 1 := by linarith
  have := Real.abs_log_sub_add_sum_range_le h1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  have h2 : |x|^(2+1) / (1 - |x|) ≤ 1/10^8 := by
    rw [div_le_iff₀ (by linarith)]
    have : |x|^(2+1) ≤ 0.002^3 := pow_le_pow_left₀ (abs_nonneg x) h 3
    nlinarith [abs_nonneg x]
  have h3 := (abs_le.1 (this.trans h2)).2
  norm_num at h3 ⊢
  linarith

theorem log_two_mul {x : ℝ} (h : 0 < x) : Real.log (2 * x) = Real.log 2 + Real.log x :=
  Real.log_mul two_ne_zero h.ne'

/-- For `m = 1/2` the bound of the first cluster is `1 + ln 2`, whatever `s` is. -/
theorem half_value (s : ℝ) : 1 + Real.log (1/(1/2)) + s*(2 - 1/(1/2)) = 1 + Real.log 2 := by
  norm_num

/-- The least shortfall is close to one half. -/
theorem half_low {s c : ℝ} (hc : c < 1 + Real.log 2 + 1/10^6)
    (h : 1 - Real.log 0.499 + s*(2 - 1/0.499) - 5/10^9 ≤ c) : 0.499 < s := by
  by_contra! hs
  have l : Real.log 0.499 = - Real.log 2 + Real.log (1 - 0.002) := by
    rw [show (0.499:ℝ) = (1 - 0.002)/2 by norm_num, Real.log_div (by norm_num) two_ne_zero]; ring
  have := log_near (x := 0.002) (by rw [abs_of_nonneg (by norm_num)])
  rw [l] at h
  norm_num at this h hc hs ⊢
  linarith

theorem half_high {s c : ℝ} (hc : c < 1 + Real.log 2 + 1/10^6)
    (h : 1 - Real.log 0.501 + s*(2 - 1/0.501) - 5/10^9 ≤ c) : s < 0.501 := by
  by_contra! hs
  have l : Real.log 0.501 = - Real.log 2 + Real.log (1 - (-0.002)) := by
    rw [show (0.501:ℝ) = (1 - (-0.002))/2 by norm_num, Real.log_div (by norm_num) two_ne_zero]; ring
  have := log_near (x := -0.002) (by rw [abs_of_nonpos (by norm_num)]; norm_num)
  rw [l] at h
  norm_num at this h hc hs ⊢
  linarith

theorem log_ratio : Real.log 0.93 - Real.log 0.8 ≤ 0.155 := by
  rw [← Real.log_div (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num)]
  have := Real.quadratic_le_exp_of_nonneg (x := 0.155) (by norm_num)
  norm_num at this ⊢
  linarith

theorem log_16 : Real.log 1.6 - Real.log 0.8 = Real.log 2 := by
  rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num

/-- First cluster: machine use against the shortfall `D` before it. -/
theorem first_use {L : ℝ → ℝ} (hL : Monotone L) {m D s : ℝ} (hm : 0.4 ≤ m) (hm1 : m < 1)
    (hD : s*m - 1/10^9 ≤ D) (h : ∀ z, m ≤ z → z < 1 → D + z - 1/10^9 - s ≤ L z) :
    1 - Real.log m + s*(2 - 1/m) - 5/10^9 ≤ D + 1 + ∫ z in m..1, L z * (z^2)⁻¹ := by
  have hm0 : 0 < m := by linarith
  have := piece hL (α := D - 1/10^9 - s) (β := 1) hm0 hm1.le fun z h1 h2 => by
    linarith [h z h1 h2]
  rw [Real.log_one] at this
  have b : 1/m ≤ 5/2 := by rw [div_le_iff₀ hm0]; linarith
  have hD' : s - 1/10^9 * (1/m) ≤ D * (1/m) := by
    have := mul_le_mul_of_nonneg_right hD (one_div_pos.2 hm0).le
    refine le_trans (le_of_eq ?_) this
    field_simp
  norm_num at this hD' b ⊢
  nlinarith

/-- Somewhere among the weights from 0.5 to 0.501 the shortfall stays large. -/
theorem first_use_half {L : ℝ → ℝ} (hL : Monotone L) {D s c : ℝ}
    (hc : c < 1 + Real.log 2 + 1/10^6)
    (hD : s*0.5 - 1/10^9 ≤ D) (h : ∀ z, 0.5 ≤ z → z < 1 → D + z - 1/10^9 - s ≤ L z)
    (h' : ∀ z, 0.5 ≤ z → z < 0.501 → D + z - 1/10^9 - s + 0.001 ≤ L z)
    (hu : D + 1 + ∫ z in (0.5:ℝ)..1, L z * (z^2)⁻¹ ≤ c) : False := by
  have p1 := piece hL (p := 0.5) (q := 0.501) (α := D - 1/10^9 - s + 0.001) (β := 1)
    (by norm_num) (by norm_num) fun z h1 h2 => by linarith [h' z h1 h2]
  have p2 := piece hL (p := 0.501) (q := 1) (α := D - 1/10^9 - s) (β := 1)
    (by norm_num) (by norm_num) fun z h1 h2 => by linarith [h z (by linarith) h2]
  rw [join hL (by norm_num) (by norm_num : (0.5:ℝ) ≤ 0.501) (by norm_num)] at hu
  have l : Real.log 0.5 = - Real.log 2 := by
    rw [show (0.5:ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  rw [l] at p1
  rw [Real.log_one] at p2
  norm_num at p1 p2 hD hc hu
  linarith

/-- Second cluster, if at least 0.13 of the first one's value is held at weights up to 0.8. -/
theorem second_use {L : ℝ → ℝ} (hL : Monotone L) {V : ℝ} (hV : 2.098 ≤ V) (hE : 0.13 ≤ L 0.8)
    (h1 : ∀ z, 0.8 ≤ z → z < 1 → z - 0.8047 ≤ L z)
    (h2 : ∀ z, 1 ≤ z → z < 1.6 → z - 0.3047 ≤ L z) :
    1 + Real.log 2 + 1/10^6 ≤ V/1.6 + ∫ z in (0.8:ℝ)..1.6, L z * (z^2)⁻¹ := by
  have p1 := piece hL (p := 0.8) (q := 0.93) (α := 0.13) (β := 0)
    (by norm_num) (by norm_num) fun z a _ => by linarith [hL a]
  have p2 := piece hL (p := 0.93) (q := 1) (α := -0.8047) (β := 1)
    (by norm_num) (by norm_num) fun z a b => by linarith [h1 z (by linarith) b]
  have p3 := piece hL (p := 1) (q := 1.6) (α := -0.3047) (β := 1)
    (by norm_num) (by norm_num) fun z a b => by linarith [h2 z a b]
  rw [join hL (by norm_num) (by norm_num : (0.8:ℝ) ≤ 0.93) (by norm_num),
    join hL (by norm_num) (by norm_num : (0.93:ℝ) ≤ 1) (by norm_num)]
  have l1 := log_ratio
  have l2 := log_16
  have : 2.098/1.6 ≤ V/1.6 := by gcongr
  norm_num at p1 p2 p3 l1 l2 this ⊢
  linarith

/-- Repeated offer, if less than 0.13 is held there. -/
theorem third_use {L : ℝ → ℝ} (hL : Monotone L) {V E : ℝ} (hE : E < 0.13) (hV : 2.397 - E ≤ V)
    (h1 : ∀ z, 0.8 ≤ z → z < 1 → z - 0.8047 - E ≤ L z)
    (h2 : ∀ z, 1 ≤ z → z < 1.6 → z - 0.3047 - E ≤ L z) :
    1 + Real.log 2 + 1/10^6 ≤ V/1.6 + ∫ z in (0.8:ℝ)..1.6, L z * (z^2)⁻¹ := by
  have p2 := piece hL (p := 0.8) (q := 1) (α := -0.8047 - E) (β := 1)
    (by norm_num) (by norm_num) fun z a b => by linarith [h1 z a b]
  have p3 := piece hL (p := 1) (q := 1.6) (α := -0.3047 - E) (β := 1)
    (by norm_num) (by norm_num) fun z a b => by linarith [h2 z a b]
  rw [join hL (by norm_num) (by norm_num : (0.8:ℝ) ≤ 1) (by norm_num)]
  have l2 := log_16
  have : (2.397 - E)/1.6 ≤ V/1.6 := by gcongr
  norm_num at p2 p3 l2 this hE ⊢
  linarith

end
end IntervalScheduling
