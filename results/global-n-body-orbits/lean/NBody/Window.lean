import NBody.Kernel
import NBody.Split

/-!
# Phase volume of one close pair

At fixed position the squared momentum is confined to an interval of fixed length. The bound
integrates the resulting annuli over the position.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Metric Module
open scoped ENNReal RealInnerProductSpace

variable [Setting]

local notation "δ" => Setting.d

lemma finrank_space : finrank ℝ Space = δ := by simp

lemma pow_sub_pow_le {R r : ℝ} (hr : 0 ≤ r) (h : r ≤ R) (n : ℕ) :
    R^(n+1) - r^(n+1) ≤ (n+1) * R^n * (R-r) := by
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h)
  have hR := hr.trans h
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), R^n := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc
        _ ≤ R^i * R^(n+1-1-i) := by gcongr
        _ = R^n := by rw [← pow_add]; congr 1; omega
    _ = _ := by simp

/-- Volume of a momentum annulus with a fixed window for the squared speed. -/
lemma annulus_volume {ρ w : ℝ} (hρ : 0 ≤ ρ) (hw : 0 ≤ w) (c : ℝ) :
    volume {p : Space | ‖p‖ ≤ ρ ∧ c ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ c+w} ≤
      ENNReal.ofReal (δ * ballVolume δ * ρ^(δ-2) * w) := by
  have h2 := Setting.two_le
  obtain ⟨n, hn⟩ : ∃ n, δ = n+2 := ⟨δ-2, by omega⟩
  have hb := ballVolume_nonneg δ
  let r := min ρ √c
  let R := min ρ √(c+w)
  have hr : 0 ≤ r := le_min hρ (Real.sqrt_nonneg _)
  have hrR : r ≤ R := min_le_min le_rfl (Real.sqrt_le_sqrt (by linarith))
  have hR : R ≤ ρ := min_le_left _ _
  have hR0 := hr.trans hrR
  have hsub : {p : Space | ‖p‖ ≤ ρ ∧ c ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ c+w} ⊆
      closedBall 0 R \ ball 0 r := by
    rintro p ⟨h₁,h₂,h₃⟩
    simp only [mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
    exact ⟨le_min h₁ (Real.le_sqrt_of_sq_le h₃),
      (min_le_right _ _).trans ((Real.sqrt_le_left (norm_nonneg _)).mpr h₂)⟩
  have hsq : R^2 - r^2 ≤ w := by
    rcases le_total ρ √c with h | h
    · have h₁ : r = ρ := min_eq_left h
      nlinarith [pow_le_pow_left₀ hR0 hR 2]
    · have h₁ : r = √c := min_eq_right h
      have h₂ := pow_le_pow_left₀ hR0 (min_le_right ρ √(c+w)) 2
      change R^2 ≤ _ at h₂
      rw [h₁]
      rcases le_total 0 c with hc | hc
      · rw [Real.sq_sqrt (by linarith)] at h₂
        rw [Real.sq_sqrt hc]
        linarith
      · rw [Real.sqrt_eq_zero_of_nonpos hc]
        rcases le_total 0 (c+w) with h' | h'
        · rw [Real.sq_sqrt h'] at h₂; linarith
        · rw [Real.sqrt_eq_zero_of_nonpos h'] at h₂; linarith
  refine (measure_mono hsub).trans ?_
  rw [measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR))
    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    ← Measure.addHaar_closedBall_eq_addHaar_ball,
    volume_closed_ball finrank_space _ hR0, volume_closed_ball finrank_space _ hr,
    ← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp := pow_sub_pow_le hr hrR (n+1)
  have h0 : 0 ≤ R^2 - r^2 := sub_nonneg.mpr (pow_le_pow_left₀ hr hrR 2)
  have hk : (n+1+1 : ℝ) * R^(n+1) * (R-r) ≤ (n+2) * ρ^n * w := by
    calc
      _ = (n+2) * R^n * (R * (R-r)) := by ring
      _ ≤ (n+2) * R^n * (R^2-r^2) := by gcongr; nlinarith [mul_nonneg hr (sub_nonneg.mpr hrR)]
      _ ≤ (n+2) * ρ^n * w := by gcongr
  rw [hn] at hb ⊢
  rw [← sub_mul, Nat.add_sub_cancel]
  push_cast at hp ⊢
  calc
    _ ≤ ((n+2) * ρ^n * w) * ballVolume (n+2) := by gcongr; exact hp.trans hk
    _ = _ := by ring

/-- A negative power of the distance, integrated over a ball. -/
lemma lintegral_rpow_ball {s ρ : ℝ} (hs : s < δ) (hρ : 0 ≤ ρ) :
    ∫⁻ x in closedBall (0 : Space) ρ, ENNReal.ofReal (‖x‖ ^ (-s)) ≤
      ENNReal.ofReal (δ * ballVolume δ / (δ-s) * ρ ^ (δ-s)) := by
  have h2 := Setting.two_le
  have hb := ballVolume_nonneg δ
  let g : ℝ → ℝ≥0∞ := (Iic ρ).indicator fun r => ENNReal.ofReal (r ^ (-s))
  have hg : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Iic
  have he : ∫⁻ x in closedBall (0 : Space) ρ, ENNReal.ofReal (‖x‖ ^ (-s)) =
      ∫⁻ x : Space, g ‖x‖ := by
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun x => ?_
    by_cases h : ‖x‖ ≤ ρ <;> simp [g, indicator, h]
  rw [he, lintegral_radial hg, finrank_space, volume_unit_ball finrank_space]
  have hi : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (δ - 1)) * g r ≤
      ENNReal.ofReal (ρ ^ (δ-s) / (δ-s)) := by
    have hc : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (δ - 1)) * g r =
        ∫⁻ r in Ioc (0 : ℝ) ρ, ENNReal.ofReal (r ^ ((δ:ℝ)-s-1)) := by
      rw [← Ioi_inter_Iic, inter_comm, ← setLIntegral_indicator measurableSet_Iic]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      by_cases h : r ≤ ρ
      · simp only [g, indicator, mem_Iic, h, ite_true]
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hr,
          Nat.cast_sub (by omega), Nat.cast_one]
        congr 2
        ring
      · simp [g, indicator, h]
    rw [hc]
    have hint : IntervalIntegrable (fun r : ℝ => r ^ ((δ:ℝ)-s-1)) volume 0 ρ :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ).mp hint)
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => Real.rpow_nonneg hr.1.le _),
      ← intervalIntegral.integral_of_le hρ, integral_rpow (Or.inl (by linarith))]
    apply ENNReal.ofReal_le_ofReal
    rw [sub_add_cancel, Real.zero_rpow (by linarith), sub_zero]
  refine (mul_le_mul_right hi _).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The constant of `pair_window`. -/
def windowConst : ℝ :=
  δ * ballVolume δ * (δ * ballVolume δ / (δ - α*(δ-2)/2) + δ * ballVolume δ / (δ - α*(δ-1)/2))

lemma exponent_one : 0 < (δ:ℝ) - α*(δ-2)/2 := by
  have h2 : (2:ℝ) ≤ δ := by exact_mod_cast Setting.two_le
  nlinarith [α_pos, α_lt, mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr α_lt.le)]

lemma exponent_two : 0 < (δ:ℝ) - α*(δ-1)/2 := by
  have h2 : (2:ℝ) ≤ δ := by exact_mod_cast Setting.two_le
  nlinarith [α_pos, α_lt, mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr α_lt.le)]

lemma windowConst_nonneg : 0 ≤ windowConst := by
  have hb := ballVolume_nonneg δ
  have h₁ := exponent_one
  have h₂ := exponent_two
  unfold windowConst
  positivity

/-- **Volume of a close pair.** The position is at most `ρ`, the momentum at most
`b ‖x‖ ^ (-α/2)`, and its square lies in an interval of length `w` depending on the position. -/
theorem pair_window {ρ b w κ : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hκ : 0 ≤ κ)
    {S : Set (Space × Space)} (hS : MeasurableSet S) (c : Space → ℝ)
    (h : ∀ x p, (x,p) ∈ S → ‖x‖ ≤ ρ ∧ ‖p‖ ≤ b * ‖x‖ ^ (-(α/2)) ∧
      c x ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ c x + w) :
    ∫⁻ z in S, ENNReal.ofReal (1 + κ * ‖z.2‖) ≤ ENNReal.ofReal (windowConst * b^(δ-2) * w *
      (ρ ^ ((δ:ℝ) - α*(δ-2)/2) + κ * b * ρ ^ ((δ:ℝ) - α*(δ-1)/2))) := by
  have h2 := Setting.two_le
  have hv := ballVolume_nonneg δ
  have hm : Measurable fun z : Space × Space => ENNReal.ofReal (1 + κ * ‖z.2‖) := by fun_prop
  have hc2 : ((δ-2 : ℕ) : ℝ) = (δ:ℝ) - 2 := by rw [Nat.cast_sub h2, Nat.cast_ofNat]
  have e₁ (r : ℝ) (hr : 0 ≤ r) : (r ^ (-(α/2)))^(δ-2) = r ^ (-(α*(δ-2)/2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr, hc2]
    congr 1
    ring
  have e₂ (r : ℝ) (hr : 0 ≤ r) : r ^ (-(α/2)) * r ^ (-(α*(δ-2)/2)) = r ^ (-(α*(δ-1)/2)) := by
    rw [← e₁ r hr, ← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul hr, Nat.cast_add, hc2]
    congr 1
    push_cast
    ring
  rw [← lintegral_indicator hS, Measure.volume_eq_prod,
    lintegral_prod _ (hm.indicator hS).aemeasurable]
  have hslice (x : Space) : ∫⁻ p, S.indicator (fun z => ENNReal.ofReal (1 + κ * ‖z.2‖)) (x,p) ≤
      (closedBall (0:Space) ρ).indicator (fun x => ENNReal.ofReal (δ * ballVolume δ * b^(δ-2) * w) *
        (ENNReal.ofReal (‖x‖ ^ (-(α*(δ-2)/2))) +
          ENNReal.ofReal (κ*b) * ENNReal.ofReal (‖x‖ ^ (-(α*(δ-1)/2))))) x := by
    let P := {p : Space | (x,p) ∈ S}
    have hP : MeasurableSet P := measurable_prodMk_left hS
    have he : ∫⁻ p, S.indicator (fun z => ENNReal.ofReal (1 + κ * ‖z.2‖)) (x,p) =
        ∫⁻ p in P, ENNReal.ofReal (1 + κ * ‖p‖) := by
      rw [← lintegral_indicator hP]
      rfl
    rw [he]
    by_cases hx : ‖x‖ ≤ ρ
    swap
    · have : P = ∅ := eq_empty_of_forall_notMem fun p hp => hx (h x p hp).1
      simp [this]
    rw [indicator_of_mem (by simpa using hx)]
    let t := ‖x‖ ^ (-(α/2))
    have ht : 0 ≤ t := by positivity
    calc
      _ ≤ ∫⁻ _p in P, ENNReal.ofReal (1 + κ * (b*t)) := by
        refine setLIntegral_mono' hP fun p hp => ENNReal.ofReal_le_ofReal ?_
        have := (h x p hp).2.1
        gcongr
      _ = ENNReal.ofReal (1 + κ * (b*t)) * volume P := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (1 + κ * (b*t)) *
          ENNReal.ofReal (δ * ballVolume δ * (b*t)^(δ-2) * w) := by
        gcongr
        exact (measure_mono fun p hp => (h x p hp).2).trans
          (annulus_volume (by positivity) hw (c x))
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← e₂ _ (norm_nonneg x), ← e₁ _ (norm_nonneg x), mul_pow]
        congr 1
        ring
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_indicator measurableSet_closedBall, lintegral_const_mul _ (by fun_prop),
    lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  have x₁ := exponent_one
  have x₂ := exponent_two
  have i₁ := lintegral_rpow_ball (by linarith : α*(δ-2)/2 < δ) hρ
  have i₂ := lintegral_rpow_ball (by linarith : α*(δ-1)/2 < δ) hρ
  refine (mul_le_mul_right (add_le_add i₁ (mul_le_mul_right i₂ _)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have k₁ : 0 ≤ δ * ballVolume δ / (δ - α*(δ-2)/2) := by positivity
  have k₂ : 0 ≤ δ * ballVolume δ / (δ - α*(δ-1)/2) := by positivity
  have r₁ : 0 ≤ ρ ^ ((δ:ℝ) - α*(δ-2)/2) := by positivity
  have r₂ : 0 ≤ κ * b * ρ ^ ((δ:ℝ) - α*(δ-1)/2) := by positivity
  have hq : 0 ≤ δ * ballVolume δ * b^(δ-2) * w := by positivity
  unfold windowConst
  set k := (δ:ℝ) * ballVolume δ / (δ - α*(δ-2)/2)
  set l := (δ:ℝ) * ballVolume δ / (δ - α*(δ-1)/2)
  set r := ρ ^ ((δ:ℝ) - α*(δ-2)/2)
  calc
    _ = δ * ballVolume δ * b^(δ-2) * w *
        (k * r + l * (κ * b * ρ ^ ((δ:ℝ) - α*(δ-1)/2))) := by ring
    _ ≤ δ * ballVolume δ * b^(δ-2) * w *
        ((k+l) * r + (k+l) * (κ * b * ρ ^ ((δ:ℝ) - α*(δ-1)/2))) := by
      gcongr <;> linarith
    _ = _ := by ring

end NBody
