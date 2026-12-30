import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Appendices A–B.

This module proves the core harmonic-analysis and frequency-multiplier estimates used in
both Part I and Part II:
1. Circle oscillatory integral decay `‖(2π)⁻¹ ∫_0^{2π} e^{i ρ cos θ} dθ‖ ≤ 10 / √(1 + ρ)`
   for all `ρ ≥ 0`, proved elementarily via integration by parts and Jordan's inequality
   (no Bessel function library required).
2. Uniform Plancherel anti-alternation multiplier lower bound:
   for any measurable `E ⊆ (0, 2π)` of measure `≥ δ > 0`,
   `∫_{θ ∈ E} (2 + 2 cos(r cos(θ - φ))) dθ ≥ δ⁵ / 13107200` uniformly in `r, φ ∈ ℝ`.
3. Part I single-frequency Gaussian inequalities.
4. Part I logarithmic shift averaging & uniform `E_j` series bound (Eq. (4), lines 229–248).
5. Part II frequency-cutoff Plancherel bound giving `O(η^(6/5))` / `O(η^(1/5))`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped Interval ENNReal

namespace Graham.FourierDecay

/-! ### 1. Circle oscillatory integral decay `O((1 + ρ)^(-1/2))` -/

/-- Normalized angular Fourier multiplier of the unit circle at radial frequency `ρ`. -/
def circleMultiplier (ρ : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ))

private lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma circleMultiplier_eq_half (ρ : ℝ) :
    circleMultiplier ρ =
      ((Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ)) := by
  unfold circleMultiplier
  let f : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ))
  have hf_cont : Continuous f := by fun_prop
  have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
      (∫ θ in (0 : ℝ)..Real.pi, f θ) + ∫ θ in Real.pi..(2 * Real.pi), f θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hsym : ∫ θ in Real.pi..(2 * Real.pi), f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left (f := f) (a := 0) (b := Real.pi) (2 * Real.pi)
    have heq : (fun x : ℝ => f (2 * Real.pi - x)) = f := by
      ext x; dsimp only [f]; rw [Real.cos_two_pi_sub]
    rw [heq, sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    exact hcomp.symm
  change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
    ((Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f θ
  rw [hsplit, hsym]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

/-- Elementary integration-by-parts bound on `[δ, π - δ]` for `ρ > 0` and `0 < δ < π / 2`. -/
private lemma norm_integral_exp_I_cos_mid {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ)
    (hδ1 : δ < Real.pi / 2) :
    ‖∫ θ in δ..(Real.pi - δ), Complex.exp (Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ))‖ ≤
      4 / (ρ * Real.sin δ) := by
  have hle : δ ≤ Real.pi - δ := by linarith
  have hsin_pos : ∀ θ ∈ Set.uIcc δ (Real.pi - δ), 0 < Real.sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hle] at hθ
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  let u : ℝ → ℂ := fun θ => ((Real.sin θ : ℝ) : ℂ)⁻¹
  let u' : ℝ → ℂ := fun θ => -((Real.cos θ / Real.sin θ ^ 2 : ℝ) : ℂ)
  let v : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ))
  let v' : ℝ → ℂ := fun θ => -(Complex.I * (ρ : ℂ) * (Real.sin θ : ℂ)) * v θ
  have hu : ∀ θ ∈ Set.uIcc δ (Real.pi - δ), HasDerivAt u (u' θ) θ := by
    intro θ hθ
    have hs : Real.sin θ ≠ 0 := (hsin_pos θ hθ).ne'
    have hR : HasDerivAt (fun x : ℝ => (Real.sin x)⁻¹) (-(Real.cos θ / Real.sin θ ^ 2)) θ := by
      have h1 := (Real.hasDerivAt_sin θ).inv hs
      convert h1 using 1
      ring
    have hC := hR.ofReal_comp
    convert hC using 1
    · ext x; simp [u]
    · simp [u']
  have hv : ∀ θ ∈ Set.uIcc δ (Real.pi - δ), HasDerivAt v (v' θ) θ := by
    intro θ _
    have hcos : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ)) ((-Real.sin θ : ℝ) : ℂ) θ :=
      (Real.hasDerivAt_cos θ).ofReal_comp
    have hmul : HasDerivAt (fun x : ℝ => Complex.I * (ρ : ℂ) * (Real.cos x : ℂ))
        (Complex.I * (ρ : ℂ) * ((-Real.sin θ : ℝ) : ℂ)) θ :=
      hcos.const_mul (Complex.I * (ρ : ℂ))
    convert hmul.cexp using 1
    dsimp only [v', v]
    push_cast
    ring
  have hu'_cont : ContinuousOn u' (Set.uIcc δ (Real.pi - δ)) := by
    intro θ hθ
    have hs : Real.sin θ ≠ 0 := (hsin_pos θ hθ).ne'
    have h1 : ContinuousAt (fun x : ℝ => Real.cos x / Real.sin x ^ 2) θ :=
      Real.continuous_cos.continuousAt.div
        (Real.continuous_sin.pow 2).continuousAt (pow_ne_zero 2 hs)
    have h2 : ContinuousAt u' θ :=
      (Complex.continuous_ofReal.continuousAt.comp h1).neg
    exact h2.continuousWithinAt
  have hv'_cont : ContinuousOn v' (Set.uIcc δ (Real.pi - δ)) := by
    have hc : Continuous v' := by unfold v' v; fun_prop
    exact hc.continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable) (hv'_cont.intervalIntegrable)
  -- Notice `u θ * v' θ = -(I * ρ) * v θ` on `[δ, π - δ]`.
  have hprod : Set.EqOn (fun θ => u θ * v' θ) (fun θ => -(Complex.I * (ρ : ℂ)) * v θ)
      (Set.uIcc δ (Real.pi - δ)) := by
    intro θ hθ
    have hs : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsin_pos θ hθ).ne'
    dsimp only [u, v']
    field_simp [hs]
  rw [intervalIntegral.integral_congr hprod, intervalIntegral.integral_const_mul] at hibp
  have hnorm_lhs : ‖-(Complex.I * (ρ : ℂ)) * ∫ θ in δ..(Real.pi - δ), v θ‖ =
      ρ * ‖∫ θ in δ..(Real.pi - δ), v θ‖ := by
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
  have hnorm_v : ∀ θ : ℝ, ‖v θ‖ = 1 := fun θ => by
    dsimp only [v]
    rw [mul_assoc, ← Complex.ofReal_mul]
    exact norm_exp_I_mul_real (ρ * Real.cos θ)
  have hsin_sym : Real.sin (Real.pi - δ) = Real.sin δ := Real.sin_pi_sub δ
  have hsin_δ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hbd_end : ‖u (Real.pi - δ) * v (Real.pi - δ) - u δ * v δ‖ ≤ 2 / Real.sin δ := by
    calc ‖u (Real.pi - δ) * v (Real.pi - δ) - u δ * v δ‖
        ≤ ‖u (Real.pi - δ) * v (Real.pi - δ)‖ + ‖u δ * v δ‖ := norm_sub_le _ _
      _ = ‖u (Real.pi - δ)‖ * 1 + ‖u δ‖ * 1 := by rw [norm_mul, norm_mul, hnorm_v, hnorm_v]
      _ = (Real.sin δ)⁻¹ + (Real.sin δ)⁻¹ := by
          simp only [u, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            hsin_sym, abs_of_pos hsin_δ_pos]
      _ = 2 / Real.sin δ := by ring
  -- Bound `‖∫_δ^{π-δ} u' θ * v θ‖ ≤ ∫_δ^{π-δ} |cos θ / sin² θ| = 2 / sin δ - 2 ≤ 2 / sin δ`.
  have hbd_mid : ‖∫ θ in δ..(Real.pi - δ), u' θ * v θ‖ ≤ 2 / Real.sin δ := by
    have hnorm_int : ‖∫ θ in δ..(Real.pi - δ), u' θ * v θ‖ ≤
        ∫ θ in δ..(Real.pi - δ), ‖u' θ * v θ‖ :=
      intervalIntegral.norm_integral_le_integral_norm hle
    have hnorm_eq : Set.EqOn (fun θ => ‖u' θ * v θ‖)
        (fun θ => |Real.cos θ| / Real.sin θ ^ 2) (Set.uIcc δ (Real.pi - δ)) := by
      intro θ _
      dsimp only
      rw [norm_mul, hnorm_v, mul_one]
      dsimp only [u']
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (sq_nonneg (Real.sin θ))]
    rw [intervalIntegral.integral_congr hnorm_eq] at hnorm_int
    -- Split at `π / 2` where `cos` changes sign.
    have hcont_abs : ContinuousOn (fun θ => |Real.cos θ| / Real.sin θ ^ 2)
        (Set.uIcc δ (Real.pi - δ)) := by
      intro θ hθ
      have hs : Real.sin θ ≠ 0 := (hsin_pos θ hθ).ne'
      exact ((Real.continuous_cos.abs.continuousAt.div
        (Real.continuous_sin.pow 2).continuousAt (pow_ne_zero 2 hs))).continuousWithinAt
    have hsplit : ∫ θ in δ..(Real.pi - δ), |Real.cos θ| / Real.sin θ ^ 2 =
        (∫ θ in δ..(Real.pi / 2), |Real.cos θ| / Real.sin θ ^ 2) +
        (∫ θ in (Real.pi / 2)..(Real.pi - δ), |Real.cos θ| / Real.sin θ ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_abs.mono (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
          (by rw [Set.uIcc_of_le hle]; exact ⟨hδ1.le, by linarith⟩))).intervalIntegrable
        (hcont_abs.mono (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le hle]; exact ⟨hδ1.le, by linarith⟩) Set.right_mem_uIcc)).intervalIntegrable).symm
    have h1 : ∫ θ in δ..(Real.pi / 2), |Real.cos θ| / Real.sin θ ^ 2 = (Real.sin δ)⁻¹ - 1 := by
      have heq1 : Set.EqOn (fun θ => |Real.cos θ| / Real.sin θ ^ 2)
          (fun θ => Real.cos θ / Real.sin θ ^ 2) (Set.uIcc δ (Real.pi / 2)) := by
        intro θ hθ
        dsimp only
        rw [Set.uIcc_of_le hδ1.le] at hθ
        rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)]
      rw [intervalIntegral.integral_congr heq1]
      have hderiv : ∀ θ ∈ Set.uIcc δ (Real.pi / 2),
          HasDerivAt (fun x => -(Real.sin x)⁻¹) (Real.cos θ / Real.sin θ ^ 2) θ := by
        intro θ hθ
        rw [Set.uIcc_of_le hδ1.le] at hθ
        have hs : Real.sin θ ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])).ne'
        convert ((Real.hasDerivAt_sin θ).inv hs).neg using 1
        ring
      have hcont1 : ContinuousOn (fun θ => Real.cos θ / Real.sin θ ^ 2) (Set.uIcc δ (Real.pi / 2)) := by
        intro θ hθ
        rw [Set.uIcc_of_le hδ1.le] at hθ
        have hs : Real.sin θ ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])).ne'
        exact (Real.continuous_cos.continuousAt.div
          (Real.continuous_sin.pow 2).continuousAt (pow_ne_zero 2 hs)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont1.intervalIntegrable,
        Real.sin_pi_div_two]
      ring
    have h2 : ∫ θ in (Real.pi / 2)..(Real.pi - δ), |Real.cos θ| / Real.sin θ ^ 2 =
        (Real.sin δ)⁻¹ - 1 := by
      have hle2 : Real.pi / 2 ≤ Real.pi - δ := by linarith
      have heq2 : Set.EqOn (fun θ => |Real.cos θ| / Real.sin θ ^ 2)
          (fun θ => -(Real.cos θ / Real.sin θ ^ 2)) (Set.uIcc (Real.pi / 2) (Real.pi - δ)) := by
        intro θ hθ
        dsimp only
        rw [Set.uIcc_of_le hle2] at hθ
        have hcos_le : Real.cos θ ≤ 0 := by
          have := Real.cos_nonneg_of_mem_Icc (x := Real.pi - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
          rw [Real.cos_pi_sub] at this
          linarith
        rw [abs_of_nonpos hcos_le, neg_div]
      rw [intervalIntegral.integral_congr heq2]
      have hderiv : ∀ θ ∈ Set.uIcc (Real.pi / 2) (Real.pi - δ),
          HasDerivAt (fun x => (Real.sin x)⁻¹) (-(Real.cos θ / Real.sin θ ^ 2)) θ := by
        intro θ hθ
        rw [Set.uIcc_of_le hle2] at hθ
        have hs : Real.sin θ ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])).ne'
        convert (Real.hasDerivAt_sin θ).inv hs using 1
        ring
      have hcont2 : ContinuousOn (fun θ => -(Real.cos θ / Real.sin θ ^ 2))
          (Set.uIcc (Real.pi / 2) (Real.pi - δ)) := by
        intro θ hθ
        rw [Set.uIcc_of_le hle2] at hθ
        have hs : Real.sin θ ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])).ne'
        exact (Real.continuous_cos.continuousAt.div
          (Real.continuous_sin.pow 2).continuousAt (pow_ne_zero 2 hs)).neg.continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable,
        Real.sin_pi_div_two, hsin_sym]
      ring
    rw [hsplit, h1, h2] at hnorm_int
    linarith [show (Real.sin δ)⁻¹ + (Real.sin δ)⁻¹ = 2 / Real.sin δ by ring]
  have htotal : ρ * ‖∫ θ in δ..(Real.pi - δ), v θ‖ ≤ 4 / Real.sin δ := by
    calc ρ * ‖∫ θ in δ..(Real.pi - δ), v θ‖
        = ‖-(Complex.I * (ρ : ℂ)) * ∫ θ in δ..(Real.pi - δ), v θ‖ := hnorm_lhs.symm
      _ = ‖u (Real.pi - δ) * v (Real.pi - δ) - u δ * v δ -
            ∫ θ in δ..(Real.pi - δ), u' θ * v θ‖ := by rw [hibp]
      _ ≤ ‖u (Real.pi - δ) * v (Real.pi - δ) - u δ * v δ‖ +
            ‖∫ θ in δ..(Real.pi - δ), u' θ * v θ‖ := norm_sub_le _ _
      _ ≤ 2 / Real.sin δ + 2 / Real.sin δ := add_le_add hbd_end hbd_mid
      _ = 4 / Real.sin δ := by ring
  rw [le_div_iff₀ (mul_pos hρ hsin_δ_pos)]
  have := mul_le_mul_of_nonneg_right htotal hsin_δ_pos.le
  rw [div_mul_cancel₀ _ hsin_δ_pos.ne'] at this
  linarith

/--
Uniform `O((1 + ρ)^(-1/2))` decay of the unit-circle Fourier multiplier. -/
theorem circleMultiplier_norm_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖circleMultiplier ρ‖ ≤ 10 / Real.sqrt (1 + ρ) := by
  let f : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (ρ : ℂ) * (Real.cos θ : ℂ))
  have hf_norm : ∀ θ : ℝ, ‖f θ‖ = 1 := fun θ => by
    dsimp only [f]
    rw [mul_assoc, ← Complex.ofReal_mul]
    exact norm_exp_I_mul_real (ρ * Real.cos θ)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  by_cases hsmall : ρ ≤ 4
  · rw [circleMultiplier_eq_half, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have h1 : ‖∫ θ in (0 : ℝ)..Real.pi, f θ‖ ≤ Real.pi := by
      calc ‖∫ θ in (0 : ℝ)..Real.pi, f θ‖
          ≤ ∫ θ in (0 : ℝ)..Real.pi, ‖f θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le
        _ = ∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ) :=
            intervalIntegral.integral_congr (fun θ _ => hf_norm θ)
        _ = Real.pi := by simp
    have hle1 : Real.pi⁻¹ * ‖∫ θ in (0 : ℝ)..Real.pi, f θ‖ ≤ 1 := by
      calc Real.pi⁻¹ * ‖∫ θ in (0 : ℝ)..Real.pi, f θ‖
          ≤ Real.pi⁻¹ * Real.pi := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ Real.pi_ne_zero
    have hsq : Real.sqrt (1 + ρ) ≤ 10 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have hpos : 0 < Real.sqrt (1 + ρ) := Real.sqrt_pos.mpr (by linarith)
    have h1le : 1 ≤ 10 / Real.sqrt (1 + ρ) := (one_le_div hpos).mpr hsq
    exact hle1.trans h1le
  push Not at hsmall
  have hρ_pos : 0 < ρ := by linarith
  let δ : ℝ := 1 / Real.sqrt ρ
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hsqrt_gt2 : 2 < Real.sqrt ρ := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ]
    rw [one_div, one_div]
    exact inv_strictAnti₀ (by norm_num) hsqrt_gt2
  have hδ_lt_pi2 : δ < Real.pi / 2 := lt_trans hδ_lt_half (by linarith [Real.pi_gt_three])
  have hle_mid : δ ≤ Real.pi - δ := by linarith
  -- Split `∫_0^π f` into `[0, δ] + [δ, π - δ] + [π - δ, π]`.
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi, f θ) =
      (∫ θ in (0 : ℝ)..δ, f θ) + (∫ θ in δ..(Real.pi - δ), f θ) +
      (∫ θ in (Real.pi - δ)..Real.pi, f θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 δ)
      (hf_cont.intervalIntegrable (μ := volume) δ (Real.pi - δ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 (Real.pi - δ))
      (hf_cont.intervalIntegrable (μ := volume) (Real.pi - δ) Real.pi)
    rw [← h2, ← h1]
  have hend1 : ‖∫ θ in (0 : ℝ)..δ, f θ‖ ≤ δ := by
    calc ‖∫ θ in (0 : ℝ)..δ, f θ‖
        ≤ ∫ θ in (0 : ℝ)..δ, ‖f θ‖ := intervalIntegral.norm_integral_le_integral_norm hδ_pos.le
      _ = ∫ _ in (0 : ℝ)..δ, (1 : ℝ) := intervalIntegral.integral_congr (fun θ _ => hf_norm θ)
      _ = δ := by simp
  have hend2 : ‖∫ θ in (Real.pi - δ)..Real.pi, f θ‖ ≤ δ := by
    calc ‖∫ θ in (Real.pi - δ)..Real.pi, f θ‖
        ≤ ∫ θ in (Real.pi - δ)..Real.pi, ‖f θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ _ in (Real.pi - δ)..Real.pi, (1 : ℝ) :=
          intervalIntegral.integral_congr (fun θ _ => hf_norm θ)
      _ = δ := by simp
  have hmid := norm_integral_exp_I_cos_mid hρ_pos hδ_pos hδ_lt_pi2
  have hsin_lb : 2 / Real.pi * δ ≤ Real.sin δ := Real.mul_le_sin hδ_pos.le hδ_lt_pi2.le
  have hmid2 : 4 / (ρ * Real.sin δ) ≤ 2 * Real.pi / Real.sqrt ρ := by
    have h1 : 0 < ρ * (2 / Real.pi * δ) := by positivity
    have h2 : ρ * (2 / Real.pi * δ) ≤ ρ * Real.sin δ :=
      mul_le_mul_of_nonneg_left hsin_lb hρ_pos.le
    calc 4 / (ρ * Real.sin δ)
        ≤ 4 / (ρ * (2 / Real.pi * δ)) := div_le_div_of_nonneg_left (by norm_num) h1 h2
      _ = 2 * Real.pi / Real.sqrt ρ := by
          dsimp only [δ]
          have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
          field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hρ_pos).ne']
          nlinarith [hsq]
  rw [circleMultiplier_eq_half, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have htot : ‖∫ θ in (0 : ℝ)..Real.pi, f θ‖ ≤ (2 + 2 * Real.pi) / Real.sqrt ρ := by
    rw [hsplit]
    calc ‖(∫ θ in (0 : ℝ)..δ, f θ) + (∫ θ in δ..(Real.pi - δ), f θ) +
            (∫ θ in (Real.pi - δ)..Real.pi, f θ)‖
        ≤ ‖(∫ θ in (0 : ℝ)..δ, f θ) + (∫ θ in δ..(Real.pi - δ), f θ)‖ +
            ‖∫ θ in (Real.pi - δ)..Real.pi, f θ‖ := norm_add_le _ _
      _ ≤ ‖∫ θ in (0 : ℝ)..δ, f θ‖ + ‖∫ θ in δ..(Real.pi - δ), f θ‖ +
            ‖∫ θ in (Real.pi - δ)..Real.pi, f θ‖ := by gcongr; exact norm_add_le _ _
      _ ≤ δ + 2 * Real.pi / Real.sqrt ρ + δ := by linarith [hend1, hend2, hmid, hmid2]
      _ = (2 + 2 * Real.pi) / Real.sqrt ρ := by dsimp only [δ]; ring
  have hratio : Real.pi⁻¹ * ((2 + 2 * Real.pi) / Real.sqrt ρ) ≤ 10 / Real.sqrt (1 + ρ) := by
    have hsqrt_le : Real.sqrt (1 + ρ) ≤ 2 * Real.sqrt ρ := by
      have h1 : 1 + ρ ≤ 4 * ρ := by linarith
      calc Real.sqrt (1 + ρ) ≤ Real.sqrt (4 * ρ) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 4 * Real.sqrt ρ := Real.sqrt_mul (by norm_num) ρ
        _ = 2 * Real.sqrt ρ := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hconst : Real.pi⁻¹ * (2 + 2 * Real.pi) ≤ 5 := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      rw [inv_mul_le_iff₀ Real.pi_pos]
      linarith
    have hpos1 : 0 < Real.sqrt (1 + ρ) := Real.sqrt_pos.mpr (by linarith)
    have hpos2 : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
    calc Real.pi⁻¹ * ((2 + 2 * Real.pi) / Real.sqrt ρ)
        = (Real.pi⁻¹ * (2 + 2 * Real.pi)) / Real.sqrt ρ := by ring
      _ ≤ 5 / Real.sqrt ρ := div_le_div_of_nonneg_right hconst hpos2.le
      _ = 10 / (2 * Real.sqrt ρ) := by ring
      _ ≤ 10 / Real.sqrt (1 + ρ) := div_le_div_of_nonneg_left (by norm_num) hpos1 hsqrt_le
  exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans hratio

/-! ### 2. Uniform anti-alternation multiplier lower bound -/

/-- If `cos u ≤ -1 + ε` (with `0 ≤ ε`), then `u` lies within `√(5 ε)` of some odd multiple `(2k+1)π`. -/
private lemma exists_odd_pi_near_of_one_add_cos_lt {u ε : ℝ} (_hε : 0 < ε)
    (hcos : 1 + Real.cos u < ε) :
    ∃ k : ℤ, |u - (2 * (k : ℝ) + 1) * Real.pi| < Real.sqrt (5 * ε) := by
  -- Choose `k = round((u / π - 1) / 2)` so `|(u / π - 1) / 2 - k| ≤ 1/2`, i.e., `|u - (2k+1)π| ≤ π`.
  let k : ℤ := round ((u / Real.pi - 1) / 2)
  have hround : |(u / Real.pi - 1) / 2 - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
  let d : ℝ := u - (2 * (k : ℝ) + 1) * Real.pi
  have hd_le : |d| ≤ Real.pi := by
    have hmul : d = 2 * Real.pi * ((u / Real.pi - 1) / 2 - (k : ℝ)) := by
      dsimp only [d]; field_simp [Real.pi_ne_zero]; ring
    rw [hmul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    linarith [mul_le_mul_of_nonneg_left hround (by positivity : 0 ≤ 2 * Real.pi)]
  -- `1 + cos u = 1 - cos d = 2 sin²(d / 2) ≥ 2 * (2 / π * |d| / 2)² ≥ d² / 5`.
  have hcos_eq : 1 + Real.cos u = 2 * Real.sin (d / 2) ^ 2 := by
    have hu : u = d + (2 * (k : ℝ) + 1) * Real.pi := by dsimp only [d]; ring
    rw [hu, show d + (2 * (k : ℝ) + 1) * Real.pi = (d + Real.pi) + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    have h1 := Real.cos_two_mul' (d / 2)
    rw [show 2 * (d / 2) = d by ring] at h1
    have h2 := Real.cos_sq_add_sin_sq (d / 2)
    nlinarith
  have hsin_lb : (2 / Real.pi) * (|d| / 2) ≤ |Real.sin (d / 2)| := by
    have h1 : Real.sin (|d| / 2) = |Real.sin (d / 2)| := by
      rcases le_total 0 d with hd0 | hd0
      · rw [abs_of_nonneg hd0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by rw [abs_of_nonneg hd0] at hd_le; linarith))]
      · rw [abs_of_nonpos hd0, neg_div, Real.sin_neg, abs_of_nonpos
          (by have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(d / 2)) (by linarith)
                (by rw [abs_of_nonpos hd0] at hd_le; linarith)
              rw [Real.sin_neg] at this; linarith)]
    rw [← h1]
    exact Real.mul_le_sin (by positivity) (by linarith)
  have hlb : d ^ 2 / 5 ≤ 1 + Real.cos u := by
    rw [hcos_eq]
    have hsq : ((2 / Real.pi) * (|d| / 2)) ^ 2 ≤ Real.sin (d / 2) ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hsin_lb
      simpa [sq] using this
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hcoeff : (1 : ℝ) / 10 ≤ (1 / Real.pi) ^ 2 := by
      rw [one_div, one_div, inv_pow]
      have hpi_sq : Real.pi ^ 2 < 10 := by
        have := Real.pi_lt_d2
        nlinarith [Real.pi_pos]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hpi_sq.le
    have hsimp : ((2 / Real.pi) * (|d| / 2)) ^ 2 = (1 / Real.pi) ^ 2 * d ^ 2 := by
      rw [show (2 / Real.pi) * (|d| / 2) = (1 / Real.pi) * |d| by ring, mul_pow, sq_abs]
    rw [hsimp] at hsq
    nlinarith [sq_nonneg d]
  refine ⟨k, ?_⟩
  rw [Real.lt_sqrt (abs_nonneg _)]
  rw [sq_abs]
  linarith

/-- If `f` has derivative `|f'| ≥ c > 0` on `[a, b]`, any subset where `|f θ - y| < η`
has Lebesgue measure at most `2 η / c`. -/
private lemma measure_preimage_sublevel_le {f f' : ℝ → ℝ} {a b c η y : ℝ}
    (_hab : a ≤ b) (hc : 0 < c) (hη : 0 < η)
    (hderiv : ∀ θ ∈ Icc a b, HasDerivAt f (f' θ) θ)
    (hmono : (∀ θ ∈ Icc a b, c ≤ f' θ) ∨ (∀ θ ∈ Icc a b, f' θ ≤ -c)) :
    volume {θ ∈ Icc a b | |f θ - y| < η} ≤ ENNReal.ofReal (2 * η / c) := by
  set S : Set ℝ := {θ ∈ Icc a b | |f θ - y| < η}
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨θ₀, hθ₀⟩
  · rw [hEmpty, measure_empty]; exact bot_le
  have hbddL : BddBelow S := ⟨a, fun θ hθ => hθ.1.1⟩
  have hsub2 : S ⊆ Icc (sInf S) (sInf S + 2 * η / c) := by
    intro θ hθ
    refine ⟨csInf_le hbddL hθ, ?_⟩
    have hlb : ∀ θ₁ ∈ S, θ - 2 * η / c ≤ θ₁ := by
      intro θ₁ hθ₁
      have hdiff : |f θ - f θ₁| < 2 * η := by
        have : f θ - f θ₁ = (f θ - y) - (f θ₁ - y) := by ring
        rw [this]
        calc |(f θ - y) - (f θ₁ - y)| ≤ |f θ - y| + |f θ₁ - y| := abs_sub _ _
          _ < η + η := add_lt_add hθ.2 hθ₁.2
          _ = 2 * η := by ring
      by_cases hle' : θ ≤ θ₁
      · linarith [show 0 < 2 * η / c by positivity]
      push Not at hle'
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hle'
        (fun x hx => (hderiv x ⟨le_trans hθ₁.1.1 hx.1, le_trans hx.2 hθ.1.2⟩).continuousAt.continuousWithinAt)
        (fun x hx => hderiv x ⟨le_trans hθ₁.1.1 hx.1.le, le_trans hx.2.le hθ.1.2⟩)
      have hξI : ξ ∈ Icc a b := ⟨le_trans hθ₁.1.1 hξ.1.le, le_trans hξ.2.le hθ.1.2⟩
      have hfc : c ≤ |f' ξ| := by
        rcases hmono with hm | hm
        · exact (hm ξ hξI).trans (le_abs_self _)
        · exact (by linarith [hm ξ hξI] : c ≤ -f' ξ).trans (neg_le_abs _)
      have hne' : θ - θ₁ ≠ 0 := by linarith
      have heq : f θ - f θ₁ = f' ξ * (θ - θ₁) := by rw [hslope, div_mul_cancel₀ _ hne']
      have hmul : c * (θ - θ₁) ≤ |f θ - f θ₁| := by
        rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hle')]
        exact mul_le_mul_of_nonneg_right hfc (sub_pos.mpr hle').le
      have h1 : θ - θ₁ ≤ 2 * η / c := by rw [le_div_iff₀ hc]; linarith
      linarith
    have := le_csInf ⟨θ₀, hθ₀⟩ hlb
    linarith
  calc volume S ≤ volume (Icc (sInf S) (sInf S + 2 * η / c)) := measure_mono hsub2
    _ = ENNReal.ofReal (2 * η / c) := by rw [Real.volume_Icc]; simp

/-- uniform Plancherel anti-alternation multiplier lower bound.
For any measurable `E ⊆ (0, 2π)` of measure `≥ δ > 0`, and ANY frequency `(r, φ)`,
`∫_{θ ∈ E} (2 + 2 cos(r cos(θ - φ))) dθ ≥ δ⁵ / 13107200`. -/
theorem antiAlternation_multiplier_lower_bound {E : Set ℝ} (hEm : MeasurableSet E)
    (hEsub : E ⊆ Ioo 0 (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ)
    (hE : δ ≤ (volume E).toReal) (r φ : ℝ) :
    δ ^ 5 / 32000000 ≤ ∫ θ in E, (2 + 2 * Real.cos (r * Real.cos (θ - φ))) := by
  -- Reduce to `φ = 0` by `2π`-periodicity of `θ ↦ 2 + 2 cos(r cos θ)` and `r ≥ 0` by evenness.
  suffices h0 : ∀ {F : Set ℝ}, MeasurableSet F → F ⊆ Ioo 0 (2 * Real.pi) →
      δ ≤ (volume F).toReal → ∀ {ρ : ℝ}, 0 ≤ ρ →
      δ ^ 5 / 32000000 ≤ ∫ θ in F, (2 + 2 * Real.cos (ρ * Real.cos θ)) by
    -- Shift `E` by `-φ` modulo `2π` into `Ioo 0 (2π)` (up to a null point `0`).
    let g : ℝ → ℝ := fun θ => 2 + 2 * Real.cos (|r| * Real.cos θ)
    have hg_eq : ∀ θ, 2 + 2 * Real.cos (r * Real.cos (θ - φ)) = g (θ - φ) := fun θ => by
      dsimp only [g]
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr]
      · rw [abs_of_nonpos hr, neg_mul, Real.cos_neg]
    -- Translate `E` by `-φ`: `E1 := (· - φ) '' E` lies in `Ioo (-φ) (2π - φ)`.
    -- Cut `E1` at `k * (2π)` where `k = ⌊-φ / (2π)⌋ + 1`.
    let k : ℤ := ⌊-φ / (2 * Real.pi)⌋ + 1
    let c : ℝ := (k : ℝ) * (2 * Real.pi)
    have hc_gt : -φ < c := by
      have h1 : -φ / (2 * Real.pi) < (⌊-φ / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      dsimp only [c, k]; push_cast
      exact (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h1
    have hc_le : c ≤ 2 * Real.pi - φ := by
      have h1 : (⌊-φ / (2 * Real.pi)⌋ : ℝ) ≤ -φ / (2 * Real.pi) := Int.floor_le _
      dsimp only [c, k]; push_cast
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Real.pi)
      rw [div_mul_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at h2
      linarith
    let E1 : Set ℝ := (fun x => x - φ) '' E
    let A : Set ℝ := (fun x => x - (c - 2 * Real.pi)) '' (E1 ∩ Ioo (-φ) c)
    let B : Set ℝ := (fun x => x - c) '' (E1 ∩ Ioo c (2 * Real.pi - φ))
    have hA_sub : A ⊆ Ioo (2 * Real.pi - φ - c) (2 * Real.pi) := by
      rintro _ ⟨x, ⟨_, hx1, hx2⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    have hB_sub : B ⊆ Ioo 0 (2 * Real.pi - φ - c) := by
      rintro _ ⟨x, ⟨_, hx1, hx2⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro x hA hB
      linarith [(hA_sub hA).1, (hB_sub hB).2]
    have hA_sub2 : A ⊆ Ioo 0 (2 * Real.pi) := fun x hx =>
      ⟨by linarith [(hA_sub hx).1, hc_le], (hA_sub hx).2⟩
    have hB_sub2 : B ⊆ Ioo 0 (2 * Real.pi) := fun x hx =>
      ⟨(hB_sub hx).1, by linarith [(hB_sub hx).2, hc_gt]⟩
    have hE1_meas : MeasurableSet E1 :=
      (MeasurableEquiv.subRight φ).measurableSet_image.mpr hEm
    have hA_meas : MeasurableSet A :=
      (MeasurableEquiv.subRight (c - 2 * Real.pi)).measurableSet_image.mpr
        (hE1_meas.inter measurableSet_Ioo)
    have hB_meas : MeasurableSet B :=
      (MeasurableEquiv.subRight c).measurableSet_image.mpr
        (hE1_meas.inter measurableSet_Ioo)
    have hvol_sub (S : Set ℝ) (t : ℝ) : volume ((fun x => x - t) '' S) = volume S := by
      have hmp := measurePreserving_sub_right (volume : Measure ℝ) t
      nth_rw 1 [← hmp.map_eq]
      have happ : (Measure.map (MeasurableEquiv.subRight t) volume) ((fun x => x - t) '' S) =
          volume ((MeasurableEquiv.subRight t) ⁻¹' ((fun x => x - t) '' S)) :=
        (MeasurableEquiv.subRight t).map_apply _
      exact happ.trans (by
        congr 1
        exact Set.preimage_image_eq S sub_left_injective)
    have hvol_E1 : volume E1 = volume E := hvol_sub E φ
    have hE1_sub : E1 ⊆ Ioo (-φ) (2 * Real.pi - φ) := by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨by linarith [(hEsub hx).1], by linarith [(hEsub hx).2]⟩
    have hE1_split : E1 = (E1 ∩ Ioo (-φ) c) ∪ (E1 ∩ {c}) ∪ (E1 ∩ Ioo c (2 * Real.pi - φ)) := by
      ext x; constructor
      · intro hx
        have hI := hE1_sub hx
        rcases lt_trichotomy x c with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hx, hI.1, hlt⟩)
        · exact Or.inl (Or.inr ⟨hx, rfl⟩)
        · exact Or.inr ⟨hx, hgt, hI.2⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hvol_AB : volume (A ∪ B) = volume E := by
      rw [measure_union hAB_disj hB_meas]
      have hvolA : volume A = volume (E1 ∩ Ioo (-φ) c) := hvol_sub _ _
      have hvolB : volume B = volume (E1 ∩ Ioo c (2 * Real.pi - φ)) := hvol_sub _ _
      rw [hvolA, hvolB, ← hvol_E1]
      nth_rw 3 [hE1_split]
      have hdisj1 : Disjoint (E1 ∩ Ioo (-φ) c) (E1 ∩ {c}) :=
        Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2.2, Set.mem_singleton_iff.mp h2.2]
      have hdisj2 : Disjoint ((E1 ∩ Ioo (-φ) c) ∪ (E1 ∩ {c})) (E1 ∩ Ioo c (2 * Real.pi - φ)) :=
        Set.disjoint_left.mpr fun x h1 h2 => by
          rcases h1 with h1 | h1
          · linarith [h1.2.2, h2.2.1]
          · linarith [Set.mem_singleton_iff.mp h1.2, h2.2.1]
      rw [measure_union hdisj2 (hE1_meas.inter measurableSet_Ioo),
        measure_union hdisj1 (hE1_meas.inter (measurableSet_singleton c))]
      have hnull : volume (E1 ∩ {c}) = 0 :=
        measure_mono_null inter_subset_right (by simp)
      rw [hnull, add_zero]
    have hg_per : ∀ x, g (x + c) = g x ∧ g (x + (c - 2 * Real.pi)) = g x := by
      intro x
      have h1 : Real.cos (x + c) = Real.cos x := by
        dsimp only [c]; exact Real.cos_add_int_mul_two_pi x k
      have h2 : Real.cos (x + (c - 2 * Real.pi)) = Real.cos x := by
        have : x + (c - 2 * Real.pi) = x + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp only [c]; push_cast; ring
        rw [this]; exact Real.cos_add_int_mul_two_pi x (k - 1)
      exact ⟨by simp [g, h1], by simp [g, h2]⟩
    have hint_eq : ∫ θ in E, (2 + 2 * Real.cos (r * Real.cos (θ - φ))) =
        ∫ θ in A ∪ B, g θ := by
      have h1 : ∫ θ in E, (2 + 2 * Real.cos (r * Real.cos (θ - φ))) = ∫ x in E1, g x := by
        simp_rw [hg_eq]
        rw [← integral_indicator hEm, ← integral_indicator hE1_meas]
        have hind : (fun θ => E.indicator (fun t => g (t - φ)) θ) =
            fun θ => E1.indicator g (θ - φ) := by
          ext θ
          by_cases hθ : θ ∈ E
          · have hθ' : θ - φ ∈ E1 := ⟨θ, hθ, rfl⟩
            simp [hθ, hθ']
          · have hθ' : θ - φ ∉ E1 := fun ⟨t, ht, heq⟩ => hθ ((by linarith : θ = t) ▸ ht)
            simp [hθ, hθ']
        rw [hind]
        simpa [sub_eq_add_neg] using MeasureTheory.integral_add_right_eq_self (E1.indicator g) (-φ)
      rw [h1]
      have hg_int : ∀ S : Set ℝ, volume S < ∞ → IntegrableOn g S volume := fun S hS => by
        have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS⟩
        refine ⟨(by unfold g; fun_prop : Continuous g).aestronglyMeasurable, ?_⟩
        refine HasFiniteIntegral.of_bounded (C := 4) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_le]
        have := Real.neg_one_le_cos (|r| * Real.cos x)
        have := Real.cos_le_one (|r| * Real.cos x)
        dsimp only [g]
        constructor <;> linarith
      have hE1_fin : volume E1 < ∞ :=
        (measure_mono hE1_sub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      have hA_fin : volume A < ∞ :=
        (measure_mono hA_sub2).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      have hB_fin : volume B < ∞ :=
        (measure_mono hB_sub2).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      rw [setIntegral_union hAB_disj hB_meas (hg_int A hA_fin) (hg_int B hB_fin)]
      have hintA : ∫ x in A, g x = ∫ x in E1 ∩ Ioo (-φ) c, g x := by
        rw [← integral_indicator hA_meas, ← integral_indicator (hE1_meas.inter measurableSet_Ioo)]
        have hind : (fun x => A.indicator g x) =
            fun x => (E1 ∩ Ioo (-φ) c).indicator g (x + (c - 2 * Real.pi)) := by
          ext x
          by_cases hx : x ∈ A
          · rcases hx with ⟨y, hy, rfl⟩
            have hy' : y - (c - 2 * Real.pi) + (c - 2 * Real.pi) = y := by ring
            rw [Set.indicator_of_mem (s := A) ⟨y, hy, rfl⟩, hy', Set.indicator_of_mem hy]
            have := (hg_per (y - (c - 2 * Real.pi))).2
            rw [hy'] at this
            exact this.symm
          · have hx' : x + (c - 2 * Real.pi) ∉ E1 ∩ Ioo (-φ) c := fun h =>
              hx ⟨x + (c - 2 * Real.pi), h, by ring⟩
            simp [hx, hx']
        rw [hind]
        exact MeasureTheory.integral_add_right_eq_self ((E1 ∩ Ioo (-φ) c).indicator g) (c - 2 * Real.pi)
      have hintB : ∫ x in B, g x = ∫ x in E1 ∩ Ioo c (2 * Real.pi - φ), g x := by
        rw [← integral_indicator hB_meas, ← integral_indicator (hE1_meas.inter measurableSet_Ioo)]
        have hind : (fun x => B.indicator g x) = fun x => (E1 ∩ Ioo c (2 * Real.pi - φ)).indicator g (x + c) := by
          ext x
          by_cases hx : x ∈ B
          · rcases hx with ⟨y, hy, rfl⟩
            have hy' : y - c + c = y := by ring
            rw [Set.indicator_of_mem (s := B) ⟨y, hy, rfl⟩, hy', Set.indicator_of_mem hy]
            have := (hg_per (y - c)).1
            rw [hy'] at this
            exact this.symm
          · have hx' : x + c ∉ E1 ∩ Ioo c (2 * Real.pi - φ) := fun h =>
              hx ⟨x + c, h, by ring⟩
            simp [hx, hx']
        rw [hind]
        exact MeasureTheory.integral_add_right_eq_self ((E1 ∩ Ioo c (2 * Real.pi - φ)).indicator g) c
      rw [hintA, hintB]
      nth_rw 1 [hE1_split]
      have hdisj1 : Disjoint (E1 ∩ Ioo (-φ) c) (E1 ∩ {c}) :=
        Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2.2, Set.mem_singleton_iff.mp h2.2]
      have hdisj2 : Disjoint ((E1 ∩ Ioo (-φ) c) ∪ (E1 ∩ {c})) (E1 ∩ Ioo c (2 * Real.pi - φ)) :=
        Set.disjoint_left.mpr fun x h1 h2 => by
          rcases h1 with h1 | h1
          · linarith [h1.2.2, h2.2.1]
          · linarith [Set.mem_singleton_iff.mp h1.2, h2.2.1]
      have hnull : volume (E1 ∩ {c}) = 0 := measure_mono_null inter_subset_right (by simp)
      rw [setIntegral_union hdisj2 (hE1_meas.inter measurableSet_Ioo)
          (hg_int _ ((measure_mono (Set.union_subset inter_subset_left inter_subset_left)).trans_lt hE1_fin))
          (hg_int _ ((measure_mono inter_subset_left).trans_lt hE1_fin)),
        setIntegral_union hdisj1 (hE1_meas.inter (measurableSet_singleton c))
          (hg_int _ ((measure_mono inter_subset_left).trans_lt hE1_fin))
          (hg_int _ (by rw [hnull]; simp)),
        setIntegral_measure_zero _ hnull, add_zero]
    rw [hint_eq]
    exact h0 (hA_meas.union hB_meas) (Set.union_subset hA_sub2 hB_sub2)
      (by rwa [hvol_AB]) (abs_nonneg r)
  -- Now prove the `φ = 0`, `ρ ≥ 0` case!
  intro F hFm hFsub hF ρ hρ
  have hF_le_2pi : (volume F).toReal ≤ 2 * Real.pi := by
    have h1 : volume F ≤ volume (Ioo 0 (2 * Real.pi)) := measure_mono hFsub
    have hfin : volume (Ioo 0 (2 * Real.pi)) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have h2 := ENNReal.toReal_mono hfin h1
    simpa [Real.volume_Ioo, ENNReal.toReal_ofReal Real.pi_pos.le] using h2
  have hδ_le_2pi : δ ≤ 2 * Real.pi := hF.trans hF_le_2pi
  have hF_fin : volume F < ∞ :=
    (measure_mono hFsub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hInt_F : IntegrableOn (fun θ => 2 + 2 * Real.cos (ρ * Real.cos θ)) F volume := by
    have : IsFiniteMeasure (volume.restrict F) := ⟨by rw [Measure.restrict_apply_univ]; exact hF_fin⟩
    refine ⟨(by fun_prop : Continuous fun θ => 2 + 2 * Real.cos (ρ * Real.cos θ)).aestronglyMeasurable, ?_⟩
    refine HasFiniteIntegral.of_bounded (C := 4) ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.neg_one_le_cos (ρ * Real.cos θ), Real.cos_le_one (ρ * Real.cos θ)]
  by_cases hρ1 : ρ ≤ 1
  · -- For `0 ≤ ρ ≤ 1`, `|ρ cos θ| ≤ 1 ≤ π / 2`, so `cos(ρ cos θ) ≥ 0`, hence integrand ≥ 2.
    have hge2 : ∀ θ, (2 : ℝ) ≤ 2 + 2 * Real.cos (ρ * Real.cos θ) := fun θ => by
      have habs : |ρ * Real.cos θ| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_nonneg hρ]
        have h1 : ρ * |Real.cos θ| ≤ 1 * 1 := mul_le_mul hρ1 (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one
        linarith [Real.pi_gt_three]
      rw [abs_le] at habs
      linarith [Real.cos_nonneg_of_mem_Icc habs]
    have hlb : 2 * (volume F).toReal ≤ ∫ θ in F, (2 + 2 * Real.cos (ρ * Real.cos θ)) := by
      calc 2 * (volume F).toReal
          = ∫ _ in F, (2 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
        _ ≤ ∫ θ in F, (2 + 2 * Real.cos (ρ * Real.cos θ)) :=
            setIntegral_mono (integrableOn_const (hs := hF_fin.ne)) hInt_F hge2
    have hδ7 : δ ≤ 7 := by linarith [Real.pi_lt_d2]
    have hpow : δ ^ 5 / 32000000 ≤ 2 * δ := by
      have h4 : δ ^ 4 ≤ 7 ^ 4 := pow_le_pow_left₀ hδ.le hδ7 4
      have h5 : δ ^ 5 = δ ^ 4 * δ := by ring
      nlinarith
    linarith
  push Not at hρ1
  -- Case `ρ > 1`: exclude `2α`-neighborhoods of `0, π, 2π` (`α = δ / 16`) and bad sublevels.
  let α : ℝ := δ / 16
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have h2α_lt : 2 * α < Real.pi / 2 := by dsimp only [α]; linarith
  let ε : ℝ := δ ^ 4 / 16000000
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let Bad : Set ℝ := F ∩ {θ : ℝ | 1 + Real.cos (ρ * Real.cos θ) < ε}
  let Good : Set ℝ := F \ Bad
  have hBad_meas : MeasurableSet Bad :=
    hFm.inter (measurableSet_lt (by fun_prop) measurable_const)
  have hGood_meas : MeasurableSet Good := hFm.diff hBad_meas
  -- Split `Bad` into the flat region `S_flat` (near `0, π, 2π`) and the two monotone intervals
  -- `J₁ = [2α, π - 2α]`, `J₂ = [π + 2α, 2π - 2α]`.
  let S_flat : Set ℝ := Ioo 0 (2 * α) ∪ Ioo (Real.pi - 2 * α) (Real.pi + 2 * α) ∪
    Ioo (2 * Real.pi - 2 * α) (2 * Real.pi)
  let J₁ : Set ℝ := Icc (2 * α) (Real.pi - 2 * α)
  let J₂ : Set ℝ := Icc (Real.pi + 2 * α) (2 * Real.pi - 2 * α)
  have hcov_Ioo : Ioo 0 (2 * Real.pi) ⊆ S_flat ∪ J₁ ∪ J₂ := by
    intro θ hθ
    by_cases h1 : θ < 2 * α
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hθ.1, h1⟩)))
    by_cases h2 : θ ≤ Real.pi - 2 * α
    · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
    by_cases h3 : θ < Real.pi + 2 * α
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, h3⟩)))
    by_cases h4 : θ ≤ 2 * Real.pi - 2 * α
    · exact Or.inr ⟨by linarith, h4⟩
    exact Or.inl (Or.inl (Or.inr ⟨by linarith, hθ.2⟩))
  -- Measure of `S_flat ≤ 8α = δ/2`.
  have hvol_flat : volume S_flat ≤ ENNReal.ofReal (δ / 2) := by
    calc volume S_flat
        ≤ volume (Ioo 0 (2 * α) ∪ Ioo (Real.pi - 2 * α) (Real.pi + 2 * α)) +
            volume (Ioo (2 * Real.pi - 2 * α) (2 * Real.pi)) := measure_union_le _ _
      _ ≤ volume (Ioo 0 (2 * α)) + volume (Ioo (Real.pi - 2 * α) (Real.pi + 2 * α)) +
            volume (Ioo (2 * Real.pi - 2 * α) (2 * Real.pi)) := by
          gcongr; exact measure_union_le _ _
      _ = ENNReal.ofReal (2 * α) + ENNReal.ofReal (4 * α) + ENNReal.ofReal (2 * α) := by
          simp only [Real.volume_Ioo]
          congr 2 <;> congr 1 <;> ring
      _ = ENNReal.ofReal (8 * α) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ = ENNReal.ofReal (δ / 2) := by dsimp only [α]; congr 1; ring
  -- On `J₁` and `J₂`, `|sin θ| ≥ (2/π) * 2α = 4α/π ≥ α`.
  have hsin_J1 : ∀ θ ∈ J₁, α ≤ Real.sin θ := by
    intro θ hθ
    rcases le_total θ (Real.pi / 2) with hle | hge
    · have h1 : (2 / Real.pi) * (2 * α) ≤ (2 / Real.pi) * θ := by
        have := hθ.1; gcongr
      have h2 := Real.mul_le_sin (by linarith [hθ.1]) hle
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h3 : α ≤ (2 / Real.pi) * (2 * α) := by
        rw [show (2 / Real.pi) * (2 * α) = (4 / Real.pi) * α by ring]
        have : (1 : ℝ) ≤ 4 / Real.pi := (one_le_div Real.pi_pos).mpr hpi4.le
        nlinarith
      linarith
    · rw [← Real.sin_pi_sub]
      have h1 : (2 / Real.pi) * (2 * α) ≤ (2 / Real.pi) * (Real.pi - θ) := by
        have := hθ.2; gcongr; linarith
      have h2 := Real.mul_le_sin (x := Real.pi - θ) (by linarith [hθ.2]) (by linarith)
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h3 : α ≤ (2 / Real.pi) * (2 * α) := by
        rw [show (2 / Real.pi) * (2 * α) = (4 / Real.pi) * α by ring]
        have : (1 : ℝ) ≤ 4 / Real.pi := (one_le_div Real.pi_pos).mpr hpi4.le
        nlinarith
      linarith
  have hsin_J2 : ∀ θ ∈ J₂, α ≤ -Real.sin θ := by
    intro θ hθ
    have hmem : θ - Real.pi ∈ J₁ := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have := hsin_J1 (θ - Real.pi) hmem
    rwa [Real.sin_sub_pi] at this
  have hsqrt5ε_le : Real.sqrt (5 * ε) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hδ7 : δ ≤ 7 := by linarith [Real.pi_lt_d2]
    dsimp only [ε]
    have h4 : δ ^ 4 ≤ 7 ^ 4 := pow_le_pow_left₀ hδ.le hδ7 4
    linarith
  let N : ℕ := ⌊ρ / 3⌋₊ + 2
  let Ks : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hKs_card : (Ks.card : ℝ) ≤ 6 * ρ := by
    have hcard : Ks.card = 2 * N + 1 := by
      dsimp only [Ks]
      rw [Int.card_Icc]
      omega
    have hN_le : (N : ℝ) ≤ ρ / 3 + 2 := by
      dsimp only [N]; push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ ρ / 3)]
    rw [hcard]; push_cast
    linarith
  have hmem_Ks : ∀ (θ : ℝ) (k : ℤ), |ρ * Real.cos θ - (2 * (k : ℝ) + 1) * Real.pi| < Real.sqrt (5 * ε) →
      k ∈ Ks := by
    intro θ k hlt
    have hcos1 : |ρ * Real.cos θ| ≤ ρ := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < ρ)]
      exact mul_le_of_le_one_right (by linarith) (Real.abs_cos_le_one θ)
    have hpi_bd : |(2 * (k : ℝ) + 1) * Real.pi| < ρ + 1 := by
      have htri : |(2 * (k : ℝ) + 1) * Real.pi| ≤
          |ρ * Real.cos θ| + |ρ * Real.cos θ - (2 * (k : ℝ) + 1) * Real.pi| := by
        have := abs_sub_abs_le_abs_sub ((2 * (k : ℝ) + 1) * Real.pi) (ρ * Real.cos θ)
        rw [abs_sub_comm] at this
        linarith
      linarith
    rw [abs_mul, abs_of_pos Real.pi_pos] at hpi_bd
    have h3 : |2 * (k : ℝ) + 1| * 3 < ρ + 1 := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hnn : 0 ≤ |2 * (k : ℝ) + 1| := abs_nonneg _
      nlinarith
    have hk_bd : |(k : ℝ)| < (N : ℝ) := by
      have h1 : 2 * |(k : ℝ)| - 1 ≤ |2 * (k : ℝ) + 1| := by
        have := abs_sub_abs_le_abs_sub (2 * (k : ℝ)) (-1)
        simpa [abs_mul] using this
      have hfloor : ρ / 3 - 1 < (⌊ρ / 3⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (ρ / 3)]
      dsimp only [N]; push_cast
      linarith
    rw [abs_lt] at hk_bd
    simp only [Ks, Finset.mem_Icc]
    have hlo : (-(N : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith [hk_bd.1]
    have hhi : (k : ℝ) ≤ ((N : ℤ) : ℝ) := by push_cast; linarith [hk_bd.2]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  -- Cover `Bad ∩ J₁` and `Bad ∩ J₂` by the finite union over `k ∈ Ks`.
  have hsub_J1 : Bad ∩ J₁ ⊆ ⋃ k ∈ Ks,
      {θ ∈ J₁ | |ρ * Real.cos θ - (2 * (k : ℝ) + 1) * Real.pi| < Real.sqrt (5 * ε)} := by
    intro θ ⟨hBad, hJ⟩
    obtain ⟨k, hk⟩ := exists_odd_pi_near_of_one_add_cos_lt hε_pos hBad.2
    exact mem_biUnion (hmem_Ks θ k hk) ⟨hJ, hk⟩
  have hsub_J2 : Bad ∩ J₂ ⊆ ⋃ k ∈ Ks,
      {θ ∈ J₂ | |ρ * Real.cos θ - (2 * (k : ℝ) + 1) * Real.pi| < Real.sqrt (5 * ε)} := by
    intro θ ⟨hBad, hJ⟩
    obtain ⟨k, hk⟩ := exists_odd_pi_near_of_one_add_cos_lt hε_pos hBad.2
    exact mem_biUnion (hmem_Ks θ k hk) ⟨hJ, hk⟩
  have hderiv_cos : ∀ θ : ℝ, HasDerivAt (fun x => ρ * Real.cos x) (-(ρ * Real.sin θ)) θ := fun θ => by
    have := (Real.hasDerivAt_cos θ).const_mul ρ
    convert this using 1; ring
  have hpiece_J1 : ∀ k ∈ Ks,
      volume {θ ∈ J₁ | |ρ * Real.cos θ - (2 * (k : ℝ) + 1) * Real.pi| < Real.sqrt (5 * ε)} ≤
        ENNReal.ofReal (2 * Real.sqrt (5 * ε) / (ρ * α)) := by
    intro k _
    refine measure_preimage_sublevel_le (by linarith) (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (fun θ _ => hderiv_cos θ) (Or.inr fun θ hθ => ?_)
    have := hsin_J1 θ hθ
    nlinarith
  have hpiece_J2 : ∀ k ∈ Ks,
      volume {θ ∈ J₂ | |ρ * Real.cos θ - (2 * (k : ℝ) + 1) * Real.pi| < Real.sqrt (5 * ε)} ≤
        ENNReal.ofReal (2 * Real.sqrt (5 * ε) / (ρ * α)) := by
    intro k _
    refine measure_preimage_sublevel_le (by linarith) (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (fun θ _ => hderiv_cos θ) (Or.inl fun θ hθ => ?_)
    have := hsin_J2 θ hθ
    nlinarith
  have hvol_J1 : volume (Bad ∩ J₁) ≤ ENNReal.ofReal (δ / 8) := by
    calc volume (Bad ∩ J₁)
        ≤ volume (⋃ k ∈ Ks, {θ ∈ J₁ | |ρ * Real.cos θ - (2 * (k : ℝ) + 1) * Real.pi| < Real.sqrt (5 * ε)}) :=
          measure_mono hsub_J1
      _ ≤ ∑ k ∈ Ks, volume {θ ∈ J₁ | |ρ * Real.cos θ - (2 * (k : ℝ) + 1) * Real.pi| < Real.sqrt (5 * ε)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Ks, ENNReal.ofReal (2 * Real.sqrt (5 * ε) / (ρ * α)) :=
          Finset.sum_le_sum hpiece_J1
      _ = ENNReal.ofReal ((Ks.card : ℝ) * (2 * Real.sqrt (5 * ε) / (ρ * α))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (δ / 8) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (Ks.card : ℝ) * (2 * Real.sqrt (5 * ε) / (ρ * α)) ≤
              (6 * ρ) * (2 * Real.sqrt (5 * ε) / (ρ * α)) :=
            mul_le_mul_of_nonneg_right hKs_card (by positivity)
          have h2 : (6 * ρ) * (2 * Real.sqrt (5 * ε) / (ρ * α)) = 12 * Real.sqrt (5 * ε) / α := by
            field_simp [(by linarith : ρ ≠ 0), hα_pos.ne']
            ring
          have h3 : 12 * Real.sqrt (5 * ε) / α ≤ δ / 8 := by
            rw [div_le_iff₀ hα_pos]
            have hsq : Real.sqrt (5 * ε) ≤ (5 / 2) * (δ ^ 2 / 4000) := by
              have h5 : 5 * ε ≤ ((5 / 2) * (δ ^ 2 / 4000)) ^ 2 := by
                dsimp only [ε]; nlinarith [pow_nonneg hδ.le 4]
              exact (Real.sqrt_le_iff).mpr ⟨by positivity, h5⟩
            dsimp only [α]
            nlinarith
          linarith
  have hvol_J2 : volume (Bad ∩ J₂) ≤ ENNReal.ofReal (δ / 8) := by
    calc volume (Bad ∩ J₂)
        ≤ volume (⋃ k ∈ Ks, {θ ∈ J₂ | |ρ * Real.cos θ - (2 * (k : ℝ) + 1) * Real.pi| < Real.sqrt (5 * ε)}) :=
          measure_mono hsub_J2
      _ ≤ ∑ k ∈ Ks, volume {θ ∈ J₂ | |ρ * Real.cos θ - (2 * (k : ℝ) + 1) * Real.pi| < Real.sqrt (5 * ε)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Ks, ENNReal.ofReal (2 * Real.sqrt (5 * ε) / (ρ * α)) :=
          Finset.sum_le_sum hpiece_J2
      _ = ENNReal.ofReal ((Ks.card : ℝ) * (2 * Real.sqrt (5 * ε) / (ρ * α))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (δ / 8) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (Ks.card : ℝ) * (2 * Real.sqrt (5 * ε) / (ρ * α)) ≤
              (6 * ρ) * (2 * Real.sqrt (5 * ε) / (ρ * α)) :=
            mul_le_mul_of_nonneg_right hKs_card (by positivity)
          have h2 : (6 * ρ) * (2 * Real.sqrt (5 * ε) / (ρ * α)) = 12 * Real.sqrt (5 * ε) / α := by
            field_simp [(by linarith : ρ ≠ 0), hα_pos.ne']
            ring
          have h3 : 12 * Real.sqrt (5 * ε) / α ≤ δ / 8 := by
            rw [div_le_iff₀ hα_pos]
            have hsq : Real.sqrt (5 * ε) ≤ (5 / 2) * (δ ^ 2 / 4000) := by
              have h5 : 5 * ε ≤ ((5 / 2) * (δ ^ 2 / 4000)) ^ 2 := by
                dsimp only [ε]; nlinarith [pow_nonneg hδ.le 4]
              exact (Real.sqrt_le_iff).mpr ⟨by positivity, h5⟩
            dsimp only [α]
            nlinarith
          linarith
  have hBad_cov : Bad ⊆ S_flat ∪ (Bad ∩ J₁) ∪ (Bad ∩ J₂) := by
    intro θ hθ
    rcases hcov_Ioo (hFsub hθ.1) with (hfl | hj1) | hj2
    · exact Or.inl (Or.inl hfl)
    · exact Or.inl (Or.inr ⟨hθ, hj1⟩)
    · exact Or.inr ⟨hθ, hj2⟩
  have hvol_Bad : volume Bad ≤ ENNReal.ofReal (3 * δ / 4) := by
    calc volume Bad
        ≤ volume (S_flat ∪ (Bad ∩ J₁) ∪ (Bad ∩ J₂)) := measure_mono hBad_cov
      _ ≤ volume (S_flat ∪ (Bad ∩ J₁)) + volume (Bad ∩ J₂) := measure_union_le _ _
      _ ≤ volume S_flat + volume (Bad ∩ J₁) + volume (Bad ∩ J₂) := by
          gcongr; exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 8) + ENNReal.ofReal (δ / 8) :=
          add_le_add (add_le_add hvol_flat hvol_J1) hvol_J2
      _ = ENNReal.ofReal (3 * δ / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hBad_toReal : (volume Bad).toReal ≤ 3 * δ / 4 := by
    rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * δ / 4)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_Bad
  have hGood_toReal : δ / 4 ≤ (volume Good).toReal := by
    have hBad_fin : volume Bad ≠ ∞ := ((measure_mono inter_subset_left).trans_lt hF_fin).ne
    have hdiff : (volume Good).toReal = (volume F).toReal - (volume Bad).toReal := by
      rw [measure_sdiff inter_subset_left hBad_meas.nullMeasurableSet hBad_fin,
        ENNReal.toReal_sub_of_le (measure_mono inter_subset_left) hF_fin.ne]
    linarith
  have hnn : ∀ θ, 0 ≤ 2 + 2 * Real.cos (ρ * Real.cos θ) := fun θ => by
    linarith [Real.neg_one_le_cos (ρ * Real.cos θ)]
  have hGood_ge : ∀ θ ∈ Good, 2 * ε ≤ 2 + 2 * Real.cos (ρ * Real.cos θ) := by
    intro θ hθ
    have hnot : ¬ (1 + Real.cos (ρ * Real.cos θ) < ε) := fun h => hθ.2 ⟨hθ.1, h⟩
    linarith
  have hGood_fin : volume Good < ∞ := (measure_mono sdiff_subset).trans_lt hF_fin
  calc δ ^ 5 / 32000000
      = (2 * ε) * (δ / 4) := by dsimp only [ε]; ring
    _ ≤ (2 * ε) * (volume Good).toReal := mul_le_mul_of_nonneg_left hGood_toReal (by positivity)
    _ = ∫ _ in Good, (2 * ε) := by rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    _ ≤ ∫ θ in Good, (2 + 2 * Real.cos (ρ * Real.cos θ)) :=
        setIntegral_mono_on (integrableOn_const (hs := hGood_fin.ne))
          (hInt_F.mono_set sdiff_subset) hGood_meas hGood_ge
    _ ≤ ∫ θ in F, (2 + 2 * Real.cos (ρ * Real.cos θ)) :=
        setIntegral_mono_set hInt_F (Eventually.of_forall hnn) (Eventually.of_forall sdiff_subset)

/-! ### 3. Part I single-frequency Gaussian inequalities -/

/-- Gaussian multiplier `m(u) = exp(-u²)`. -/
def gaussM (u : ℝ) : ℝ := Real.exp (-(u ^ 2))

/-- Weight `W(z) = min(z, z^(-1/2))` for `z > 0`, `W(0) = 0`. -/
def weightW (z : ℝ) : ℝ := if z ≤ 0 then 0 else min z (z ^ (-(1 : ℝ) / 2))

private lemma gaussM_pos (u : ℝ) : 0 < gaussM u := Real.exp_pos _
private lemma gaussM_le_one (u : ℝ) : gaussM u ≤ 1 := by
  unfold gaussM; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])

private lemma sq_mul_gaussM_le_one (u : ℝ) : u ^ 2 * gaussM u ≤ 1 := by
  unfold gaussM
  have h1 : u ^ 2 + 1 ≤ Real.exp (u ^ 2) := by
    have := Real.add_one_le_exp (u ^ 2); linarith
  have h2 : u ^ 2 ≤ Real.exp (u ^ 2) := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr h2

private lemma gaussM_sub_le {w z : ℝ} (_hw : 0 ≤ w) (_hwz : w ≤ z) :
    gaussM w - gaussM z ≤ gaussM w * min 1 (z ^ 2) := by
  unfold gaussM
  have hfact : Real.exp (-(w ^ 2)) - Real.exp (-(z ^ 2)) =
      Real.exp (-(w ^ 2)) * (1 - Real.exp (-(z ^ 2 - w ^ 2))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  rw [hfact]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine le_min ?_ ?_
  · linarith [Real.exp_pos (-(z ^ 2 - w ^ 2))]
  · have h1 : 1 - (z ^ 2 - w ^ 2) ≤ Real.exp (-(z ^ 2 - w ^ 2)) := by
      have := Real.add_one_le_exp (-(z ^ 2 - w ^ 2)); linarith
    nlinarith [sq_nonneg w]

/-- `min(1, z²) m(z)² + z² m(z)² ≤ 4 W(z)` for `z > 0`. -/
theorem single_freq_U {z : ℝ} (hz : 0 < z) :
    min 1 (z ^ 2) * gaussM z ^ 2 + z ^ 2 * gaussM z ^ 2 ≤ 4 * weightW z := by
  have hW : weightW z = min z (z ^ (-(1 : ℝ) / 2)) := by
    unfold weightW; rw [ite_eq_right (not_le.mpr hz)]
  rw [hW]
  have hm1 : gaussM z ≤ 1 := gaussM_le_one z
  have hm0 : 0 ≤ gaussM z := (gaussM_pos z).le
  rcases le_total z 1 with hz1 | hz1
  · have hminW : min z (z ^ (-(1 : ℝ) / 2)) = z := by
      apply min_eq_left
      have hge1 : (1 : ℝ) ≤ z ^ (-(1 : ℝ) / 2) := by
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hz.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hz _)).mpr (Real.rpow_le_one hz.le hz1 (by norm_num))
      linarith
    rw [hminW]
    have hzsq : z ^ 2 ≤ z := by nlinarith
    have hm2 : gaussM z ^ 2 ≤ 1 := by nlinarith
    have h1 : min 1 (z ^ 2) * gaussM z ^ 2 ≤ z := by
      calc min 1 (z ^ 2) * gaussM z ^ 2 ≤ z ^ 2 * 1 :=
            mul_le_mul (min_le_right _ _) hm2 (by positivity) (by positivity)
        _ ≤ z := by linarith
    have h2 : z ^ 2 * gaussM z ^ 2 ≤ z := by nlinarith
    linarith
  · have hminW : min z (z ^ (-(1 : ℝ) / 2)) = z ^ (-(1 : ℝ) / 2) := by
      apply min_eq_right
      have hle1 : z ^ (-(1 : ℝ) / 2) ≤ 1 := by
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hz.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz1 (by norm_num))
      linarith
    rw [hminW]
    -- Show `z ^ 2 * gaussM z ^ 2 ≤ z ^ (-1/2)`: since `z^(5/2) ≤ z^3`, `z^2 exp(-2 z^2) ≤ z^(-1/2)`
    -- follows from `e^{2 z^2} ≥ 1 + 2 z^2 + 2 z^4 ≥ 2 z^4 ≥ z^(5/2)` (for `z ≥ 1`)!
    have hbound : z ^ 2 * gaussM z ^ 2 ≤ z ^ (-(1 : ℝ) / 2) := by
      have hexp : z ^ 3 ≤ Real.exp (2 * z ^ 2) := by
        have h1 : (2 * z ^ 2) ^ 2 / 2 + 2 * z ^ 2 + 1 ≤ Real.exp (2 * z ^ 2) := by
          have := Real.sum_le_exp_of_nonneg (x := 2 * z ^ 2) (by positivity) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have h2 : z ^ 3 ≤ (2 * z ^ 2) ^ 2 / 2 := by nlinarith [sq_nonneg (z - 1)]
        linarith [sq_nonneg z]
      have hpow : 1 / z ≤ z ^ (-(1 : ℝ) / 2) := by
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hz.le, one_div]
        refine inv_anti₀ (Real.rpow_pos_of_pos hz _) ?_
        have h1 : z ^ ((1 : ℝ) / 2) ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
        simpa using h1
      have hgauss : gaussM z ^ 2 = (Real.exp (2 * z ^ 2))⁻¹ := by
        unfold gaussM
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; ring
      rw [hgauss, ← div_eq_mul_inv]
      have hle_inv : z ^ 2 / Real.exp (2 * z ^ 2) ≤ 1 / z := by
        rw [div_le_div_iff₀ (Real.exp_pos _) hz]
        nlinarith
      linarith
    have h1 : min 1 (z ^ 2) * gaussM z ^ 2 ≤ z ^ 2 * gaussM z ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith [Real.rpow_pos_of_pos hz (-(1 : ℝ) / 2)]

/-- `min(1, z²) m(w)² + w² m(w)² + v² m(v)² ≤ 3 E`
where `E = min(1, v²) m(w)`, for `0 < w ≤ z ≤ v`. -/
theorem single_freq_E {w z v : ℝ} (hw : 0 < w) (hwz : w ≤ z) (hzv : z ≤ v) :
    min 1 (z ^ 2) * gaussM w ^ 2 + w ^ 2 * gaussM w ^ 2 + v ^ 2 * gaussM v ^ 2 ≤
      3 * (min 1 (v ^ 2) * gaussM w) := by
  have hm_w1 : gaussM w ≤ 1 := gaussM_le_one w
  have hm_w0 : 0 ≤ gaussM w := (gaussM_pos w).le
  have hm_vw : gaussM v ≤ gaussM w := by
    unfold gaussM
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hm_v0 : 0 ≤ gaussM v := (gaussM_pos v).le
  have h1 : min 1 (z ^ 2) * gaussM w ^ 2 ≤ min 1 (v ^ 2) * gaussM w := by
    have hmin : min 1 (z ^ 2) ≤ min 1 (v ^ 2) := min_le_min_left 1 (by nlinarith)
    have hsq : gaussM w ^ 2 ≤ gaussM w := by nlinarith
    exact mul_le_mul hmin hsq (sq_nonneg _) (le_min zero_le_one (sq_nonneg _))
  have h2 : w ^ 2 * gaussM w ^ 2 ≤ min 1 (v ^ 2) * gaussM w := by
    rcases le_total v 1 with hv1 | hv1
    · have hmin : min 1 (v ^ 2) = v ^ 2 := min_eq_right (by nlinarith)
      rw [hmin]
      have hsq : gaussM w ^ 2 ≤ gaussM w := by nlinarith
      have hwv : w ^ 2 ≤ v ^ 2 := by nlinarith
      exact mul_le_mul hwv hsq (sq_nonneg _) (sq_nonneg _)
    · have hmin : min 1 (v ^ 2) = 1 := min_eq_left (by nlinarith)
      rw [hmin, one_mul]
      have hw1 : w ^ 2 * gaussM w ≤ 1 := sq_mul_gaussM_le_one w
      calc w ^ 2 * gaussM w ^ 2 = (w ^ 2 * gaussM w) * gaussM w := by ring
        _ ≤ 1 * gaussM w := mul_le_mul_of_nonneg_right hw1 hm_w0
        _ = gaussM w := one_mul _
  have h3 : v ^ 2 * gaussM v ^ 2 ≤ min 1 (v ^ 2) * gaussM w := by
    rcases le_total v 1 with hv1 | hv1
    · have hmin : min 1 (v ^ 2) = v ^ 2 := min_eq_right (by nlinarith)
      rw [hmin]
      have hsq : gaussM v ^ 2 ≤ gaussM w := by nlinarith [gaussM_le_one v]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    · have hmin : min 1 (v ^ 2) = 1 := min_eq_left (by nlinarith)
      rw [hmin, one_mul]
      have hv_bd : v ^ 2 * gaussM v ≤ 1 := sq_mul_gaussM_le_one v
      calc v ^ 2 * gaussM v ^ 2 = (v ^ 2 * gaussM v) * gaussM v := by ring
        _ ≤ 1 * gaussM w := mul_le_mul hv_bd hm_vw hm_v0 zero_le_one
        _ = gaussM w := one_mul _
  linarith

/-- `(m(w) - m(z))² (1 + z⁻²) + (m(z) - m(v))² ≤ 3 E`
for `0 < w ≤ z ≤ v`. -/
theorem single_freq_diff {w z v : ℝ} (hw : 0 < w) (hwz : w ≤ z) (hzv : z ≤ v) :
    (gaussM w - gaussM z) ^ 2 * (1 + z ^ (-2 : ℤ)) + (gaussM z - gaussM v) ^ 2 ≤
      3 * (min 1 (v ^ 2) * gaussM w) := by
  have hz : 0 < z := lt_of_lt_of_le hw hwz
  have hm_w0 : 0 ≤ gaussM w := (gaussM_pos w).le
  have hm_w1 : gaussM w ≤ 1 := gaussM_le_one w
  have hm_zw : gaussM z ≤ gaussM w := by
    unfold gaussM; exact Real.exp_le_exp.mpr (by nlinarith)
  have hm_vz : gaussM v ≤ gaussM z := by
    unfold gaussM; exact Real.exp_le_exp.mpr (by nlinarith)
  have hd1 : 0 ≤ gaussM w - gaussM z := sub_nonneg.mpr hm_zw
  have hd2 : 0 ≤ gaussM z - gaussM v := sub_nonneg.mpr hm_vz
  have hsub1 := gaussM_sub_le hw.le hwz
  have hsub2 := gaussM_sub_le hz.le hzv
  -- Term 1a: `(m(w) - m(z))² ≤ m(w)² min(1, z²)² ≤ min(1, v²) m(w)`.
  have ht1a : (gaussM w - gaussM z) ^ 2 ≤ min 1 (v ^ 2) * gaussM w := by
    have h1 : (gaussM w - gaussM z) ^ 2 ≤ (gaussM w * min 1 (z ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hd1 hsub1 2
    have hmin_le : min 1 (z ^ 2) ^ 2 ≤ min 1 (v ^ 2) := by
      have hle1 : min 1 (z ^ 2) ≤ 1 := min_le_left _ _
      have hnn : 0 ≤ min 1 (z ^ 2) := le_min zero_le_one (sq_nonneg _)
      have hmon : min 1 (z ^ 2) ≤ min 1 (v ^ 2) := min_le_min_left 1 (by nlinarith)
      nlinarith
    have hm2 : gaussM w ^ 2 ≤ gaussM w := by nlinarith
    calc (gaussM w - gaussM z) ^ 2
        ≤ gaussM w ^ 2 * min 1 (z ^ 2) ^ 2 := by rw [← mul_pow]; exact h1
      _ ≤ gaussM w * min 1 (v ^ 2) := mul_le_mul hm2 hmin_le (sq_nonneg _) hm_w0
      _ = min 1 (v ^ 2) * gaussM w := mul_comm _ _
  -- Term 1b: `(m(w) - m(z))² / z² ≤ m(w)² min(1, z²)² / z² ≤ min(1, z²) m(w) ≤ min(1, v²) m(w)`.
  have ht1b : (gaussM w - gaussM z) ^ 2 * z ^ (-2 : ℤ) ≤ min 1 (v ^ 2) * gaussM w := by
    have hzsq : 0 < z ^ 2 := sq_pos_of_pos hz
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← div_eq_mul_inv]
    have h1 : (gaussM w - gaussM z) ^ 2 ≤ gaussM w ^ 2 * min 1 (z ^ 2) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hd1 hsub1 2
    have hmin_div : min 1 (z ^ 2) ^ 2 / z ^ 2 ≤ min 1 (z ^ 2) := by
      rcases le_total z 1 with hz1 | hz1
      · rw [min_eq_right (by nlinarith : z ^ 2 ≤ 1)]
        have : (z ^ 2) ^ 2 / z ^ 2 = z ^ 2 := by field_simp [hzsq.ne']
        linarith
      · rw [min_eq_left (by nlinarith : 1 ≤ z ^ 2)]
        rw [one_pow]
        exact div_le_one_of_le₀ (by nlinarith) hzsq.le
    have hmon : min 1 (z ^ 2) ≤ min 1 (v ^ 2) := min_le_min_left 1 (by nlinarith)
    have hm2 : gaussM w ^ 2 ≤ gaussM w := by nlinarith
    calc (gaussM w - gaussM z) ^ 2 / z ^ 2
        ≤ (gaussM w ^ 2 * min 1 (z ^ 2) ^ 2) / z ^ 2 := div_le_div_of_nonneg_right h1 hzsq.le
      _ = gaussM w ^ 2 * (min 1 (z ^ 2) ^ 2 / z ^ 2) := by ring
      _ ≤ gaussM w * min 1 (v ^ 2) :=
          mul_le_mul hm2 (hmin_div.trans hmon) (by positivity) hm_w0
      _ = min 1 (v ^ 2) * gaussM w := mul_comm _ _
  -- Term 2: `(m(z) - m(v))² ≤ m(z)² min(1, v²)² ≤ min(1, v²) m(w)`.
  have ht2 : (gaussM z - gaussM v) ^ 2 ≤ min 1 (v ^ 2) * gaussM w := by
    have h1 : (gaussM z - gaussM v) ^ 2 ≤ gaussM z ^ 2 * min 1 (v ^ 2) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hd2 hsub2 2
    have hm2 : gaussM z ^ 2 ≤ gaussM w := by nlinarith [gaussM_pos z, gaussM_le_one z]
    have hmin2 : min 1 (v ^ 2) ^ 2 ≤ min 1 (v ^ 2) := by
      have h1' : min 1 (v ^ 2) ≤ 1 := min_le_left _ _
      have h0' : 0 ≤ min 1 (v ^ 2) := le_min zero_le_one (sq_nonneg _)
      nlinarith
    calc (gaussM z - gaussM v) ^ 2
        ≤ gaussM z ^ 2 * min 1 (v ^ 2) ^ 2 := h1
      _ ≤ gaussM w * min 1 (v ^ 2) := mul_le_mul hm2 hmin2 (sq_nonneg _) hm_w0
      _ = min 1 (v ^ 2) * gaussM w := mul_comm _ _
  linarith [show (gaussM w - gaussM z) ^ 2 * (1 + z ^ (-2 : ℤ)) =
    (gaussM w - gaussM z) ^ 2 + (gaussM w - gaussM z) ^ 2 * z ^ (-2 : ℤ) by ring]

/-- inverse-gradient multiplier inequality
`(m(w) - m(z)) / z ≤ min(1, z) m(w)` for `0 ≤ w ≤ z`, `z > 0`. -/
theorem single_freq_inv_grad {w z : ℝ} (hw : 0 ≤ w) (hz : 0 < z) (hwz : w ≤ z) :
    (gaussM w - gaussM z) / z ≤ min 1 z * gaussM w := by
  have h1 := gaussM_sub_le hw hwz
  have h2 : min 1 (z ^ 2) / z ≤ min 1 z := by
    rcases le_total z 1 with hz1 | hz1
    · rw [min_eq_right (by nlinarith : z ^ 2 ≤ 1), min_eq_right hz1]
      rw [sq, mul_div_cancel_right₀ z hz.ne']
    · rw [min_eq_left (by nlinarith : 1 ≤ z ^ 2), min_eq_left hz1]
      exact div_le_one_of_le₀ hz1 hz.le
  calc (gaussM w - gaussM z) / z
      ≤ (gaussM w * min 1 (z ^ 2)) / z := div_le_div_of_nonneg_right h1 hz.le
    _ = (min 1 (z ^ 2) / z) * gaussM w := by ring
    _ ≤ min 1 z * gaussM w := mul_le_mul_of_nonneg_right h2 (gaussM_pos w).le

/-! ### 4. Part I logarithmic shift averaging & uniform `E_j` series bound (Eq. (4)) -/

/-- for any `ρ > 0`, `R > 0`, `Q > 1`, and any `N : ℕ`,
`∫_0^1 ∑_{j=1}^N W(R Q^(-j-θ) ρ) dθ ≤ 3 / log Q`. -/
theorem log_shift_U_integral {R Q ρ : ℝ} (hR : 0 < R) (hQ : 1 < Q) (hρ : 0 < ρ) (N : ℕ) :
    ∫ θ in (0 : ℝ)..1, (∑ j ∈ Finset.Icc 1 N, weightW (R * Q ^ (-(j : ℝ) - θ) * ρ)) ≤
      3 / Real.log Q := by
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ
  have hW_int : ∀ j : ℕ, IntervalIntegrable (fun θ => weightW (R * Q ^ (-(j : ℝ) - θ) * ρ)) volume 0 1 := by
    intro j
    have hpos : ∀ θ : ℝ, 0 < R * Q ^ (-(j : ℝ) - θ) * ρ := fun θ =>
      mul_pos (mul_pos hR (Real.rpow_pos_of_pos (by linarith) _)) hρ
    have heq : (fun θ : ℝ => weightW (R * Q ^ (-(j : ℝ) - θ) * ρ)) =
        fun θ => min (R * Q ^ (-(j : ℝ) - θ) * ρ) ((R * Q ^ (-(j : ℝ) - θ) * ρ) ^ (-(1 : ℝ) / 2)) := by
      ext θ; unfold weightW; rw [ite_eq_right (not_le.mpr (hpos θ))]
    rw [heq]
    have hc : Continuous (fun θ : ℝ =>
        min (R * Q ^ (-(j : ℝ) - θ) * ρ) ((R * Q ^ (-(j : ℝ) - θ) * ρ) ^ (-(1 : ℝ) / 2))) := by
      have hc1 : Continuous (fun θ : ℝ => R * Q ^ (-(j : ℝ) - θ) * ρ) :=
        (continuous_const.mul (continuous_const.rpow (continuous_const.sub continuous_id)
          (fun _ => Or.inl (by linarith)))).mul continuous_const
      exact hc1.min (hc1.rpow continuous_const (fun θ => Or.inl (hpos θ).ne'))
    exact hc.intervalIntegrable 0 1
  -- Change variables `u = j + θ` on each `[0, 1]`, giving `∫_1^{N+1} W(R ρ Q^(-u)) du`.
  have hsum_int :
      ∫ θ in (0 : ℝ)..1, (∑ j ∈ Finset.Icc 1 N, weightW (R * Q ^ (-(j : ℝ) - θ) * ρ)) =
        ∑ j ∈ Finset.Icc 1 N, ∫ u in (j : ℝ)..((j : ℝ) + 1), weightW (R * ρ * Q ^ (-u)) := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => hW_int j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun u => weightW (R * ρ * Q ^ (-u))) (a := 0) (b := 1) (j : ℝ)
    simp only [add_zero] at hcomp
    rw [← hcomp]
    congr 1; ext θ
    congr 1
    rw [show -((j : ℝ) + θ) = -(j : ℝ) - θ by ring]
    ring
  rw [hsum_int]
  -- Collapse adjacent intervals `[1, 2], [2, 3], ..., [N, N+1]` into `[1, N + 1]`.
  have hcont_u : Continuous (fun u : ℝ => weightW (R * ρ * Q ^ (-u))) := by
    have hpos : ∀ u : ℝ, 0 < R * ρ * Q ^ (-u) := fun u =>
      mul_pos (mul_pos hR hρ) (Real.rpow_pos_of_pos (by linarith) _)
    have heq : (fun u : ℝ => weightW (R * ρ * Q ^ (-u))) =
        fun u => min (R * ρ * Q ^ (-u)) ((R * ρ * Q ^ (-u)) ^ (-(1 : ℝ) / 2)) := by
      ext u; unfold weightW; rw [ite_eq_right (not_le.mpr (hpos u))]
    rw [heq]
    have hc1 : Continuous (fun u : ℝ => R * ρ * Q ^ (-u)) :=
      continuous_const.mul (continuous_const.rpow continuous_neg (fun _ => Or.inl (by linarith)))
    exact hc1.min (hc1.rpow continuous_const (fun u => Or.inl (hpos u).ne'))
  have hcollapse : ∀ M : ℕ,
      ∑ j ∈ Finset.Icc 1 M, ∫ u in (j : ℝ)..((j : ℝ) + 1), weightW (R * ρ * Q ^ (-u)) =
        ∫ u in (1 : ℝ)..((M : ℝ) + 1), weightW (R * ρ * Q ^ (-u)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.sum_insert hnot, ih, add_comm]
      push_cast
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont_u.intervalIntegrable _ _) (hcont_u.intervalIntegrable _ _)
  rw [hcollapse N]
  -- Bound `∫_1^{N+1} W(R ρ Q^(-u)) du` by substituting `t = R ρ Q^(-u)` or splitting at `u₀ = log(R ρ)/log Q`!
  -- Even simpler: find an explicit antiderivative `F(u)` for `u ↦ W(R ρ Q^(-u))`!
  -- Let `c = R * ρ > 0` and `a = Real.log c / Real.log Q`, so `c * Q^(-u) = Q^(a - u)`!
  -- For `u ≤ a`: `Q^(a-u) ≥ 1`, so `W(Q^(a-u)) = Q^(-(a-u)/2) = exp((log Q / 2) * (u - a))`,
  -- whose integral on `(-∞, a]` is `2 / log Q`!
  -- For `u ≥ a`: `Q^(a-u) ≤ 1`, so `W(Q^(a-u)) = Q^(a-u) = exp(-log Q * (u - a))`,
  -- whose integral on `[a, ∞)` is `1 / log Q`!
  let a : ℝ := Real.log (R * ρ) / Real.log Q
  have hQ_eq (u : ℝ) : R * ρ * Q ^ (-u) = Real.exp (Real.log Q * (a - u)) := by
    have h1 : R * ρ = Real.exp (Real.log Q * a) := by
      dsimp only [a]
      rw [mul_div_cancel₀ _ hlogQ.ne', Real.exp_log (mul_pos hR hρ)]
    have h2 : Q ^ (-u) = Real.exp (Real.log Q * (-u)) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < Q)]
    rw [h1, h2, ← Real.exp_add]
    congr 1; ring
  -- Split `[1, N + 1]` at `a` so on `(-∞, a]` we integrate `F₁'` and on `[a, ∞)` we integrate `F₂'`.
  let F₁ : ℝ → ℝ := fun x => (2 / Real.log Q) * Real.exp ((Real.log Q / 2) * (x - a))
  let F₂ : ℝ → ℝ := fun x => (3 / Real.log Q) - (1 / Real.log Q) * Real.exp (-(Real.log Q) * (x - a))
  have hD₁ : ∀ x, HasDerivAt F₁ (Real.exp ((Real.log Q / 2) * (x - a))) x := fun x => by
    have h1 : HasDerivAt (fun t => (Real.log Q / 2) * (t - a)) (Real.log Q / 2) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (Real.log Q / 2)
    convert (h1.exp).const_mul (2 / Real.log Q) using 1
    field_simp [hlogQ.ne']
  have hD₂ : ∀ x, HasDerivAt F₂ (Real.exp (-(Real.log Q) * (x - a))) x := fun x => by
    have h1 : HasDerivAt (fun t => -(Real.log Q) * (t - a)) (-(Real.log Q)) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (-(Real.log Q))
    have h2 := ((h1.exp).const_mul (1 / Real.log Q)).const_sub (3 / Real.log Q)
    convert h2 using 1
    field_simp [hlogQ.ne']
  have hW_lt : ∀ x, x ≤ a → weightW (R * ρ * Q ^ (-x)) = Real.exp ((Real.log Q / 2) * (x - a)) := by
    intro x hx
    rw [hQ_eq x]
    unfold weightW
    rw [ite_eq_right (not_le.mpr (Real.exp_pos _))]
    have hge1 : 1 ≤ Real.exp (Real.log Q * (a - x)) :=
      Real.one_le_exp (mul_nonneg hlogQ.le (by linarith))
    have hrpow : (Real.exp (Real.log Q * (a - x))) ^ (-(1 : ℝ) / 2) =
        Real.exp ((Real.log Q / 2) * (x - a)) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hrpow, min_eq_right]
    have hle1 : Real.exp ((Real.log Q / 2) * (x - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    linarith
  have hW_gt : ∀ x, a ≤ x → weightW (R * ρ * Q ^ (-x)) = Real.exp (-(Real.log Q) * (x - a)) := by
    intro x hx
    rw [hQ_eq x]
    unfold weightW
    rw [ite_eq_right (not_le.mpr (Real.exp_pos _))]
    have hle1 : Real.exp (Real.log Q * (a - x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlogQ.le (by linarith))
    have hrpow : 1 ≤ (Real.exp (Real.log Q * (a - x))) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.exp_mul]
      exact Real.one_le_exp (by nlinarith)
    rw [min_eq_left (hle1.trans hrpow)]
    congr 1; ring
  have hint_le_a : ∀ p q : ℝ, p ≤ q → q ≤ a →
      ∫ u in p..q, weightW (R * ρ * Q ^ (-u)) = F₁ q - F₁ p := by
    intro p q hpq hqa
    have hcongr : Set.EqOn (fun u => weightW (R * ρ * Q ^ (-u)))
        (fun u => Real.exp ((Real.log Q / 2) * (u - a))) (Set.uIcc p q) := by
      intro u hu
      rw [Set.uIcc_of_le hpq] at hu
      exact hW_lt u (hu.2.trans hqa)
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD₁ u)
      ((by fun_prop : Continuous fun u => Real.exp ((Real.log Q / 2) * (u - a))).intervalIntegrable p q)
  have hint_ge_a : ∀ p q : ℝ, a ≤ p → p ≤ q →
      ∫ u in p..q, weightW (R * ρ * Q ^ (-u)) = F₂ q - F₂ p := by
    intro p q hap hpq
    have hcongr : Set.EqOn (fun u => weightW (R * ρ * Q ^ (-u)))
        (fun u => Real.exp (-(Real.log Q) * (u - a))) (Set.uIcc p q) := by
      intro u hu
      rw [Set.uIcc_of_le hpq] at hu
      exact hW_gt u (hap.trans hu.1)
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD₂ u)
      ((by fun_prop : Continuous fun u => Real.exp (-(Real.log Q) * (u - a))).intervalIntegrable p q)
  have hF1_pos : ∀ x, 0 ≤ F₁ x := fun x => by dsimp only [F₁]; positivity
  have hF1_le : ∀ x, x ≤ a → F₁ x ≤ 2 / Real.log Q := fun x hx => by
    dsimp only [F₁]
    have hexp : Real.exp ((Real.log Q / 2) * (x - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [show 0 < 2 / Real.log Q by positivity]
  have hF2_pos : ∀ x, a ≤ x → 2 / Real.log Q ≤ F₂ x := fun x hx => by
    dsimp only [F₂]
    have hexp : Real.exp (-(Real.log Q) * (x - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : (1 / Real.log Q) * Real.exp (-(Real.log Q) * (x - a)) ≤ 1 / Real.log Q := by
      nlinarith [show 0 < 1 / Real.log Q by positivity]
    have hdiff : 3 / Real.log Q - 1 / Real.log Q = 2 / Real.log Q := by ring
    linarith
  have hF2_le : ∀ x, F₂ x ≤ 3 / Real.log Q := fun x => by
    dsimp only [F₂]
    have : 0 < (1 / Real.log Q) * Real.exp (-(Real.log Q) * (x - a)) := by positivity
    linarith
  have h1leN : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  by_cases ha1 : a ≤ 1
  · rw [hint_ge_a 1 ((N : ℝ) + 1) ha1 h1leN]
    have hpos2 : 0 ≤ F₂ 1 := by
      have := hF2_pos 1 ha1
      linarith [show 0 < 2 / Real.log Q by positivity]
    linarith [hF2_le ((N : ℝ) + 1)]
  by_cases ha2 : (N : ℝ) + 1 ≤ a
  · rw [hint_le_a 1 ((N : ℝ) + 1) h1leN ha2]
    have h23 : 2 / Real.log Q ≤ 3 / Real.log Q := by
      have : 0 < 1 / Real.log Q := by positivity
      linarith [show 2 / Real.log Q = 2 * (1 / Real.log Q) by ring,
                show 3 / Real.log Q = 3 * (1 / Real.log Q) by ring]
    linarith [hF1_pos 1, hF1_le ((N : ℝ) + 1) ha2]
  push Not at ha1 ha2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_u.intervalIntegrable 1 a) (hcont_u.intervalIntegrable a ((N : ℝ) + 1)),
    hint_le_a 1 a ha1.le le_rfl, hint_ge_a a ((N : ℝ) + 1) le_rfl ha2.le]
  have hmatch : F₁ a = F₂ a := by
    simp only [F₁, F₂, sub_self, mul_zero, Real.exp_zero, mul_one]
    ring
  linarith [hF1_pos 1, hF2_le ((N : ℝ) + 1)]

/-! ### 5. Part II frequency-cutoff Plancherel bound (`O(η^(6/5))`, lines 752–763) -/

/-- abstract frequency-cutoff Plancherel estimate.
Splits a weighted inner product into low frequencies (`≤ M` terms, bounded by `L¹` sup bounds `A, B`)
and high frequencies (bounded via Cauchy–Schwarz by `(C / √K) * √A₂ * √B₂`). -/
theorem plancherel_cutoff_bound {ι : Type*} [DecidableEq ι] (S Low : Finset ι) (hLow : Low ⊆ S)
    {a b m : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hm : ∀ i, 0 ≤ m i)
    {A B A₂ B₂ C K : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha_inf : ∀ i ∈ Low, a i ≤ A) (hb_inf : ∀ i ∈ Low, b i ≤ B)
    (hm_le1 : ∀ i ∈ Low, m i ≤ 1)
    (hm_hi : ∀ i ∈ S \ Low, m i ≤ C / Real.sqrt K)
    (ha_l2 : ∑ i ∈ S, a i ^ 2 ≤ A₂) (hb_l2 : ∑ i ∈ S, b i ^ 2 ≤ B₂) :
    ∑ i ∈ S, a i * b i * m i ≤
      (Low.card : ℝ) * A * B + (C / Real.sqrt K) * Real.sqrt A₂ * Real.sqrt B₂ := by
  have hsplit : ∑ i ∈ S, a i * b i * m i =
      (∑ i ∈ Low, a i * b i * m i) + (∑ i ∈ S \ Low, a i * b i * m i) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hLow]
  rw [hsplit]
  have hlow_bd : ∑ i ∈ Low, a i * b i * m i ≤ (Low.card : ℝ) * A * B := by
    calc ∑ i ∈ Low, a i * b i * m i
        ≤ ∑ _i ∈ Low, A * B := Finset.sum_le_sum fun i hi => by
          have h1 : a i * b i ≤ A * B := mul_le_mul (ha_inf i hi) (hb_inf i hi) (hb i) hA
          calc a i * b i * m i ≤ (A * B) * 1 :=
                mul_le_mul h1 (hm_le1 i hi) (hm i) (mul_nonneg hA hB)
            _ = A * B := mul_one _
      _ = (Low.card : ℝ) * A * B := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hhi_bd : ∑ i ∈ S \ Low, a i * b i * m i ≤ (C / Real.sqrt K) * Real.sqrt A₂ * Real.sqrt B₂ := by
    have hcs : ∑ i ∈ S \ Low, a i * b i ≤
        Real.sqrt (∑ i ∈ S \ Low, a i ^ 2) * Real.sqrt (∑ i ∈ S \ Low, b i ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (S \ Low) a b
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (a i))]
      exact Real.le_sqrt_of_sq_le hsq
    have hA_sub : ∑ i ∈ S \ Low, a i ^ 2 ≤ A₂ :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _).trans ha_l2
    have hB_sub : ∑ i ∈ S \ Low, b i ^ 2 ≤ B₂ :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _).trans hb_l2
    calc ∑ i ∈ S \ Low, a i * b i * m i
        ≤ ∑ i ∈ S \ Low, a i * b i * (C / Real.sqrt K) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hm_hi i hi) (mul_nonneg (ha i) (hb i))
      _ = (C / Real.sqrt K) * ∑ i ∈ S \ Low, a i * b i := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (C / Real.sqrt K) * (Real.sqrt A₂ * Real.sqrt B₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hA_sub) (Real.sqrt_le_sqrt hB_sub)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (C / Real.sqrt K) * Real.sqrt A₂ * Real.sqrt B₂ := by ring
  linarith

/-- optimizing `K = η^(-2/5)` yields `(C₁ + C₂) η^(6/5)`,
so dividing by root area `η` gives `(C₁ + C₂) η^(1/5) → 0`. -/
theorem bad_set_eta_exponent {C₁ C₂ η : ℝ} (hη : 0 < η) :
    let K : ℝ := η ^ (-(2 : ℝ) / 5)
    C₁ * K ^ 2 * η ^ 2 + (C₂ / Real.sqrt K) * η = (C₁ + C₂) * η ^ ((6 : ℝ) / 5) := by
  intro K
  have hK2 : K ^ 2 * η ^ 2 = η ^ ((6 : ℝ) / 5) := by
    dsimp only [K]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, ← Real.rpow_natCast, ← Real.rpow_add hη]
    congr 1; norm_num
  have hKinv : (Real.sqrt K)⁻¹ * η = η ^ ((6 : ℝ) / 5) := by
    dsimp only [K]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hη.le, ← Real.rpow_neg hη.le]
    conv_lhs => rhs; rw [← Real.rpow_one η]
    rw [← Real.rpow_add hη]
    congr 1; norm_num
  calc C₁ * K ^ 2 * η ^ 2 + (C₂ / Real.sqrt K) * η
      = C₁ * (K ^ 2 * η ^ 2) + C₂ * ((Real.sqrt K)⁻¹ * η) := by rw [div_eq_mul_inv]; ring
    _ = C₁ * η ^ ((6 : ℝ) / 5) + C₂ * η ^ ((6 : ℝ) / 5) := by rw [hK2, hKinv]
    _ = (C₁ + C₂) * η ^ ((6 : ℝ) / 5) := by ring

#print axioms circleMultiplier_norm_le
#print axioms antiAlternation_multiplier_lower_bound
#print axioms single_freq_U
#print axioms single_freq_E
#print axioms single_freq_diff
#print axioms single_freq_inv_grad
#print axioms log_shift_U_integral
#print axioms plancherel_cutoff_bound
#print axioms bad_set_eta_exponent

end Graham.FourierDecay
