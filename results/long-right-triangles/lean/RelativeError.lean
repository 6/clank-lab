import ArcOverlap
import TriangleMotion
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Part I, Eq. (3): Smooth Derivatives of `smoothArcL` and Relative Error Bound

This module formalizes Part I, Eq. (3):

1. **Explicit partial derivatives of `smoothArcL ε` for `ε ∈ (0, 1)`**:
   `d1SmoothArcL`, `d2SmoothArcL`, `d3SmoothArcL` and mixed second partial derivatives
   `d12SmoothArcL`, `d13SmoothArcL`, `d23SmoothArcL`, together with `HasDerivAt`,
   separate convexity in all three variables, uniform bounds and Lipschitzness on `[0, 1]³`,
   second-order Taylor bound (`smoothArcL_second_order_taylor`), and separated Taylor
   lower bound retaining single-variable convexity (`smoothArcL_separated_taylor`).
2. **Pair-density `L²` grid approximation on `I × I` and small-`V` bound**:
   exact marginals of `domainD` (`1/5 - |u|`), coordinate-pair symmetries of `domainD`,
   grid approximation of `1_{domainD}` on `I × I` with `L²` error `≤ 2 / (5 √N)`,
   and the small-`V` relative error bound (`eq3_small_V`).
3. **Large-`V` compactness contradiction from `Eq2SmoothProp ε` and full Eq. (3)**:
   dyadic refinement of `subInterval`, weak convergence to `a*` on all `[p, q] ⊆ [-1/10, 1/10]`,
   and `eq3_relative_error`.
-/

noncomputable section

namespace Graham.RelativeError

open MeasureTheory Filter Topology Set Real
open Graham.ArcOverlap (arcL arcL_continuous arcL_comm_ab arcL_comm_bc arcL_comm_ac)
open Graham.TriangleMotion (betaDensity betaDensity_nonneg betaDensity_continuous
  integral_betaDensity arcL_nonneg arcL_lipschitz smoothArcL smoothArcL_nonneg
  smoothArcL_convex_third)

/-! ### 0. Shared Definitions (matching `CompactFourierLimit.lean`) -/

def intervalI : Set ℝ := Set.Ioo (-(1 : ℝ) / 10) (1 / 10)
def domainD : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ intervalI ∧ p.2 ∈ intervalI ∧ p.2 - p.1 ∈ intervalI}
noncomputable def nuAvg (F : ℝ × ℝ → ℝ) : ℝ := (100 / 3 : ℝ) * ∫ p in domainD, F p

/-- Uniform partition of `[-1/10, 1/10]` into `N` subintervals (when `N > 0`). -/
def subInterval (N : ℕ) (k : Fin N) : Set ℝ :=
  Set.Icc (-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (N : ℝ)))
          (-(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (N : ℝ)))

/-- The Eq. (2) hypothesis for `smoothArcL ε` (discharged by `CompactFourierLimit.eq2_tendsto_smoothArcL`). -/
def Eq2SmoothProp (ε : ℝ) : Prop :=
  ∀ (a_n b_n c_n : ℕ → ℝ → ℝ) (a b c L : ℝ),
    (∀ n, Measurable (a_n n)) → (∀ n, Measurable (b_n n)) → (∀ n, Measurable (c_n n)) →
    (∀ n u, a_n n u ∈ Set.Icc (0 : ℝ) 1) →
    (∀ n u, b_n n u ∈ Set.Icc (0 : ℝ) 1) →
    (∀ n u, c_n n u ∈ Set.Icc (0 : ℝ) 1) →
    a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → c ∈ Set.Icc (0 : ℝ) 1 →
    (∀ p q : ℝ, -(1 : ℝ) / 10 ≤ p → p ≤ q → q ≤ 1 / 10 →
      Filter.Tendsto (fun n => ∫ u in Set.Icc p q, a_n n u) Filter.atTop (nhds ((q - p) * a))) →
    (∀ p q : ℝ, -(1 : ℝ) / 10 ≤ p → p ≤ q → q ≤ 1 / 10 →
      Filter.Tendsto (fun n => ∫ u in Set.Icc p q, b_n n u) Filter.atTop (nhds ((q - p) * b))) →
    (∀ p q : ℝ, -(1 : ℝ) / 10 ≤ p → p ≤ q → q ≤ 1 / 10 →
      Filter.Tendsto (fun n => ∫ u in Set.Icc p q, c_n n u) Filter.atTop (nhds ((q - p) * c))) →
    Filter.Tendsto (fun n => nuAvg (fun p =>
      Graham.TriangleMotion.smoothArcL ε (a_n n p.1) (b_n n p.2) (c_n n (p.2 - p.1))))
      Filter.atTop (nhds L) →
    Graham.TriangleMotion.smoothArcL ε a b c ≤ L

/-! ### 1. Smooth Partial Derivatives, Convexity, Lipschitzness, and Taylor Bounds -/

/-- Derivative of `betaDensity t = 30 t² (1 - t)²`. -/
def betaDensity' (t : ℝ) : ℝ := 60 * t * (1 - t) * (1 - 2 * t)

lemma betaDensity'_continuous : Continuous betaDensity' := by
  unfold betaDensity'; fun_prop

lemma hasDerivAt_betaDensity (t : ℝ) : HasDerivAt betaDensity (betaDensity' t) t := by
  unfold betaDensity betaDensity'
  have h1 : HasDerivAt (fun x : ℝ => 30 * x ^ 2) (30 * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (30 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - t) * (-1)) t := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact ((hasDerivAt_pow 2 (1 - t)).comp t hsub).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

lemma betaDensity_zero : betaDensity 0 = 0 := by unfold betaDensity; norm_num
lemma betaDensity_one : betaDensity 1 = 0 := by unfold betaDensity; norm_num
lemma betaDensity'_zero : betaDensity' 0 = 0 := by unfold betaDensity'; norm_num
lemma betaDensity'_one : betaDensity' 1 = 0 := by unfold betaDensity'; norm_num

lemma abs_betaDensity_le (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |betaDensity t| ≤ 30 := by
  rw [abs_of_nonneg (betaDensity_nonneg t)]
  unfold betaDensity
  have h1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have h2 : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  nlinarith [sq_nonneg t, sq_nonneg (1 - t)]

lemma abs_betaDensity'_le (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |betaDensity' t| ≤ 60 := by
  unfold betaDensity'
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 60)]
  have h1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have h2 : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h3 : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h12 : |t| * |1 - t| ≤ 1 := by nlinarith [abs_nonneg t, abs_nonneg (1 - t)]
  have h123 : |t| * |1 - t| * |1 - 2 * t| ≤ 1 := by
    nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg (1 - t)), abs_nonneg (1 - 2 * t)]
  linarith

/-- Zero-extended `betaDensity` on `ℝ` (globally `C¹` since `betaDensity` and `betaDensity'` vanish at `0, 1`). -/
private def betaDensityExt (t : ℝ) : ℝ := if t ∈ Icc (0 : ℝ) 1 then betaDensity t else 0

/-- Zero-extended `betaDensity'` on `ℝ` (globally continuous since `betaDensity'` vanishes at `0, 1`). -/
private def betaDensity'Ext (t : ℝ) : ℝ := if t ∈ Icc (0 : ℝ) 1 then betaDensity' t else 0

private lemma betaDensity'Ext_continuous : Continuous betaDensity'Ext := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : betaDensity'Ext =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      simp [betaDensity'Ext, not_le.mpr (Set.mem_Iio.mp hx)]
    exact (continuousAt_const).congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro η hη
    have hc := Metric.continuousAt_iff.mp (betaDensity'_continuous.continuousAt (x := (0 : ℝ))) η hη
    obtain ⟨δ, hδ, hball⟩ := hc
    refine ⟨δ, hδ, fun x hx => ?_⟩
    simp only [betaDensity'Ext, betaDensity'_zero, Set.left_mem_Icc.mpr zero_le_one, ↓reduceIte]
    split_ifs
    · simpa [betaDensity'_zero] using hball hx
    · simpa using hη
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · have hev : betaDensity'Ext =ᶠ[𝓝 t] betaDensity' := by
        filter_upwards [Ioo_mem_nhds hgt hlt1] with x hx
        simp [betaDensity'Ext, le_of_lt hx.1, le_of_lt hx.2]
      exact betaDensity'_continuous.continuousAt.congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro η hη
      have hc := Metric.continuousAt_iff.mp (betaDensity'_continuous.continuousAt (x := (1 : ℝ))) η hη
      obtain ⟨δ, hδ, hball⟩ := hc
      refine ⟨δ, hδ, fun x hx => ?_⟩
      simp only [betaDensity'Ext, betaDensity'_one, Set.right_mem_Icc.mpr zero_le_one, ↓reduceIte]
      split_ifs
      · simpa [betaDensity'_one] using hball hx
      · simpa using hη
    · have hev : betaDensity'Ext =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt1] with x hx
        have hx' : ¬ (x ≤ 1) := not_le.mpr (Set.mem_Ioi.mp hx)
        simp [betaDensity'Ext, hx']
      exact (continuousAt_const).congr hev.symm

private lemma hasDerivAt_betaDensityExt (t : ℝ) :
    HasDerivAt betaDensityExt (betaDensity'Ext t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hval : betaDensity'Ext t = 0 := by simp [betaDensity'Ext, not_le.mpr hlt]
    rw [hval]
    have hev : betaDensityExt =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      simp [betaDensityExt, not_le.mpr (Set.mem_Iio.mp hx)]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq hev
  · simp only [betaDensity'Ext, betaDensity'_zero, Set.left_mem_Icc.mpr zero_le_one, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : betaDensityExt 0 = 0 := by
      simp [betaDensityExt, betaDensity_zero]
    have hbound : ∀ h : ℝ,
        ‖h⁻¹ • (betaDensityExt (0 + h) - betaDensityExt 0)‖ ≤ 30 * |h| := by
      intro h
      rw [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hh : h = 0
      · simp [hh]
      by_cases hmem : h ∈ Icc (0 : ℝ) 1
      · simp only [betaDensityExt, hmem, ↓reduceIte, betaDensity]
        have hpos : 0 < h := lt_of_le_of_ne hmem.1 (Ne.symm hh)
        have h1m : (1 - h) ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 30 * h ^ 2 * (1 - h) ^ 2),
          abs_of_pos hpos]
        calc h⁻¹ * (30 * h ^ 2 * (1 - h) ^ 2)
            = 30 * h * (1 - h) ^ 2 := by field_simp [hpos.ne']
          _ ≤ 30 * h * 1 := by nlinarith [hpos]
          _ = 30 * h := by ring
      · simp only [betaDensityExt, hmem, ↓reduceIte, abs_zero, mul_zero]
        positivity
    refine squeeze_zero_norm hbound ?_
    have hlim : Tendsto (fun h : ℝ => 30 * |h|) (𝓝[≠] 0) (𝓝 (30 * |0|)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hlim
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hgt, le_of_lt hlt1⟩
      simp only [betaDensity'Ext, hmem, ↓reduceIte]
      have hev : betaDensityExt =ᶠ[𝓝 t] betaDensity := by
        filter_upwards [Ioo_mem_nhds hgt hlt1] with x hx
        simp [betaDensityExt, le_of_lt hx.1, le_of_lt hx.2]
      exact (hasDerivAt_betaDensity t).congr_of_eventuallyEq hev
    · simp only [betaDensity'Ext, betaDensity'_one, Set.right_mem_Icc.mpr zero_le_one, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h1 : betaDensityExt 1 = 0 := by
        simp [betaDensityExt, betaDensity_one]
      have hbound : ∀ h : ℝ,
          ‖h⁻¹ • (betaDensityExt (1 + h) - betaDensityExt 1)‖ ≤ 30 * |h| := by
        intro h
        rw [h1, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases hh : h = 0
        · simp [hh]
        by_cases hmem : 1 + h ∈ Icc (0 : ℝ) 1
        · simp only [betaDensityExt, hmem, ↓reduceIte, betaDensity]
          have hneg : h < 0 := lt_of_le_of_ne (by linarith [hmem.2]) hh
          have h1p : (1 + h) ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
          have hsub : (1 - (1 + h)) ^ 2 = h ^ 2 := by ring
          rw [hsub, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 30 * (1 + h) ^ 2 * h ^ 2),
            abs_of_neg hneg]
          have hpos : 0 < -h := by linarith
          calc (-h)⁻¹ * (30 * (1 + h) ^ 2 * h ^ 2)
              = 30 * (-h) * (1 + h) ^ 2 := by field_simp [hpos.ne']
            _ ≤ 30 * (-h) * 1 := by nlinarith [hpos]
            _ = 30 * (-h) := by ring
        · simp only [betaDensityExt, hmem, ↓reduceIte, abs_zero, mul_zero]
          positivity
      refine squeeze_zero_norm hbound ?_
      have hlim : Tendsto (fun h : ℝ => 30 * |h|) (𝓝[≠] 0) (𝓝 (30 * |0|)) :=
        (continuous_const.mul continuous_abs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hlim
    · have hval : betaDensity'Ext t = 0 := by simp [betaDensity'Ext, not_le.mpr hgt1]
      rw [hval]
      have hev : betaDensityExt =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt1] with x hx
        simp [betaDensityExt, not_le.mpr (Set.mem_Ioi.mp hx)]
      exact (hasDerivAt_const t 0).congr_of_eventuallyEq hev

/-- Core 1D mollifier differentiation lemma: differentiating `x ↦ ∫₀¹ G((1-ε)x + εs) β(s) ds`
under the integral sign via `u = (1-ε)x + εs` and `betaDensityExt`. -/
lemma hasDerivAt_mollify_beta {G : ℝ → ℝ} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..1, G ((1 - ε) * x + ε * s) * betaDensity s)
      (-((1 - ε) / ε) * ∫ s in (0 : ℝ)..1, G ((1 - ε) * x₀ + ε * s) * betaDensity' s) x₀ := by
  -- Choose fixed outer bounds [A, B] containing [(1-ε)x, (1-ε)x + ε] for x ∈ ball x₀ 1.
  let M : ℝ := |1 - ε| * (|x₀| + 1) + ε + 1
  let A : ℝ := -M
  let B : ℝ := M
  have hAB : A ≤ B := by
    dsimp [A, B, M]
    have : 0 ≤ |1 - ε| * (|x₀| + 1) := by positivity
    linarith
  have hcontain : ∀ x ∈ Metric.ball x₀ 1,
      A ≤ (1 - ε) * x ∧ (1 - ε) * x + ε ≤ B := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hxabs : |x| ≤ |x₀| + 1 := by
      calc |x| = |(x - x₀) + x₀| := by ring_nf
        _ ≤ |x - x₀| + |x₀| := abs_add_le _ _
        _ ≤ 1 + |x₀| := by linarith
        _ = |x₀| + 1 := by ring
    have hmul : |(1 - ε) * x| ≤ |1 - ε| * (|x₀| + 1) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hxabs (abs_nonneg _)
    have hmul' := abs_le.mp hmul
    constructor <;> dsimp [A, B, M] <;> linarith [hmul'.1, hmul'.2]
  -- Helper: rewriting the 0..1 integral as an A..B integral via u = (1-ε)x + εs
  have hrewrite : ∀ x ∈ Metric.ball x₀ 1,
      (∫ s in (0 : ℝ)..1, G ((1 - ε) * x + ε * s) * betaDensity s) =
      ε⁻¹ * ∫ u in A..B, G u * betaDensityExt ((u - (1 - ε) * x) / ε) := by
    intro x hx
    have hABx := hcontain x hx
    have hsubst : (∫ s in (0 : ℝ)..1, G ((1 - ε) * x + ε * s) * betaDensity s) =
        ε⁻¹ * ∫ u in ((1 - ε) * x)..((1 - ε) * x + ε),
          G u * betaDensityExt ((u - (1 - ε) * x) / ε) := by
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun u => G u * betaDensityExt ((u - (1 - ε) * x) / ε))
        (a := (0 : ℝ)) (b := 1) (c := ε) (d := (1 - ε) * x) hε.ne'
      have harg : (fun s : ℝ => G (ε * s + (1 - ε) * x) *
          betaDensityExt ((ε * s + (1 - ε) * x - (1 - ε) * x) / ε)) =
          (fun s : ℝ => G ((1 - ε) * x + ε * s) * betaDensityExt s) := by
        ext s
        have h1 : ε * s + (1 - ε) * x = (1 - ε) * x + ε * s := by ring
        have h2 : (ε * s + (1 - ε) * x - (1 - ε) * x) / ε = s := by
          field_simp [hε.ne']; ring
        rw [h2, h1]
      rw [harg, smul_eq_mul] at hcomp
      have hlo : ε * (0 : ℝ) + (1 - ε) * x = (1 - ε) * x := by ring
      have hhi : ε * (1 : ℝ) + (1 - ε) * x = (1 - ε) * x + ε := by ring
      rw [hlo, hhi] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      simp [betaDensityExt, hs]
    rw [hsubst]
    congr 1
    have hcont : Continuous (fun u => G u * betaDensityExt ((u - (1 - ε) * x) / ε)) := by
      have hcext : Continuous betaDensityExt :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_betaDensityExt t).continuousAt
      fun_prop
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) A ((1 - ε) * x))
      (hcont.intervalIntegrable (μ := volume) ((1 - ε) * x) B)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) ((1 - ε) * x) ((1 - ε) * x + ε))
      (hcont.intervalIntegrable (μ := volume) ((1 - ε) * x + ε) B)
    have hleft : ∫ u in A..((1 - ε) * x), G u * betaDensityExt ((u - (1 - ε) * x) / ε) = 0 := by
      rw [← intervalIntegral.integral_zero (a := A) (b := (1 - ε) * x)]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hABx.1] at hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · simp [betaDensityExt, betaDensity_zero]
      · have hneg : (u - (1 - ε) * x) / ε < 0 := div_neg_of_neg_of_pos (by linarith) hε
        simp [betaDensityExt, not_le.mpr hneg]
    have hright : ∫ u in ((1 - ε) * x + ε)..B, G u * betaDensityExt ((u - (1 - ε) * x) / ε) = 0 := by
      rw [← intervalIntegral.integral_zero (a := (1 - ε) * x + ε) (b := B)]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hABx.2] at hu
      rcases eq_or_lt_of_le hu.1 with rfl | hgt_u
      · have harg1 : ((1 - ε) * x + ε - (1 - ε) * x) / ε = 1 := by field_simp [hε.ne']; ring
        rw [harg1]
        simp [betaDensityExt, betaDensity_one]
      · have hgt : 1 < (u - (1 - ε) * x) / ε := by
          rw [one_lt_div hε]; linarith
        simp [betaDensityExt, not_le.mpr hgt]
    linarith
  -- Same rewrite for the derivative integral at x₀
  have hrewrite' :
      (∫ s in (0 : ℝ)..1, G ((1 - ε) * x₀ + ε * s) * betaDensity' s) =
      ε⁻¹ * ∫ u in A..B, G u * betaDensity'Ext ((u - (1 - ε) * x₀) / ε) := by
    have hABx := hcontain x₀ (Metric.mem_ball_self zero_lt_one)
    have hsubst : (∫ s in (0 : ℝ)..1, G ((1 - ε) * x₀ + ε * s) * betaDensity' s) =
        ε⁻¹ * ∫ u in ((1 - ε) * x₀)..((1 - ε) * x₀ + ε),
          G u * betaDensity'Ext ((u - (1 - ε) * x₀) / ε) := by
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun u => G u * betaDensity'Ext ((u - (1 - ε) * x₀) / ε))
        (a := (0 : ℝ)) (b := 1) (c := ε) (d := (1 - ε) * x₀) hε.ne'
      have harg : (fun s : ℝ => G (ε * s + (1 - ε) * x₀) *
          betaDensity'Ext ((ε * s + (1 - ε) * x₀ - (1 - ε) * x₀) / ε)) =
          (fun s : ℝ => G ((1 - ε) * x₀ + ε * s) * betaDensity'Ext s) := by
        ext s
        have h1 : ε * s + (1 - ε) * x₀ = (1 - ε) * x₀ + ε * s := by ring
        have h2 : (ε * s + (1 - ε) * x₀ - (1 - ε) * x₀) / ε = s := by
          field_simp [hε.ne']; ring
        rw [h2, h1]
      rw [harg, smul_eq_mul] at hcomp
      have hlo : ε * (0 : ℝ) + (1 - ε) * x₀ = (1 - ε) * x₀ := by ring
      have hhi : ε * (1 : ℝ) + (1 - ε) * x₀ = (1 - ε) * x₀ + ε := by ring
      rw [hlo, hhi] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      simp [betaDensity'Ext, hs]
    rw [hsubst]
    congr 1
    have hcont : Continuous (fun u => G u * betaDensity'Ext ((u - (1 - ε) * x₀) / ε)) := by
      have := betaDensity'Ext_continuous; fun_prop
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) A ((1 - ε) * x₀))
      (hcont.intervalIntegrable (μ := volume) ((1 - ε) * x₀) B)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) ((1 - ε) * x₀) ((1 - ε) * x₀ + ε))
      (hcont.intervalIntegrable (μ := volume) ((1 - ε) * x₀ + ε) B)
    have hleft : ∫ u in A..((1 - ε) * x₀), G u * betaDensity'Ext ((u - (1 - ε) * x₀) / ε) = 0 := by
      rw [← intervalIntegral.integral_zero (a := A) (b := (1 - ε) * x₀)]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hABx.1] at hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · simp [betaDensity'Ext, betaDensity'_zero]
      · have hneg : (u - (1 - ε) * x₀) / ε < 0 := div_neg_of_neg_of_pos (by linarith) hε
        simp [betaDensity'Ext, not_le.mpr hneg]
    have hright : ∫ u in ((1 - ε) * x₀ + ε)..B, G u * betaDensity'Ext ((u - (1 - ε) * x₀) / ε) = 0 := by
      rw [← intervalIntegral.integral_zero (a := (1 - ε) * x₀ + ε) (b := B)]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hABx.2] at hu
      rcases eq_or_lt_of_le hu.1 with rfl | hgt_u
      · have harg1 : ((1 - ε) * x₀ + ε - (1 - ε) * x₀) / ε = 1 := by field_simp [hε.ne']; ring
        rw [harg1]
        simp [betaDensity'Ext, betaDensity'_one]
      · have hgt : 1 < (u - (1 - ε) * x₀) / ε := by
          rw [one_lt_div hε]; linarith
        simp [betaDensity'Ext, not_le.mpr hgt]
    linarith
  -- Differentiate the fixed-limits integral ∫ u in A..B, G u * betaDensityExt ((u - (1-ε)x)/ε)
  let F : ℝ → ℝ → ℝ := fun x u => G u * betaDensityExt ((u - (1 - ε) * x) / ε)
  let F' : ℝ → ℝ → ℝ := fun x u =>
    G u * (betaDensity'Ext ((u - (1 - ε) * x) / ε) * (-(1 - ε) / ε))
  have hG_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Set.uIcc A B, |G u| ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_uIcc.image hG).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max 0 K, le_max_left _ _, fun u hu => ?_⟩
    have hmem : G u ∈ Metric.closedBall (0 : ℝ) K := hK ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_right _ _)
  obtain ⟨K, hK0, hK⟩ := hG_bdd
  let bound : ℝ → ℝ := fun _ => K * (60 * (|1 - ε| / ε))
  have hF_deriv : ∀ x ∈ Metric.ball x₀ 1, ∀ u, HasDerivAt (fun t => F t u) (F' x u) x := by
    intro x _ u
    dsimp [F, F']
    have hlin : HasDerivAt (fun t : ℝ => (u - (1 - ε) * t) / ε) (-(1 - ε) / ε) x := by
      have h1 : HasDerivAt (fun t : ℝ => u - (1 - ε) * t) (-(1 - ε)) x := by
        have hm : HasDerivAt (fun t : ℝ => (1 - ε) * t) (1 - ε) x := by
          simpa using (hasDerivAt_id x).const_mul (1 - ε)
        simpa using hm.const_sub u
      simpa using h1.div_const ε
    exact ((hasDerivAt_betaDensityExt ((u - (1 - ε) * x) / ε)).comp x hlin).const_mul (G u)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc A B)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hcext : Continuous betaDensityExt :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_betaDensityExt t).continuousAt
    have hc : Continuous (F x) := by dsimp [F]; fun_prop
    exact hc.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F x₀) volume A B := by
    have hcext : Continuous betaDensityExt :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_betaDensityExt t).continuousAt
    exact (by dsimp [F]; fun_prop : Continuous (F x₀)).intervalIntegrable A B
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.uIoc A B)) := by
    have := betaDensity'Ext_continuous
    exact (by dsimp [F']; fun_prop : Continuous (F' x₀)).aestronglyMeasurable
  have hF'_bound : ∀ᵐ u ∂volume, u ∈ Set.uIoc A B → ∀ x ∈ Metric.ball x₀ 1, ‖F' x u‖ ≤ bound u := by
    refine Filter.Eventually.of_forall fun u hu x _ => ?_
    rw [Real.norm_eq_abs]
    dsimp [F', bound]
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos hε]
    have hu' : u ∈ Set.uIcc A B := Set.Ioc_subset_Icc_self hu
    have hb' : |betaDensity'Ext ((u - (1 - ε) * x) / ε)| ≤ 60 := by
      dsimp [betaDensity'Ext]
      split_ifs with hm
      · exact abs_betaDensity'_le _ hm
      · simp
    have hGu : |G u| ≤ K := hK u hu'
    have h1 : |betaDensity'Ext ((u - (1 - ε) * x) / ε)| * (|1 - ε| / ε) ≤ 60 * (|1 - ε| / ε) :=
      mul_le_mul_of_nonneg_right hb' (by positivity)
    exact mul_le_mul hGu h1 (by positivity) hK0
  have hderiv_AB := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one) hF_meas hF_int hF'_meas hF'_bound
    intervalIntegrable_const (Filter.Eventually.of_forall fun u _ x hx => hF_deriv x hx u)).2
  have hderiv_scaled := hderiv_AB.const_mul ε⁻¹
  have hev_eq : (fun x => ∫ s in (0 : ℝ)..1, G ((1 - ε) * x + ε * s) * betaDensity s) =ᶠ[𝓝 x₀]
      fun x => ε⁻¹ * ∫ u in A..B, F x u := by
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    exact hrewrite x hx
  refine (hderiv_scaled.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  rw [hrewrite']
  have hpull : (∫ u in A..B, F' x₀ u) =
      (-(1 - ε) / ε) * ∫ u in A..B, G u * betaDensity'Ext ((u - (1 - ε) * x₀) / ε) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [F']; ring
  rw [hpull]
  ring

/-! #### Unified weighted mollified integral `weightedArcL` -/

/-- General weighted triple integral against `arcL`. -/
def weightedArcL (w₁ w₂ w₃ : ℝ → ℝ) (ε a b c : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (∫ t in (0 : ℝ)..1,
      (∫ z in (0 : ℝ)..1,
        arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) *
          w₃ z) * w₂ t) * w₁ s

lemma smoothArcL_eq_weightedArcL (ε a b c : ℝ) :
    smoothArcL ε a b c = weightedArcL betaDensity betaDensity betaDensity ε a b c := rfl

lemma weightedArcL_inner_cont {w₃ : ℝ → ℝ} (hw₃ : Continuous w₃) (ε a b c s t : ℝ) :
    Continuous (fun z =>
      arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) * w₃ z) := by
  have hmap : Continuous (fun z : ℝ =>
      (((1 - ε) * a + ε * s), ((1 - ε) * b + ε * t), ((1 - ε) * c + ε * z))) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
  exact (arcL_continuous.comp hmap).mul hw₃

lemma weightedArcL_mid_cont {w₂ w₃ : ℝ → ℝ} (hw₂ : Continuous w₂) (hw₃ : Continuous w₃)
    (ε a b c s : ℝ) :
    Continuous (fun t =>
      (∫ z in (0 : ℝ)..1,
        arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) * w₃ z) *
        w₂ t) := by
  refine Continuous.mul ?_ hw₂
  have hmap : Continuous (fun p : ℝ × ℝ =>
      (((1 - ε) * a + ε * s), ((1 - ε) * b + ε * p.1), ((1 - ε) * c + ε * p.2))) :=
    continuous_const.prodMk
      ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
       (continuous_const.add (continuous_const.mul continuous_snd)))
  have hjoint : Continuous (fun p : ℝ × ℝ =>
      arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * p.1) ((1 - ε) * c + ε * p.2) * w₃ p.2) :=
    (arcL_continuous.comp hmap).mul (hw₃.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1

lemma weightedArcL_outer_arg_cont {w₂ w₃ : ℝ → ℝ} (hw₂ : Continuous w₂) (hw₃ : Continuous w₃)
    (ε b c : ℝ) :
    Continuous (fun u =>
      ∫ t in (0 : ℝ)..1,
        (∫ z in (0 : ℝ)..1,
          arcL u ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) * w₃ z) * w₂ t) := by
  have hmap3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (q.1.1, ((1 - ε) * b + ε * q.1.2), ((1 - ε) * c + ε * q.2))) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_const.add (continuous_const.mul (continuous_snd.comp continuous_fst))).prodMk
       (continuous_const.add (continuous_const.mul continuous_snd)))
  have h3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      arcL q.1.1 ((1 - ε) * b + ε * q.1.2) ((1 - ε) * c + ε * q.2) * w₃ q.2) :=
    (arcL_continuous.comp hmap3).mul (hw₃.comp continuous_snd)
  have hmid : Continuous (fun p : ℝ × ℝ =>
      (∫ z in (0 : ℝ)..1,
        arcL p.1 ((1 - ε) * b + ε * p.2) ((1 - ε) * c + ε * z) * w₃ z) * w₂ p.2) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3 0 1).mul
      (hw₂.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hmid 0 1

/-- Fubini swap for continuous functions on `[0, 1] × [0, 1]`. -/
private lemma intervalIntegral_swap_continuous {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f s t) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, f s t := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hsub : Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  exact MeasureTheory.integral_integral_swap hint

lemma weightedArcL_comm_bc {w₁ w₂ w₃ : ℝ → ℝ}
    (hw₂ : Continuous w₂) (hw₃ : Continuous w₃) (ε a b c : ℝ) :
    weightedArcL w₁ w₂ w₃ ε a b c = weightedArcL w₁ w₃ w₂ ε a c b := by
  unfold weightedArcL
  refine intervalIntegral.integral_congr fun s _ => ?_
  congr 1
  have hpull1 : ∀ t, (∫ z in (0 : ℝ)..1,
      arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) * w₃ z) * w₂ t =
      ∫ z in (0 : ℝ)..1,
        arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) * w₃ z * w₂ t := by
    intro t; rw [intervalIntegral.integral_mul_const]
  have hpull2 : ∀ z, (∫ t in (0 : ℝ)..1,
      arcL ((1 - ε) * a + ε * s) ((1 - ε) * c + ε * z) ((1 - ε) * b + ε * t) * w₂ t) * w₃ z =
      ∫ t in (0 : ℝ)..1,
        arcL ((1 - ε) * a + ε * s) ((1 - ε) * c + ε * z) ((1 - ε) * b + ε * t) * w₂ t * w₃ z := by
    intro z; rw [intervalIntegral.integral_mul_const]
  simp_rw [hpull1, hpull2]
  have hjoint : Continuous (fun p : ℝ × ℝ =>
      arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * p.1) ((1 - ε) * c + ε * p.2) *
        w₃ p.2 * w₂ p.1) := by
    have hmap : Continuous (fun p : ℝ × ℝ =>
        (((1 - ε) * a + ε * s), ((1 - ε) * b + ε * p.1), ((1 - ε) * c + ε * p.2))) :=
      continuous_const.prodMk
        ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
         (continuous_const.add (continuous_const.mul continuous_snd)))
    exact ((arcL_continuous.comp hmap).mul (hw₃.comp continuous_snd)).mul (hw₂.comp continuous_fst)
  rw [intervalIntegral_swap_continuous hjoint]
  refine intervalIntegral.integral_congr fun z _ => ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [arcL_comm_bc]; ring

lemma weightedArcL_comm_ab {w₁ w₂ w₃ : ℝ → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (hw₃ : Continuous w₃) (ε a b c : ℝ) :
    weightedArcL w₁ w₂ w₃ ε a b c = weightedArcL w₂ w₁ w₃ ε b a c := by
  unfold weightedArcL
  let g : ℝ → ℝ → ℝ := fun s t =>
    (∫ z in (0 : ℝ)..1,
      arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) * w₃ z) *
      w₂ t * w₁ s
  have hpull1 : ∀ s,
      (∫ t in (0 : ℝ)..1,
        (∫ z in (0 : ℝ)..1,
          arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) * w₃ z) *
          w₂ t) * w₁ s =
      ∫ t in (0 : ℝ)..1, g s t := fun s => by
    rw [← intervalIntegral.integral_mul_const]
  have hpull2 : ∀ t,
      (∫ s in (0 : ℝ)..1,
        (∫ z in (0 : ℝ)..1,
          arcL ((1 - ε) * b + ε * t) ((1 - ε) * a + ε * s) ((1 - ε) * c + ε * z) * w₃ z) *
          w₁ s) * w₂ t =
      ∫ s in (0 : ℝ)..1, g s t := fun t => by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp [g]
    have heq : (∫ z in (0 : ℝ)..1,
        arcL ((1 - ε) * b + ε * t) ((1 - ε) * a + ε * s) ((1 - ε) * c + ε * z) * w₃ z) =
        ∫ z in (0 : ℝ)..1,
          arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) * w₃ z := by
      refine intervalIntegral.integral_congr fun z _ => ?_
      rw [arcL_comm_ab]
    rw [heq]; ring
  simp_rw [hpull1, hpull2]
  have hjoint : Continuous (fun p : ℝ × ℝ => g p.1 p.2) := by
    dsimp [g]
    have hmap3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        (((1 - ε) * a + ε * q.1.1), ((1 - ε) * b + ε * q.1.2), ((1 - ε) * c + ε * q.2))) :=
      (continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_fst))).prodMk
        ((continuous_const.add (continuous_const.mul (continuous_snd.comp continuous_fst))).prodMk
         (continuous_const.add (continuous_const.mul continuous_snd)))
    have h3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        arcL ((1 - ε) * a + ε * q.1.1) ((1 - ε) * b + ε * q.1.2) ((1 - ε) * c + ε * q.2) *
          w₃ q.2) :=
      (arcL_continuous.comp hmap3).mul (hw₃.comp continuous_snd)
    exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3 0 1).mul
      (hw₂.comp continuous_snd)).mul (hw₁.comp continuous_fst)
  exact intervalIntegral_swap_continuous hjoint

lemma weightedArcL_comm_ac {w₁ w₂ w₃ : ℝ → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (hw₃ : Continuous w₃) (ε a b c : ℝ) :
    weightedArcL w₁ w₂ w₃ ε a b c = weightedArcL w₃ w₂ w₁ ε c b a := by
  rw [weightedArcL_comm_ab hw₁ hw₂ hw₃, weightedArcL_comm_bc hw₁ hw₃,
    weightedArcL_comm_ab hw₂ hw₃ hw₁]

lemma smoothArcL_comm_ab (ε a b c : ℝ) : smoothArcL ε a b c = smoothArcL ε b a c :=
  weightedArcL_comm_ab betaDensity_continuous betaDensity_continuous betaDensity_continuous ε a b c

lemma smoothArcL_comm_bc (ε a b c : ℝ) : smoothArcL ε a b c = smoothArcL ε a c b :=
  weightedArcL_comm_bc betaDensity_continuous betaDensity_continuous ε a b c

lemma smoothArcL_comm_ac (ε a b c : ℝ) : smoothArcL ε a b c = smoothArcL ε c b a :=
  weightedArcL_comm_ac betaDensity_continuous betaDensity_continuous betaDensity_continuous ε a b c

/-- `smoothArcL ε` is separately convex in the first variable on `[0, 1]`. -/
theorem smoothArcL_convex_first {ε b c : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a => smoothArcL ε a b c) := by
  have heq : (fun a => smoothArcL ε a b c) = fun a => smoothArcL ε c b a := by
    ext a; exact smoothArcL_comm_ac ε a b c
  rw [heq]
  exact smoothArcL_convex_third hε hc hb

/-- `smoothArcL ε` is separately convex in the second variable on `[0, 1]`. -/
theorem smoothArcL_convex_second {ε a c : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun b => smoothArcL ε a b c) := by
  have heq : (fun b => smoothArcL ε a b c) = fun b => smoothArcL ε a c b := by
    ext b; exact smoothArcL_comm_bc ε a b c
  rw [heq]
  exact smoothArcL_convex_third hε ha hc

/-- `arcL ≤ 1` on `[0, 1]³`. -/
lemma arcL_le_one {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    arcL a b c ≤ 1 := by
  unfold arcL
  dsimp only
  set s := max 0 ((a + b + c - 1) / 2)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : s ≤ 1 := max_le zero_le_one (by linarith [ha.2, hb.2, hc.2])
  have hsq : s ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (max 0 (s - a)), sq_nonneg (max 0 (s - b)), sq_nonneg (max 0 (s - c))]

/-- `smoothArcL ε ≤ 1` on `[0, 1]³` for `ε ∈ [0, 1]`. -/
lemma smoothArcL_le_one {ε a b c : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    smoothArcL ε a b c ≤ 1 := by
  have hmem (x u : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      (1 - ε) * x + ε * u ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hε.1, hε.2, hx.1, hu.1], by nlinarith [hε.1, hε.2, hx.2, hu.2]⟩
  have h1 : (1 : ℝ) = ∫ s in (0 : ℝ)..1,
      (∫ t in (0 : ℝ)..1,
        (∫ z in (0 : ℝ)..1, (1 : ℝ) * betaDensity z) * betaDensity t) * betaDensity s := by
    simp_rw [intervalIntegral.integral_const_mul, integral_betaDensity, mul_one]
  rw [h1]; unfold smoothArcL
  refine intervalIntegral.integral_mono_on zero_le_one
    ((((weightedArcL_outer_arg_cont betaDensity_continuous betaDensity_continuous ε b c).comp
      (continuous_const.add (continuous_const.mul continuous_id))).mul betaDensity_continuous).intervalIntegrable 0 1)
    (by simp_rw [intervalIntegral.integral_const_mul, integral_betaDensity, mul_one]
        exact (continuous_const.mul betaDensity_continuous).intervalIntegrable 0 1) fun s hs => ?_
  refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg s)
  refine intervalIntegral.integral_mono_on zero_le_one
    ((weightedArcL_mid_cont betaDensity_continuous betaDensity_continuous ε a b c s).intervalIntegrable 0 1)
    (by simp_rw [intervalIntegral.integral_const_mul, integral_betaDensity, mul_one]
        exact (continuous_const.mul betaDensity_continuous).intervalIntegrable 0 1) fun t ht => ?_
  refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg t)
  refine intervalIntegral.integral_mono_on zero_le_one
    ((weightedArcL_inner_cont betaDensity_continuous ε a b c s t).intervalIntegrable 0 1)
    ((continuous_const.mul betaDensity_continuous).intervalIntegrable 0 1) fun z hz => ?_
  refine mul_le_mul_of_nonneg_right ?_ (betaDensity_nonneg z)
  exact arcL_le_one (hmem a s ha hs) (hmem b t hb ht) (hmem c z hc hz)

/-- Uniform bound on `|weightedArcL w₁ w₂ w₃ ε a b c|` for `(a, b, c) ∈ [0, 1]³`. -/
lemma abs_weightedArcL_le {w₁ w₂ w₃ : ℝ → ℝ} {C₁ C₂ C₃ : ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (hw₃ : Continuous w₃)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hb₁ : ∀ s ∈ Icc (0 : ℝ) 1, |w₁ s| ≤ C₁)
    (hb₂ : ∀ t ∈ Icc (0 : ℝ) 1, |w₂ t| ≤ C₂)
    (hb₃ : ∀ z ∈ Icc (0 : ℝ) 1, |w₃ z| ≤ C₃)
    {ε a b c : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    |weightedArcL w₁ w₂ w₃ ε a b c| ≤ C₁ * C₂ * C₃ := by
  have hmem (x u : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      (1 - ε) * x + ε * u ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hε.1, hε.2, hx.1, hu.1], by nlinarith [hε.1, hε.2, hx.2, hu.2]⟩
  unfold weightedArcL
  calc |∫ s in (0 : ℝ)..1,
          (∫ t in (0 : ℝ)..1,
            (∫ z in (0 : ℝ)..1,
              arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) *
                w₃ z) * w₂ t) * w₁ s|
      ≤ ∫ s in (0 : ℝ)..1,
          |(∫ t in (0 : ℝ)..1,
            (∫ z in (0 : ℝ)..1,
              arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) *
                w₃ z) * w₂ t) * w₁ s| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _s in (0 : ℝ)..1, C₁ * C₂ * C₃ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((((weightedArcL_outer_arg_cont hw₂ hw₃ ε b c).comp
            (continuous_const.add (continuous_const.mul continuous_id))).mul hw₁).abs.intervalIntegrable 0 1)
          intervalIntegrable_const fun s hs => ?_
        rw [abs_mul]
        have hmid : |∫ t in (0 : ℝ)..1,
            (∫ z in (0 : ℝ)..1,
              arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) *
                w₃ z) * w₂ t| ≤ C₂ * C₃ := by
          calc _ ≤ ∫ t in (0 : ℝ)..1,
                |(∫ z in (0 : ℝ)..1,
                  arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) *
                    w₃ z) * w₂ t| :=
              intervalIntegral.abs_integral_le_integral_abs zero_le_one
            _ ≤ ∫ _t in (0 : ℝ)..1, C₂ * C₃ := by
                refine intervalIntegral.integral_mono_on zero_le_one
                  ((weightedArcL_mid_cont hw₂ hw₃ ε a b c s).abs.intervalIntegrable 0 1)
                  intervalIntegrable_const fun t ht => ?_
                rw [abs_mul]
                have hinn : |∫ z in (0 : ℝ)..1,
                    arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) *
                      w₃ z| ≤ C₃ := by
                  calc _ ≤ ∫ z in (0 : ℝ)..1,
                        |arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * z) *
                          w₃ z| :=
                      intervalIntegral.abs_integral_le_integral_abs zero_le_one
                    _ ≤ ∫ _z in (0 : ℝ)..1, C₃ := by
                        refine intervalIntegral.integral_mono_on zero_le_one
                          ((weightedArcL_inner_cont hw₃ ε a b c s t).abs.intervalIntegrable 0 1)
                          intervalIntegrable_const fun z hz => ?_
                        rw [abs_mul]
                        have haL0 := arcL_nonneg (hmem a s ha hs) (hmem b t hb ht) (hmem c z hc hz)
                        have haL1 := arcL_le_one (hmem a s ha hs) (hmem b t hb ht) (hmem c z hc hz)
                        rw [abs_of_nonneg haL0]
                        calc arcL _ _ _ * |w₃ z| ≤ 1 * C₃ :=
                              mul_le_mul haL1 (hb₃ z hz) (abs_nonneg _) zero_le_one
                          _ = C₃ := one_mul _
                    _ = C₃ := by simp
                calc _ ≤ C₃ * C₂ := mul_le_mul hinn (hb₂ t ht) (abs_nonneg _) hC₃
                  _ = C₂ * C₃ := mul_comm _ _
            _ = C₂ * C₃ := by simp
        calc _ ≤ (C₂ * C₃) * C₁ := mul_le_mul hmid (hb₁ s hs) (abs_nonneg _) (mul_nonneg hC₂ hC₃)
          _ = C₁ * C₂ * C₃ := by ring
    _ = C₁ * C₂ * C₃ := by simp

/-- Global Lipschitz bound for `weightedArcL w₁ w₂ w₃ ε` on `[0, 1]³`. -/
lemma weightedArcL_lipschitz {w₁ w₂ w₃ : ℝ → ℝ} {C₁ C₂ C₃ : ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (hw₃ : Continuous w₃)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hb₁ : ∀ s ∈ Icc (0 : ℝ) 1, |w₁ s| ≤ C₁)
    (hb₂ : ∀ t ∈ Icc (0 : ℝ) 1, |w₂ t| ≤ C₂)
    (hb₃ : ∀ z ∈ Icc (0 : ℝ) 1, |w₃ z| ≤ C₃)
    {ε a b c a' b' c' : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) :
    |weightedArcL w₁ w₂ w₃ ε a' b' c' - weightedArcL w₁ w₂ w₃ ε a b c| ≤
      6 * (1 - ε) * C₁ * C₂ * C₃ * (|a' - a| + |b' - b| + |c' - c|) := by
  have hmem (x u : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      (1 - ε) * x + ε * u ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hε.1, hε.2, hx.1, hu.1], by nlinarith [hε.1, hε.2, hx.2, hu.2]⟩
  set D := 6 * (1 - ε) * (|a' - a| + |b' - b| + |c' - c|)
  have hD0 : 0 ≤ D := by
    have h1 : 0 ≤ 1 - ε := by linarith [hε.2]
    have h2 : 0 ≤ |a' - a| + |b' - b| + |c' - c| := by positivity
    positivity
  have hcont_out (x y z : ℝ) : Continuous (fun s =>
      (∫ t in (0 : ℝ)..1,
        (∫ u in (0 : ℝ)..1,
          arcL ((1 - ε) * x + ε * s) ((1 - ε) * y + ε * t) ((1 - ε) * z + ε * u) * w₃ u) *
          w₂ t) * w₁ s) :=
    ((weightedArcL_outer_arg_cont hw₂ hw₃ ε y z).comp
      (continuous_const.add (continuous_const.mul continuous_id))).mul hw₁
  unfold weightedArcL
  rw [← intervalIntegral.integral_sub
    ((hcont_out a' b' c').intervalIntegrable 0 1)
    ((hcont_out a b c).intervalIntegrable 0 1)]
  calc |∫ s in (0 : ℝ)..1, _|
      ≤ ∫ s in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _s in (0 : ℝ)..1, D * C₁ * C₂ * C₃ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (((hcont_out a' b' c').sub (hcont_out a b c)).abs.intervalIntegrable 0 1)
          intervalIntegrable_const fun s hs => ?_
        have hsub1 : ∀ A B : ℝ, A * w₁ s - B * w₁ s = (A - B) * w₁ s := fun _ _ => by ring
        rw [hsub1, abs_mul]
        have hmid : |(∫ t in (0 : ℝ)..1,
            (∫ u in (0 : ℝ)..1,
              arcL ((1 - ε) * a' + ε * s) ((1 - ε) * b' + ε * t) ((1 - ε) * c' + ε * u) * w₃ u) *
              w₂ t) -
          (∫ t in (0 : ℝ)..1,
            (∫ u in (0 : ℝ)..1,
              arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * u) * w₃ u) *
              w₂ t)| ≤ D * C₂ * C₃ := by
          rw [← intervalIntegral.integral_sub
            ((weightedArcL_mid_cont hw₂ hw₃ ε a' b' c' s).intervalIntegrable 0 1)
            ((weightedArcL_mid_cont hw₂ hw₃ ε a b c s).intervalIntegrable 0 1)]
          calc |∫ t in (0 : ℝ)..1, _|
              ≤ ∫ t in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
            _ ≤ ∫ _t in (0 : ℝ)..1, D * C₂ * C₃ := by
                refine intervalIntegral.integral_mono_on zero_le_one
                  (((weightedArcL_mid_cont hw₂ hw₃ ε a' b' c' s).sub
                    (weightedArcL_mid_cont hw₂ hw₃ ε a b c s)).abs.intervalIntegrable 0 1)
                  intervalIntegrable_const fun t ht => ?_
                have hsub2 : ∀ A B : ℝ, A * w₂ t - B * w₂ t = (A - B) * w₂ t := fun _ _ => by ring
                rw [hsub2, abs_mul]
                have hinn : |(∫ u in (0 : ℝ)..1,
                    arcL ((1 - ε) * a' + ε * s) ((1 - ε) * b' + ε * t) ((1 - ε) * c' + ε * u) *
                      w₃ u) -
                  (∫ u in (0 : ℝ)..1,
                    arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t) ((1 - ε) * c + ε * u) *
                      w₃ u)| ≤ D * C₃ := by
                  rw [← intervalIntegral.integral_sub
                    ((weightedArcL_inner_cont hw₃ ε a' b' c' s t).intervalIntegrable 0 1)
                    ((weightedArcL_inner_cont hw₃ ε a b c s t).intervalIntegrable 0 1)]
                  calc |∫ u in (0 : ℝ)..1, _|
                      ≤ ∫ u in (0 : ℝ)..1, |_| :=
                        intervalIntegral.abs_integral_le_integral_abs zero_le_one
                    _ ≤ ∫ _u in (0 : ℝ)..1, D * C₃ := by
                        refine intervalIntegral.integral_mono_on zero_le_one
                          (((weightedArcL_inner_cont hw₃ ε a' b' c' s t).sub
                            (weightedArcL_inner_cont hw₃ ε a b c s t)).abs.intervalIntegrable 0 1)
                          intervalIntegrable_const fun u hu => ?_
                        have hsub3 : ∀ A B : ℝ, A * w₃ u - B * w₃ u = (A - B) * w₃ u :=
                          fun _ _ => by ring
                        rw [hsub3, abs_mul]
                        have hlip := arcL_lipschitz
                          (hmem a s ha hs) (hmem b t hb ht) (hmem c u hc hu)
                          (hmem a' s ha' hs) (hmem b' t hb' ht) (hmem c' u hc' hu)
                        have hdiff (x x' v : ℝ) :
                            |((1 - ε) * x' + ε * v) - ((1 - ε) * x + ε * v)| =
                              (1 - ε) * |x' - x| := by
                          rw [show (1 - ε) * x' + ε * v - ((1 - ε) * x + ε * v) =
                            (1 - ε) * (x' - x) by ring, abs_mul, abs_of_nonneg (by linarith [hε.2])]
                        rw [hdiff a a' s, hdiff b b' t, hdiff c c' u] at hlip
                        have hlip' : |arcL ((1 - ε) * a' + ε * s) ((1 - ε) * b' + ε * t)
                            ((1 - ε) * c' + ε * u) -
                            arcL ((1 - ε) * a + ε * s) ((1 - ε) * b + ε * t)
                            ((1 - ε) * c + ε * u)| ≤ D := by
                          dsimp [D]; linarith
                        exact mul_le_mul hlip' (hb₃ u hu) (abs_nonneg _) hD0
                    _ = D * C₃ := by simp
                calc _ ≤ (D * C₃) * C₂ := mul_le_mul hinn (hb₂ t ht) (abs_nonneg _) (mul_nonneg hD0 hC₃)
                  _ = D * C₂ * C₃ := by ring
            _ = D * C₂ * C₃ := by simp
        calc _ ≤ (D * C₂ * C₃) * C₁ :=
              mul_le_mul hmid (hb₁ s hs) (abs_nonneg _) (by positivity)
          _ = D * C₁ * C₂ * C₃ := by ring
    _ = D * C₁ * C₂ * C₃ := by simp
    _ = 6 * (1 - ε) * C₁ * C₂ * C₃ * (|a' - a| + |b' - b| + |c' - c|) := by dsimp [D]; ring

/-- Differentiating `weightedArcL betaDensity w₂ w₃` in the first variable. -/
lemma hasDerivAt_weightedArcL_1 {w₂ w₃ : ℝ → ℝ} (hw₂ : Continuous w₂) (hw₃ : Continuous w₃)
    {ε : ℝ} (hε : 0 < ε) (a b c : ℝ) :
    HasDerivAt (fun x => weightedArcL betaDensity w₂ w₃ ε x b c)
      (-((1 - ε) / ε) * weightedArcL betaDensity' w₂ w₃ ε a b c) a :=
  hasDerivAt_mollify_beta (weightedArcL_outer_arg_cont hw₂ hw₃ ε b c) hε a

/-- Explicit first partial derivatives of `smoothArcL`. -/
def d1SmoothArcL (ε a b c : ℝ) : ℝ :=
  -((1 - ε) / ε) * weightedArcL betaDensity' betaDensity betaDensity ε a b c

def d2SmoothArcL (ε a b c : ℝ) : ℝ :=
  -((1 - ε) / ε) * weightedArcL betaDensity betaDensity' betaDensity ε a b c

def d3SmoothArcL (ε a b c : ℝ) : ℝ :=
  -((1 - ε) / ε) * weightedArcL betaDensity betaDensity betaDensity' ε a b c

/-- Explicit mixed second partial derivatives of `smoothArcL`. -/
def d12SmoothArcL (ε a b c : ℝ) : ℝ :=
  ((1 - ε) / ε) ^ 2 * weightedArcL betaDensity' betaDensity' betaDensity ε a b c

def d13SmoothArcL (ε a b c : ℝ) : ℝ :=
  ((1 - ε) / ε) ^ 2 * weightedArcL betaDensity' betaDensity betaDensity' ε a b c

def d23SmoothArcL (ε a b c : ℝ) : ℝ :=
  ((1 - ε) / ε) ^ 2 * weightedArcL betaDensity betaDensity' betaDensity' ε a b c

theorem hasDerivAt_smoothArcL_1 {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => smoothArcL ε x b c) (d1SmoothArcL ε a b c) a :=
  hasDerivAt_weightedArcL_1 betaDensity_continuous betaDensity_continuous hε.1 a b c

theorem hasDerivAt_smoothArcL_2 {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => smoothArcL ε a x c) (d2SmoothArcL ε a b c) b := by
  have heq : (fun x => smoothArcL ε a x c) =
      fun x => weightedArcL betaDensity betaDensity betaDensity ε x a c := by
    ext x; exact smoothArcL_comm_ab ε a x c
  rw [heq]
  have hd := hasDerivAt_weightedArcL_1 betaDensity_continuous betaDensity_continuous hε.1 b a c
  refine hd.congr_deriv ?_
  unfold d2SmoothArcL
  rw [weightedArcL_comm_ab betaDensity'_continuous betaDensity_continuous betaDensity_continuous]

theorem hasDerivAt_smoothArcL_3 {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => smoothArcL ε a b x) (d3SmoothArcL ε a b c) c := by
  have heq : (fun x => smoothArcL ε a b x) =
      fun x => weightedArcL betaDensity betaDensity betaDensity ε x b a := by
    ext x; exact smoothArcL_comm_ac ε a b x
  rw [heq]
  have hd := hasDerivAt_weightedArcL_1 betaDensity_continuous betaDensity_continuous hε.1 c b a
  refine hd.congr_deriv ?_
  unfold d3SmoothArcL
  rw [weightedArcL_comm_ac betaDensity'_continuous betaDensity_continuous betaDensity_continuous]

theorem hasDerivAt_d1SmoothArcL_2 {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => d1SmoothArcL ε a x c) (d12SmoothArcL ε a b c) b := by
  have heq : (fun x => d1SmoothArcL ε a x c) =
      fun x => -((1 - ε) / ε) * weightedArcL betaDensity betaDensity' betaDensity ε x a c := by
    ext x
    unfold d1SmoothArcL
    rw [weightedArcL_comm_ab betaDensity'_continuous betaDensity_continuous betaDensity_continuous]
  rw [heq]
  have hd := (hasDerivAt_weightedArcL_1 betaDensity'_continuous betaDensity_continuous hε.1 b a c).const_mul
    (-((1 - ε) / ε))
  refine hd.congr_deriv ?_
  unfold d12SmoothArcL
  rw [weightedArcL_comm_ab betaDensity'_continuous betaDensity'_continuous betaDensity_continuous]
  ring

theorem hasDerivAt_d1SmoothArcL_3 {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => d1SmoothArcL ε a b x) (d13SmoothArcL ε a b c) c := by
  have heq : (fun x => d1SmoothArcL ε a b x) =
      fun x => -((1 - ε) / ε) * weightedArcL betaDensity betaDensity betaDensity' ε x b a := by
    ext x
    unfold d1SmoothArcL
    rw [weightedArcL_comm_ac betaDensity'_continuous betaDensity_continuous betaDensity_continuous]
  rw [heq]
  have hd := (hasDerivAt_weightedArcL_1 betaDensity_continuous betaDensity'_continuous hε.1 c b a).const_mul
    (-((1 - ε) / ε))
  refine hd.congr_deriv ?_
  unfold d13SmoothArcL
  rw [weightedArcL_comm_ac betaDensity'_continuous betaDensity_continuous betaDensity'_continuous]
  ring

theorem hasDerivAt_d2SmoothArcL_3 {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    HasDerivAt (fun x => d2SmoothArcL ε a b x) (d23SmoothArcL ε a b c) c := by
  have heq : (fun x => d2SmoothArcL ε a b x) =
      fun x => -((1 - ε) / ε) * weightedArcL betaDensity betaDensity' betaDensity ε x b a := by
    ext x
    unfold d2SmoothArcL
    rw [weightedArcL_comm_ac betaDensity_continuous betaDensity'_continuous betaDensity_continuous]
  rw [heq]
  have hd := (hasDerivAt_weightedArcL_1 betaDensity'_continuous betaDensity_continuous hε.1 c b a).const_mul
    (-((1 - ε) / ε))
  refine hd.congr_deriv ?_
  unfold d23SmoothArcL
  rw [weightedArcL_comm_ac betaDensity'_continuous betaDensity'_continuous betaDensity_continuous]
  ring

/-! #### Explicit bounds and Lipschitz constants on `[0, 1]³` -/

theorem d1SmoothArcL_bound {ε a b c : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    |d1SmoothArcL ε a b c| ≤ 54000 * ((1 - ε) / ε) := by
  unfold d1SmoothArcL
  rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by linarith [hε.2]) (le_of_lt hε.1))]
  have hw := abs_weightedArcL_le betaDensity'_continuous betaDensity_continuous betaDensity_continuous
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num : (0 : ℝ) ≤ 30)
    abs_betaDensity'_le abs_betaDensity_le abs_betaDensity_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc
  nlinarith [div_nonneg (by linarith [hε.2] : 0 ≤ 1 - ε) (le_of_lt hε.1)]

theorem d2SmoothArcL_bound {ε a b c : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    |d2SmoothArcL ε a b c| ≤ 54000 * ((1 - ε) / ε) := by
  unfold d2SmoothArcL
  rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by linarith [hε.2]) (le_of_lt hε.1))]
  have hw := abs_weightedArcL_le betaDensity_continuous betaDensity'_continuous betaDensity_continuous
    (by norm_num : (0 : ℝ) ≤ 60) (by norm_num : (0 : ℝ) ≤ 30)
    abs_betaDensity_le abs_betaDensity'_le abs_betaDensity_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc
  nlinarith [div_nonneg (by linarith [hε.2] : 0 ≤ 1 - ε) (le_of_lt hε.1)]

theorem d3SmoothArcL_bound {ε a b c : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    |d3SmoothArcL ε a b c| ≤ 54000 * ((1 - ε) / ε) := by
  unfold d3SmoothArcL
  rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by linarith [hε.2]) (le_of_lt hε.1))]
  have hw := abs_weightedArcL_le betaDensity_continuous betaDensity_continuous betaDensity'_continuous
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num : (0 : ℝ) ≤ 60)
    abs_betaDensity_le abs_betaDensity_le abs_betaDensity'_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc
  nlinarith [div_nonneg (by linarith [hε.2] : 0 ≤ 1 - ε) (le_of_lt hε.1)]

theorem d12SmoothArcL_bound {ε a b c : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    |d12SmoothArcL ε a b c| ≤ 108000 * ((1 - ε) / ε) ^ 2 := by
  unfold d12SmoothArcL
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hw := abs_weightedArcL_le betaDensity'_continuous betaDensity'_continuous betaDensity_continuous
    (by norm_num : (0 : ℝ) ≤ 60) (by norm_num : (0 : ℝ) ≤ 30)
    abs_betaDensity'_le abs_betaDensity'_le abs_betaDensity_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc
  nlinarith [sq_nonneg ((1 - ε) / ε)]

theorem d13SmoothArcL_bound {ε a b c : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    |d13SmoothArcL ε a b c| ≤ 108000 * ((1 - ε) / ε) ^ 2 := by
  unfold d13SmoothArcL
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hw := abs_weightedArcL_le betaDensity'_continuous betaDensity_continuous betaDensity'_continuous
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num : (0 : ℝ) ≤ 60)
    abs_betaDensity'_le abs_betaDensity_le abs_betaDensity'_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc
  nlinarith [sq_nonneg ((1 - ε) / ε)]

theorem d23SmoothArcL_bound {ε a b c : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    |d23SmoothArcL ε a b c| ≤ 108000 * ((1 - ε) / ε) ^ 2 := by
  unfold d23SmoothArcL
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hw := abs_weightedArcL_le betaDensity_continuous betaDensity'_continuous betaDensity'_continuous
    (by norm_num : (0 : ℝ) ≤ 60) (by norm_num : (0 : ℝ) ≤ 60)
    abs_betaDensity_le abs_betaDensity'_le abs_betaDensity'_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc
  nlinarith [sq_nonneg ((1 - ε) / ε)]

/-- Explicit Lipschitz constant `L₁(ε)` for `d1SmoothArcL, d2SmoothArcL, d3SmoothArcL` on `[0, 1]³`. -/
def lipConst1 (ε : ℝ) : ℝ := 324000 * (1 - ε) * ((1 - ε) / ε)

/-- Explicit Lipschitz constant `L₂(ε)` for `d12SmoothArcL, d13SmoothArcL, d23SmoothArcL` on `[0, 1]³`. -/
def lipConst2 (ε : ℝ) : ℝ := 648000 * (1 - ε) * ((1 - ε) / ε) ^ 2

theorem d1SmoothArcL_lipschitz {ε a b c a' b' c' : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) :
    |d1SmoothArcL ε a' b' c' - d1SmoothArcL ε a b c| ≤
      lipConst1 ε * (|a' - a| + |b' - b| + |c' - c|) := by
  unfold d1SmoothArcL lipConst1
  rw [← mul_sub, abs_mul, abs_neg,
    abs_of_nonneg (div_nonneg (by linarith [hε.2]) (le_of_lt hε.1))]
  have hlip := weightedArcL_lipschitz betaDensity'_continuous betaDensity_continuous betaDensity_continuous
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num : (0 : ℝ) ≤ 30)
    abs_betaDensity'_le abs_betaDensity_le abs_betaDensity_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc ha' hb' hc'
  have hnn : 0 ≤ (1 - ε) / ε := div_nonneg (by linarith [hε.2]) (le_of_lt hε.1)
  calc _ ≤ ((1 - ε) / ε) * (6 * (1 - ε) * 60 * 30 * 30 * (|a' - a| + |b' - b| + |c' - c|)) :=
        mul_le_mul_of_nonneg_left hlip hnn
    _ = 324000 * (1 - ε) * ((1 - ε) / ε) * (|a' - a| + |b' - b| + |c' - c|) := by ring

theorem d2SmoothArcL_lipschitz {ε a b c a' b' c' : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) :
    |d2SmoothArcL ε a' b' c' - d2SmoothArcL ε a b c| ≤
      lipConst1 ε * (|a' - a| + |b' - b| + |c' - c|) := by
  unfold d2SmoothArcL lipConst1
  rw [← mul_sub, abs_mul, abs_neg,
    abs_of_nonneg (div_nonneg (by linarith [hε.2]) (le_of_lt hε.1))]
  have hlip := weightedArcL_lipschitz betaDensity_continuous betaDensity'_continuous betaDensity_continuous
    (by norm_num : (0 : ℝ) ≤ 60) (by norm_num : (0 : ℝ) ≤ 30)
    abs_betaDensity_le abs_betaDensity'_le abs_betaDensity_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc ha' hb' hc'
  have hnn : 0 ≤ (1 - ε) / ε := div_nonneg (by linarith [hε.2]) (le_of_lt hε.1)
  calc _ ≤ ((1 - ε) / ε) * (6 * (1 - ε) * 30 * 60 * 30 * (|a' - a| + |b' - b| + |c' - c|)) :=
        mul_le_mul_of_nonneg_left hlip hnn
    _ = 324000 * (1 - ε) * ((1 - ε) / ε) * (|a' - a| + |b' - b| + |c' - c|) := by ring

theorem d3SmoothArcL_lipschitz {ε a b c a' b' c' : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) :
    |d3SmoothArcL ε a' b' c' - d3SmoothArcL ε a b c| ≤
      lipConst1 ε * (|a' - a| + |b' - b| + |c' - c|) := by
  unfold d3SmoothArcL lipConst1
  rw [← mul_sub, abs_mul, abs_neg,
    abs_of_nonneg (div_nonneg (by linarith [hε.2]) (le_of_lt hε.1))]
  have hlip := weightedArcL_lipschitz betaDensity_continuous betaDensity_continuous betaDensity'_continuous
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num : (0 : ℝ) ≤ 60)
    abs_betaDensity_le abs_betaDensity_le abs_betaDensity'_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc ha' hb' hc'
  have hnn : 0 ≤ (1 - ε) / ε := div_nonneg (by linarith [hε.2]) (le_of_lt hε.1)
  calc _ ≤ ((1 - ε) / ε) * (6 * (1 - ε) * 30 * 30 * 60 * (|a' - a| + |b' - b| + |c' - c|)) :=
        mul_le_mul_of_nonneg_left hlip hnn
    _ = 324000 * (1 - ε) * ((1 - ε) / ε) * (|a' - a| + |b' - b| + |c' - c|) := by ring

theorem d12SmoothArcL_lipschitz {ε a b c a' b' c' : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) :
    |d12SmoothArcL ε a' b' c' - d12SmoothArcL ε a b c| ≤
      lipConst2 ε * (|a' - a| + |b' - b| + |c' - c|) := by
  unfold d12SmoothArcL lipConst2
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hlip := weightedArcL_lipschitz betaDensity'_continuous betaDensity'_continuous betaDensity_continuous
    (by norm_num : (0 : ℝ) ≤ 60) (by norm_num : (0 : ℝ) ≤ 30)
    abs_betaDensity'_le abs_betaDensity'_le abs_betaDensity_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc ha' hb' hc'
  calc _ ≤ ((1 - ε) / ε) ^ 2 * (6 * (1 - ε) * 60 * 60 * 30 * (|a' - a| + |b' - b| + |c' - c|)) :=
        mul_le_mul_of_nonneg_left hlip (sq_nonneg _)
    _ = 648000 * (1 - ε) * ((1 - ε) / ε) ^ 2 * (|a' - a| + |b' - b| + |c' - c|) := by ring

theorem d13SmoothArcL_lipschitz {ε a b c a' b' c' : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) :
    |d13SmoothArcL ε a' b' c' - d13SmoothArcL ε a b c| ≤
      lipConst2 ε * (|a' - a| + |b' - b| + |c' - c|) := by
  unfold d13SmoothArcL lipConst2
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hlip := weightedArcL_lipschitz betaDensity'_continuous betaDensity_continuous betaDensity'_continuous
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num : (0 : ℝ) ≤ 60)
    abs_betaDensity'_le abs_betaDensity_le abs_betaDensity'_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc ha' hb' hc'
  calc _ ≤ ((1 - ε) / ε) ^ 2 * (6 * (1 - ε) * 60 * 30 * 60 * (|a' - a| + |b' - b| + |c' - c|)) :=
        mul_le_mul_of_nonneg_left hlip (sq_nonneg _)
    _ = 648000 * (1 - ε) * ((1 - ε) / ε) ^ 2 * (|a' - a| + |b' - b| + |c' - c|) := by ring

theorem d23SmoothArcL_lipschitz {ε a b c a' b' c' : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) :
    |d23SmoothArcL ε a' b' c' - d23SmoothArcL ε a b c| ≤
      lipConst2 ε * (|a' - a| + |b' - b| + |c' - c|) := by
  unfold d23SmoothArcL lipConst2
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hlip := weightedArcL_lipschitz betaDensity_continuous betaDensity'_continuous betaDensity'_continuous
    (by norm_num : (0 : ℝ) ≤ 60) (by norm_num : (0 : ℝ) ≤ 60)
    abs_betaDensity_le abs_betaDensity'_le abs_betaDensity'_le
    ⟨le_of_lt hε.1, le_of_lt hε.2⟩ ha hb hc ha' hb' hc'
  calc _ ≤ ((1 - ε) / ε) ^ 2 * (6 * (1 - ε) * 30 * 60 * 60 * (|a' - a| + |b' - b| + |c' - c|)) :=
        mul_le_mul_of_nonneg_left hlip (sq_nonneg _)
    _ = 648000 * (1 - ε) * ((1 - ε) / ε) ^ 2 * (|a' - a| + |b' - b| + |c' - c|) := by ring

/-! #### Continuity of `weightedArcL` and `smoothArcL` -/

lemma weightedArcL_continuous {w₁ w₂ w₃ : ℝ → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (hw₃ : Continuous w₃) (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => weightedArcL w₁ w₂ w₃ ε p.1 p.2.1 p.2.2) := by
  unfold weightedArcL
  have hmap4 : Continuous (fun q : (((ℝ × ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
      (((1 - ε) * q.1.1.1.1 + ε * q.1.1.2),
       ((1 - ε) * q.1.1.1.2.1 + ε * q.1.2),
       ((1 - ε) * q.1.1.1.2.2 + ε * q.2))) := by
    fun_prop
  have h4 : Continuous (fun q : (((ℝ × ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
      arcL ((1 - ε) * q.1.1.1.1 + ε * q.1.1.2)
           ((1 - ε) * q.1.1.1.2.1 + ε * q.1.2)
           ((1 - ε) * q.1.1.1.2.2 + ε * q.2) * w₃ q.2) :=
    (arcL_continuous.comp hmap4).mul (hw₃.comp continuous_snd)
  have h3 : Continuous (fun q : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
      (∫ z in (0 : ℝ)..1,
        arcL ((1 - ε) * q.1.1.1 + ε * q.1.2)
             ((1 - ε) * q.1.1.2.1 + ε * q.2)
             ((1 - ε) * q.1.1.2.2 + ε * z) * w₃ z) * w₂ q.2) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h4 0 1).mul
      (hw₂.comp continuous_snd)
  have h2 : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ =>
      (∫ t in (0 : ℝ)..1,
        (∫ z in (0 : ℝ)..1,
          arcL ((1 - ε) * q.1.1 + ε * q.2)
               ((1 - ε) * q.1.2.1 + ε * t)
               ((1 - ε) * q.1.2.2 + ε * z) * w₃ z) * w₂ t) * w₁ q.2) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3 0 1).mul
      (hw₁.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 1

lemma smoothArcL_continuous (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => smoothArcL ε p.1 p.2.1 p.2.2) :=
  weightedArcL_continuous betaDensity_continuous betaDensity_continuous betaDensity_continuous ε

lemma d1SmoothArcL_continuous (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => d1SmoothArcL ε p.1 p.2.1 p.2.2) :=
  continuous_const.mul
    (weightedArcL_continuous betaDensity'_continuous betaDensity_continuous betaDensity_continuous ε)

lemma d2SmoothArcL_continuous (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => d2SmoothArcL ε p.1 p.2.1 p.2.2) :=
  continuous_const.mul
    (weightedArcL_continuous betaDensity_continuous betaDensity'_continuous betaDensity_continuous ε)

lemma d3SmoothArcL_continuous (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => d3SmoothArcL ε p.1 p.2.1 p.2.2) :=
  continuous_const.mul
    (weightedArcL_continuous betaDensity_continuous betaDensity_continuous betaDensity'_continuous ε)

lemma d12SmoothArcL_continuous (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => d12SmoothArcL ε p.1 p.2.1 p.2.2) :=
  continuous_const.mul
    (weightedArcL_continuous betaDensity'_continuous betaDensity'_continuous betaDensity_continuous ε)

lemma d13SmoothArcL_continuous (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => d13SmoothArcL ε p.1 p.2.1 p.2.2) :=
  continuous_const.mul
    (weightedArcL_continuous betaDensity'_continuous betaDensity_continuous betaDensity'_continuous ε)

lemma d23SmoothArcL_continuous (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => d23SmoothArcL ε p.1 p.2.1 p.2.2) :=
  continuous_const.mul
    (weightedArcL_continuous betaDensity_continuous betaDensity'_continuous betaDensity'_continuous ε)

private lemma continuous_slice_1 {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (b c : ℝ) :
    Continuous (fun s => f (s, b, c)) :=
  hf.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))

private lemma continuous_slice_2 {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (a c : ℝ) :
    Continuous (fun t => f (a, t, c)) :=
  hf.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))

private lemma continuous_slice_3 {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Continuous (fun z => f (a, b, z)) :=
  hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

private lemma continuous_slice_12 {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Continuous (fun p : ℝ × ℝ => f (p.1, p.2, c)) :=
  hf.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

private lemma continuous_slice_13 {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (b : ℝ) :
    Continuous (fun p : ℝ × ℝ => f (p.1, b, p.2)) :=
  hf.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

private lemma continuous_slice_23 {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    Continuous (fun p : ℝ × ℝ => f (a, p.1, p.2)) :=
  hf.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))

lemma d1SmoothArcL_continuous_1 (ε b c : ℝ) : Continuous (fun s => d1SmoothArcL ε s b c) :=
  continuous_slice_1 (d1SmoothArcL_continuous ε) b c

lemma d2SmoothArcL_continuous_2 (ε a c : ℝ) : Continuous (fun t => d2SmoothArcL ε a t c) :=
  continuous_slice_2 (d2SmoothArcL_continuous ε) a c

lemma d3SmoothArcL_continuous_3 (ε a b : ℝ) : Continuous (fun z => d3SmoothArcL ε a b z) :=
  continuous_slice_3 (d3SmoothArcL_continuous ε) a b

lemma d12SmoothArcL_continuous_2 (ε a c : ℝ) : Continuous (fun t => d12SmoothArcL ε a t c) :=
  continuous_slice_2 (d12SmoothArcL_continuous ε) a c

lemma d13SmoothArcL_continuous_3 (ε a b : ℝ) : Continuous (fun z => d13SmoothArcL ε a b z) :=
  continuous_slice_3 (d13SmoothArcL_continuous ε) a b

lemma d23SmoothArcL_continuous_3 (ε a b : ℝ) : Continuous (fun z => d23SmoothArcL ε a b z) :=
  continuous_slice_3 (d23SmoothArcL_continuous ε) a b

lemma d12SmoothArcL_continuous_12 (ε c : ℝ) :
    Continuous (fun p : ℝ × ℝ => d12SmoothArcL ε p.1 p.2 c) :=
  continuous_slice_12 (d12SmoothArcL_continuous ε) c

lemma d13SmoothArcL_continuous_13 (ε b : ℝ) :
    Continuous (fun p : ℝ × ℝ => d13SmoothArcL ε p.1 b p.2) :=
  continuous_slice_13 (d13SmoothArcL_continuous ε) b

lemma d23SmoothArcL_continuous_23 (ε a : ℝ) :
    Continuous (fun p : ℝ × ℝ => d23SmoothArcL ε a p.1 p.2) :=
  continuous_slice_23 (d23SmoothArcL_continuous ε) a

/-! #### Second-order Taylor bound and separated Taylor lower bound -/

/-- Helper: `|∫ x in a..b, f x| ≤ C * |b - a|` when `|f x| ≤ C` on `uIcc a b`. -/
private lemma abs_intervalIntegral_le_mul_abs_sub {f : ℝ → ℝ} {a b C : ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, |f x| ≤ C) :
    |∫ x in a..b, f x| ≤ C * |b - a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C) (f := f)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      exact hf x (Set.Ioc_subset_Icc_self hx))
  simpa [Real.norm_eq_abs, abs_sub_comm] using h

private lemma taylor_split_3 (f111 f011 f001 f000 g1 g2 g3 d1 d2 d3 : ℝ) :
    f111 - f000 - (g1 * d1 + g2 * d2 + g3 * d3) =
      (f111 - f011 - g1 * d1) + (f011 - f001 - g2 * d2) + (f001 - f000 - g3 * d3) := by ring

private lemma box_id_3 (f000 f100 f010 f001 f110 f101 f011 f111 g1 g2 g3 g12 g13 g23 d1 d2 d3 : ℝ) :
    f111 - f000 - g1 * d1 - g2 * d2 - g3 * d3 =
      (f100 - f000 - g1 * d1) + (f010 - f000 - g2 * d2) + (f001 - f000 - g3 * d3) +
      g12 * d1 * d2 + g13 * d1 * d3 + g23 * d2 * d3 +
      ((f110 - f010) - (f100 - f000) - g12 * d1 * d2) +
      ((f101 - f001) - (f100 - f000) - g13 * d1 * d3) +
      ((f011 - f001) - (f010 - f000) - g23 * d2 * d3) +
      (((f111 - f011) - (f101 - f001)) - ((f110 - f010) - (f100 - f000))) := by ring

private lemma abs_add3_le {x y z bx by_ bz B : ℝ}
    (hx : |x| ≤ bx) (hy : |y| ≤ by_) (hz : |z| ≤ bz) (hsum : bx + by_ + bz ≤ B) :
    |x + y + z| ≤ B := by
  have h1 := abs_add_le (x + y) z
  have h2 := abs_add_le x y
  linarith

private lemma sep_taylor_combine {c1 c2 c3 m12 m13 m23 r12 r13 r23 r123 L b12 b13 b23 b123 : ℝ}
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hr12 : -L * b12 ≤ r12) (hr13 : -L * b13 ≤ r13) (hr23 : -L * b23 ≤ r23)
    (hr123 : -L * b123 ≤ r123) :
    m12 + m13 + m23 - L * (b12 + b13 + b23 + b123) ≤
      c1 + c2 + c3 + m12 + m13 + m23 + r12 + r13 + r23 + r123 := by
  linarith

/-- Second-order Taylor remainder for `smoothArcL ε` on `[0, 1]³`. -/
theorem smoothArcL_second_order_taylor {ε a b c a' b' c' : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) :
    |smoothArcL ε a' b' c' - smoothArcL ε a b c -
      (d1SmoothArcL ε a b c * (a' - a) + d2SmoothArcL ε a b c * (b' - b) +
       d3SmoothArcL ε a b c * (c' - c))| ≤
      (3 * lipConst1 ε) * ((a' - a) ^ 2 + (b' - b) ^ 2 + (c' - c) ^ 2) := by
  have hL1 : 0 ≤ lipConst1 ε := by
    unfold lipConst1
    have h1 : 0 ≤ 1 - ε := by linarith [hε.2]
    have h2 : 0 < ε := hε.1
    positivity
  have huIcc_mem (x x' t : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
      (ht : t ∈ Set.uIcc x x') : t ∈ Icc (0 : ℝ) 1 ∧ |t - x| ≤ |x' - x| := by
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨hx.1.trans h1, h2.trans hx'.2⟩, by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith⟩
    · exact ⟨⟨hx'.1.trans h1, h2.trans hx.2⟩, by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith⟩
  have hd1_cont := d1SmoothArcL_continuous_1 ε b' c'
  have hd2_cont := d2SmoothArcL_continuous_2 ε a c'
  have hd3_cont := d3SmoothArcL_continuous_3 ε a b
  have hstep1 : smoothArcL ε a' b' c' - smoothArcL ε a b' c' - d1SmoothArcL ε a b c * (a' - a) =
      ∫ s in a..a', (d1SmoothArcL ε s b' c' - d1SmoothArcL ε a b c) := by
    rw [intervalIntegral.integral_sub (hd1_cont.intervalIntegrable a a') intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_smoothArcL_1 hε s b' c')
        (hd1_cont.intervalIntegrable a a')]
    ring
  have hstep2 : smoothArcL ε a b' c' - smoothArcL ε a b c' - d2SmoothArcL ε a b c * (b' - b) =
      ∫ t in b..b', (d2SmoothArcL ε a t c' - d2SmoothArcL ε a b c) := by
    rw [intervalIntegral.integral_sub (hd2_cont.intervalIntegrable b b') intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_smoothArcL_2 hε a t c')
        (hd2_cont.intervalIntegrable b b')]
    ring
  have hstep3 : smoothArcL ε a b c' - smoothArcL ε a b c - d3SmoothArcL ε a b c * (c' - c) =
      ∫ z in c..c', (d3SmoothArcL ε a b z - d3SmoothArcL ε a b c) := by
    rw [intervalIntegral.integral_sub (hd3_cont.intervalIntegrable c c') intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hasDerivAt_smoothArcL_3 hε a b z)
        (hd3_cont.intervalIntegrable c c')]
    ring
  set S := |a' - a| + |b' - b| + |c' - c|
  have hb1 : |smoothArcL ε a' b' c' - smoothArcL ε a b' c' - d1SmoothArcL ε a b c * (a' - a)| ≤
      (lipConst1 ε * S) * |a' - a| := by
    rw [hstep1]
    exact abs_intervalIntegral_le_mul_abs_sub (C := lipConst1 ε * S)
      (f := fun s => d1SmoothArcL ε s b' c' - d1SmoothArcL ε a b c) fun s hs => by
      obtain ⟨hsmem, hsle⟩ := huIcc_mem a a' s ha ha' hs
      calc |d1SmoothArcL ε s b' c' - d1SmoothArcL ε a b c|
          ≤ lipConst1 ε * (|s - a| + |b' - b| + |c' - c|) :=
            d1SmoothArcL_lipschitz hε ha hb hc hsmem hb' hc'
        _ ≤ lipConst1 ε * S := mul_le_mul_of_nonneg_left (by dsimp [S]; linarith only [hsle]) hL1
  have hb2 : |smoothArcL ε a b' c' - smoothArcL ε a b c' - d2SmoothArcL ε a b c * (b' - b)| ≤
      (lipConst1 ε * S) * |b' - b| := by
    rw [hstep2]
    exact abs_intervalIntegral_le_mul_abs_sub (C := lipConst1 ε * S)
      (f := fun t => d2SmoothArcL ε a t c' - d2SmoothArcL ε a b c) fun t ht => by
      obtain ⟨htmem, htle⟩ := huIcc_mem b b' t hb hb' ht
      calc |d2SmoothArcL ε a t c' - d2SmoothArcL ε a b c|
          ≤ lipConst1 ε * (|a - a| + |t - b| + |c' - c|) :=
            d2SmoothArcL_lipschitz hε ha hb hc ha htmem hc'
        _ ≤ lipConst1 ε * S := by
            rw [sub_self, abs_zero]
            exact mul_le_mul_of_nonneg_left (by dsimp [S]; linarith only [htle, abs_nonneg (a' - a)]) hL1
  have hb3 : |smoothArcL ε a b c' - smoothArcL ε a b c - d3SmoothArcL ε a b c * (c' - c)| ≤
      (lipConst1 ε * S) * |c' - c| := by
    rw [hstep3]
    exact abs_intervalIntegral_le_mul_abs_sub (C := lipConst1 ε * S)
      (f := fun z => d3SmoothArcL ε a b z - d3SmoothArcL ε a b c) fun z hz => by
      obtain ⟨hzmem, hzle⟩ := huIcc_mem c c' z hc hc' hz
      calc |d3SmoothArcL ε a b z - d3SmoothArcL ε a b c|
          ≤ lipConst1 ε * (|a - a| + |b - b| + |z - c|) :=
            d3SmoothArcL_lipschitz hε ha hb hc ha hb hzmem
        _ ≤ lipConst1 ε * S := by
            rw [sub_self, sub_self, abs_zero]
            exact mul_le_mul_of_nonneg_left
              (by dsimp [S]; linarith only [hzle, abs_nonneg (a' - a), abs_nonneg (b' - b)]) hL1
  have hsplit := taylor_split_3
    (smoothArcL ε a' b' c') (smoothArcL ε a b' c') (smoothArcL ε a b c') (smoothArcL ε a b c)
    (d1SmoothArcL ε a b c) (d2SmoothArcL ε a b c) (d3SmoothArcL ε a b c)
    (a' - a) (b' - b) (c' - c)
  rw [hsplit]
  refine abs_add3_le hb1 hb2 hb3 ?_
  have hcs : S ^ 2 ≤ 3 * ((a' - a) ^ 2 + (b' - b) ^ 2 + (c' - c) ^ 2) := by
    dsimp [S]
    nlinarith only [sq_nonneg (|a' - a| - |b' - b|), sq_nonneg (|a' - a| - |c' - c|),
      sq_nonneg (|b' - b| - |c' - c|), sq_abs (a' - a), sq_abs (b' - b), sq_abs (c' - c)]
  have hcomb : (lipConst1 ε * S) * |a' - a| + (lipConst1 ε * S) * |b' - b| +
      (lipConst1 ε * S) * |c' - c| = lipConst1 ε * S ^ 2 := by dsimp [S]; ring
  rw [hcomb]
  calc lipConst1 ε * S ^ 2
      ≤ lipConst1 ε * (3 * ((a' - a) ^ 2 + (b' - b) ^ 2 + (c' - c) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hL1
    _ = (3 * lipConst1 ε) * ((a' - a) ^ 2 + (b' - b) ^ 2 + (c' - c) ^ 2) := by ring

/-- Supporting tangent lower bound for a convex function on `[0, 1]` with `HasDerivAt`. -/
private lemma convexOn_tangent_le {f : ℝ → ℝ} {x y f' : ℝ}
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hd : HasDerivAt f f' x) :
    0 ≤ f y - f x - f' * (y - x) := by
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t * (y - x))) (f' * (y - x)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x
    have hd' : HasDerivAt f f' (x + 0 * (y - x)) := by simpa using hd
    exact hd'.comp (0 : ℝ) hlin
  have hslope := hcomp.tendsto_slope_zero_right
  simp only [zero_add, zero_mul, add_zero] at hslope
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (f (x + t * (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [smul_eq_mul]
    have hc := hconv.2 hx hy (show 0 ≤ 1 - t by linarith [ht.2]) (le_of_lt ht.1) (by ring)
    simp only [smul_eq_mul] at hc
    have heq : (1 - t) * x + t * y = x + t * (y - x) := by ring
    rw [heq] at hc
    have hsub : f (x + t * (y - x)) - f x ≤ t * (f y - f x) := by linarith
    calc t⁻¹ * (f (x + t * (y - x)) - f x)
        ≤ t⁻¹ * (t * (f y - f x)) := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (le_of_lt ht.1))
      _ = f y - f x := by field_simp [ht.1.ne']
  have hlim := le_of_tendsto hslope hle
  linarith

/-- Separated Taylor lower bound for `smoothArcL ε` on `[0, 1]³`, keeping single-variable
convexity nonnegative and separating the three mixed quadratic terms. -/
theorem smoothArcL_separated_taylor {ε a₁ a₂ a₃ A₁ A₂ A₃ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ha₁ : a₁ ∈ Icc (0 : ℝ) 1) (ha₂ : a₂ ∈ Icc (0 : ℝ) 1) (ha₃ : a₃ ∈ Icc (0 : ℝ) 1)
    (hA₁ : A₁ ∈ Icc (0 : ℝ) 1) (hA₂ : A₂ ∈ Icc (0 : ℝ) 1) (hA₃ : A₃ ∈ Icc (0 : ℝ) 1) :
    let d₁ := A₁ - a₁
    let d₂ := A₂ - a₂
    let d₃ := A₃ - a₃
    d12SmoothArcL ε a₁ a₂ a₃ * d₁ * d₂ +
      d13SmoothArcL ε a₁ a₂ a₃ * d₁ * d₃ +
      d23SmoothArcL ε a₁ a₂ a₃ * d₂ * d₃ -
      lipConst2 ε * (d₁ ^ 2 * |d₂| + |d₁| * d₂ ^ 2 + d₁ ^ 2 * |d₃| + |d₁| * d₃ ^ 2 +
        d₂ ^ 2 * |d₃| + |d₂| * d₃ ^ 2 + |d₁ * d₂ * d₃|) ≤
    smoothArcL ε A₁ A₂ A₃ - smoothArcL ε a₁ a₂ a₃ -
      d1SmoothArcL ε a₁ a₂ a₃ * d₁ - d2SmoothArcL ε a₁ a₂ a₃ * d₂ - d3SmoothArcL ε a₁ a₂ a₃ * d₃ := by
  intro d₁ d₂ d₃
  have hεc : ε ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hε.1, le_of_lt hε.2⟩
  have hL2 : 0 ≤ lipConst2 ε := by
    unfold lipConst2
    have h1 : 0 ≤ 1 - ε := by linarith [hε.2]
    have h2 : 0 < ε := hε.1
    positivity
  have huIcc_mem (x x' t : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
      (ht : t ∈ Set.uIcc x x') : t ∈ Icc (0 : ℝ) 1 ∧ |t - x| ≤ |x' - x| := by
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨hx.1.trans h1, h2.trans hx'.2⟩, by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith⟩
    · exact ⟨⟨hx'.1.trans h1, h2.trans hx.2⟩, by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith⟩
  -- 1. Single-variable convex remainders are ≥ 0
  have hc1 := convexOn_tangent_le (smoothArcL_convex_first hεc ha₂ ha₃) ha₁ hA₁ (hasDerivAt_smoothArcL_1 hε a₁ a₂ a₃)
  have hc2 := convexOn_tangent_le (smoothArcL_convex_second hεc ha₁ ha₃) ha₂ hA₂ (hasDerivAt_smoothArcL_2 hε a₁ a₂ a₃)
  have hc3 := convexOn_tangent_le (smoothArcL_convex_third hεc ha₁ ha₂) ha₃ hA₃ (hasDerivAt_smoothArcL_3 hε a₁ a₂ a₃)
  -- Continuity helpers for FTC
  have hd1_cont (y z : ℝ) := d1SmoothArcL_continuous_1 ε y z
  have hd2_cont (x z : ℝ) := d2SmoothArcL_continuous_2 ε x z
  have hd12_cont (s z : ℝ) := d12SmoothArcL_continuous_2 ε s z
  have hd13_cont (s y : ℝ) := d13SmoothArcL_continuous_3 ε s y
  have hd23_cont (x t : ℝ) := d23SmoothArcL_continuous_3 ε x t
  -- 2. Mixed box difference Δ₁₂ at any z ∈ [0, 1]
  have hbox12 (z : ℝ) :
      (smoothArcL ε A₁ A₂ z - smoothArcL ε a₁ A₂ z) -
      (smoothArcL ε A₁ a₂ z - smoothArcL ε a₁ a₂ z) =
      ∫ s in a₁..A₁, ∫ t in a₂..A₂, d12SmoothArcL ε s t z := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_smoothArcL_1 hε s A₂ z)
          ((hd1_cont A₂ z).intervalIntegrable a₁ A₁),
        ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_smoothArcL_1 hε s a₂ z)
          ((hd1_cont a₂ z).intervalIntegrable a₁ A₁),
        ← intervalIntegral.integral_sub ((hd1_cont A₂ z).intervalIntegrable a₁ A₁)
          ((hd1_cont a₂ z).intervalIntegrable a₁ A₁)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_d1SmoothArcL_2 hε s t z) ((hd12_cont s z).intervalIntegrable a₂ A₂)).symm
  -- Δ₁₂ - d12(a) d₁ d₂
  have hrem12 :
      |(smoothArcL ε A₁ A₂ a₃ - smoothArcL ε a₁ A₂ a₃) -
        (smoothArcL ε A₁ a₂ a₃ - smoothArcL ε a₁ a₂ a₃) -
        d12SmoothArcL ε a₁ a₂ a₃ * d₁ * d₂| ≤
      lipConst2 ε * (d₁ ^ 2 * |d₂| + |d₁| * d₂ ^ 2) := by
    rw [hbox12 a₃]
    have hconst : d12SmoothArcL ε a₁ a₂ a₃ * d₁ * d₂ =
        ∫ _s in a₁..A₁, ∫ _t in a₂..A₂, d12SmoothArcL ε a₁ a₂ a₃ := by
      simp [d₁, d₂]; ring
    rw [hconst]
    have hcont_s : Continuous (fun s => ∫ t in a₂..A₂, d12SmoothArcL ε s t a₃) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (d12SmoothArcL_continuous_12 ε a₃) a₂ A₂
    rw [← intervalIntegral.integral_sub (hcont_s.intervalIntegrable a₁ A₁) intervalIntegrable_const]
    have hbound := abs_intervalIntegral_le_mul_abs_sub
      (C := lipConst2 ε * (|d₁| + |d₂|) * |d₂|) (f := fun s =>
        (∫ t in a₂..A₂, d12SmoothArcL ε s t a₃) - ∫ _t in a₂..A₂, d12SmoothArcL ε a₁ a₂ a₃)
      fun s hs => by
        obtain ⟨hsmem, hsle⟩ := huIcc_mem a₁ A₁ s ha₁ hA₁ hs
        rw [← intervalIntegral.integral_sub ((hd12_cont s a₃).intervalIntegrable a₂ A₂)
          intervalIntegrable_const]
        exact abs_intervalIntegral_le_mul_abs_sub (C := lipConst2 ε * (|d₁| + |d₂|))
          (f := fun t => d12SmoothArcL ε s t a₃ - d12SmoothArcL ε a₁ a₂ a₃) fun t ht => by
          obtain ⟨htmem, htle⟩ := huIcc_mem a₂ A₂ t ha₂ hA₂ ht
          calc |d12SmoothArcL ε s t a₃ - d12SmoothArcL ε a₁ a₂ a₃|
              ≤ lipConst2 ε * (|s - a₁| + |t - a₂| + |a₃ - a₃|) :=
                d12SmoothArcL_lipschitz hε ha₁ ha₂ ha₃ hsmem htmem ha₃
            _ ≤ lipConst2 ε * (|d₁| + |d₂|) := by
                rw [sub_self, abs_zero, add_zero]
                exact mul_le_mul_of_nonneg_left (by linarith only [hsle, htle]) hL2
    calc _ ≤ lipConst2 ε * (|d₁| + |d₂|) * |d₂| * |d₁| := hbound
      _ = lipConst2 ε * (d₁ ^ 2 * |d₂| + |d₁| * d₂ ^ 2) := by
          rw [← sq_abs d₁, ← sq_abs d₂]; ring
  -- Δ₁₃ - d13(a) d₁ d₃
  have hrem13 :
      |(smoothArcL ε A₁ a₂ A₃ - smoothArcL ε a₁ a₂ A₃) -
        (smoothArcL ε A₁ a₂ a₃ - smoothArcL ε a₁ a₂ a₃) -
        d13SmoothArcL ε a₁ a₂ a₃ * d₁ * d₃| ≤
      lipConst2 ε * (d₁ ^ 2 * |d₃| + |d₁| * d₃ ^ 2) := by
    have hbox13 : (smoothArcL ε A₁ a₂ A₃ - smoothArcL ε a₁ a₂ A₃) -
        (smoothArcL ε A₁ a₂ a₃ - smoothArcL ε a₁ a₂ a₃) =
        ∫ s in a₁..A₁, ∫ z in a₃..A₃, d13SmoothArcL ε s a₂ z := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_smoothArcL_1 hε s a₂ A₃)
            ((hd1_cont a₂ A₃).intervalIntegrable a₁ A₁),
          ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_smoothArcL_1 hε s a₂ a₃)
            ((hd1_cont a₂ a₃).intervalIntegrable a₁ A₁),
          ← intervalIntegral.integral_sub ((hd1_cont a₂ A₃).intervalIntegrable a₁ A₁)
            ((hd1_cont a₂ a₃).intervalIntegrable a₁ A₁)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ => hasDerivAt_d1SmoothArcL_3 hε s a₂ z) ((hd13_cont s a₂).intervalIntegrable a₃ A₃)).symm
    rw [hbox13]
    have hconst : d13SmoothArcL ε a₁ a₂ a₃ * d₁ * d₃ =
        ∫ _s in a₁..A₁, ∫ _z in a₃..A₃, d13SmoothArcL ε a₁ a₂ a₃ := by
      simp [d₁, d₃]; ring
    rw [hconst]
    have hcont_s : Continuous (fun s => ∫ z in a₃..A₃, d13SmoothArcL ε s a₂ z) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (d13SmoothArcL_continuous_13 ε a₂) a₃ A₃
    rw [← intervalIntegral.integral_sub (hcont_s.intervalIntegrable a₁ A₁) intervalIntegrable_const]
    have hbound := abs_intervalIntegral_le_mul_abs_sub
      (C := lipConst2 ε * (|d₁| + |d₃|) * |d₃|) (f := fun s =>
        (∫ z in a₃..A₃, d13SmoothArcL ε s a₂ z) - ∫ _z in a₃..A₃, d13SmoothArcL ε a₁ a₂ a₃)
      fun s hs => by
        obtain ⟨hsmem, hsle⟩ := huIcc_mem a₁ A₁ s ha₁ hA₁ hs
        rw [← intervalIntegral.integral_sub ((hd13_cont s a₂).intervalIntegrable a₃ A₃)
          intervalIntegrable_const]
        exact abs_intervalIntegral_le_mul_abs_sub (C := lipConst2 ε * (|d₁| + |d₃|))
          (f := fun z => d13SmoothArcL ε s a₂ z - d13SmoothArcL ε a₁ a₂ a₃) fun z hz => by
          obtain ⟨hzmem, hzle⟩ := huIcc_mem a₃ A₃ z ha₃ hA₃ hz
          calc |d13SmoothArcL ε s a₂ z - d13SmoothArcL ε a₁ a₂ a₃|
              ≤ lipConst2 ε * (|s - a₁| + |a₂ - a₂| + |z - a₃|) :=
                d13SmoothArcL_lipschitz hε ha₁ ha₂ ha₃ hsmem ha₂ hzmem
            _ ≤ lipConst2 ε * (|d₁| + |d₃|) := by
                rw [sub_self, abs_zero, add_zero]
                exact mul_le_mul_of_nonneg_left (by linarith only [hsle, hzle]) hL2
    calc _ ≤ lipConst2 ε * (|d₁| + |d₃|) * |d₃| * |d₁| := hbound
      _ = lipConst2 ε * (d₁ ^ 2 * |d₃| + |d₁| * d₃ ^ 2) := by
          rw [← sq_abs d₁, ← sq_abs d₃]; ring
  -- Δ₂₃ - d23(a) d₂ d₃
  have hrem23 :
      |(smoothArcL ε a₁ A₂ A₃ - smoothArcL ε a₁ a₂ A₃) -
        (smoothArcL ε a₁ A₂ a₃ - smoothArcL ε a₁ a₂ a₃) -
        d23SmoothArcL ε a₁ a₂ a₃ * d₂ * d₃| ≤
      lipConst2 ε * (d₂ ^ 2 * |d₃| + |d₂| * d₃ ^ 2) := by
    have hbox23 : (smoothArcL ε a₁ A₂ A₃ - smoothArcL ε a₁ a₂ A₃) -
        (smoothArcL ε a₁ A₂ a₃ - smoothArcL ε a₁ a₂ a₃) =
        ∫ t in a₂..A₂, ∫ z in a₃..A₃, d23SmoothArcL ε a₁ t z := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_smoothArcL_2 hε a₁ t A₃)
            ((hd2_cont a₁ A₃).intervalIntegrable a₂ A₂),
          ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_smoothArcL_2 hε a₁ t a₃)
            ((hd2_cont a₁ a₃).intervalIntegrable a₂ A₂),
          ← intervalIntegral.integral_sub ((hd2_cont a₁ A₃).intervalIntegrable a₂ A₂)
            ((hd2_cont a₁ a₃).intervalIntegrable a₂ A₂)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ => hasDerivAt_d2SmoothArcL_3 hε a₁ t z) ((hd23_cont a₁ t).intervalIntegrable a₃ A₃)).symm
    rw [hbox23]
    have hconst : d23SmoothArcL ε a₁ a₂ a₃ * d₂ * d₃ =
        ∫ _t in a₂..A₂, ∫ _z in a₃..A₃, d23SmoothArcL ε a₁ a₂ a₃ := by
      simp [d₂, d₃]; ring
    rw [hconst]
    have hcont_t : Continuous (fun t => ∫ z in a₃..A₃, d23SmoothArcL ε a₁ t z) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (d23SmoothArcL_continuous_23 ε a₁) a₃ A₃
    rw [← intervalIntegral.integral_sub (hcont_t.intervalIntegrable a₂ A₂) intervalIntegrable_const]
    have hbound := abs_intervalIntegral_le_mul_abs_sub
      (C := lipConst2 ε * (|d₂| + |d₃|) * |d₃|) (f := fun t =>
        (∫ z in a₃..A₃, d23SmoothArcL ε a₁ t z) - ∫ _z in a₃..A₃, d23SmoothArcL ε a₁ a₂ a₃)
      fun t ht => by
        obtain ⟨htmem, htle⟩ := huIcc_mem a₂ A₂ t ha₂ hA₂ ht
        rw [← intervalIntegral.integral_sub ((hd23_cont a₁ t).intervalIntegrable a₃ A₃)
          intervalIntegrable_const]
        exact abs_intervalIntegral_le_mul_abs_sub (C := lipConst2 ε * (|d₂| + |d₃|))
          (f := fun z => d23SmoothArcL ε a₁ t z - d23SmoothArcL ε a₁ a₂ a₃) fun z hz => by
          obtain ⟨hzmem, hzle⟩ := huIcc_mem a₃ A₃ z ha₃ hA₃ hz
          calc |d23SmoothArcL ε a₁ t z - d23SmoothArcL ε a₁ a₂ a₃|
              ≤ lipConst2 ε * (|a₁ - a₁| + |t - a₂| + |z - a₃|) :=
                d23SmoothArcL_lipschitz hε ha₁ ha₂ ha₃ ha₁ htmem hzmem
            _ ≤ lipConst2 ε * (|d₂| + |d₃|) := by
                rw [sub_self, abs_zero, zero_add]
                exact mul_le_mul_of_nonneg_left (by linarith only [htle, hzle]) hL2
    calc _ ≤ lipConst2 ε * (|d₂| + |d₃|) * |d₃| * |d₂| := hbound
      _ = lipConst2 ε * (d₂ ^ 2 * |d₃| + |d₂| * d₃ ^ 2) := by
          rw [← sq_abs d₂, ← sq_abs d₃]; ring
  -- 3. Third-order box difference Δ₁₂₃
  have hrem123 :
      |((smoothArcL ε A₁ A₂ A₃ - smoothArcL ε a₁ A₂ A₃) -
        (smoothArcL ε A₁ a₂ A₃ - smoothArcL ε a₁ a₂ A₃)) -
       ((smoothArcL ε A₁ A₂ a₃ - smoothArcL ε a₁ A₂ a₃) -
        (smoothArcL ε A₁ a₂ a₃ - smoothArcL ε a₁ a₂ a₃))| ≤
      lipConst2 ε * |d₁ * d₂ * d₃| := by
    rw [hbox12 A₃, hbox12 a₃]
    have hcont_s (z : ℝ) : Continuous (fun s => ∫ t in a₂..A₂, d12SmoothArcL ε s t z) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (d12SmoothArcL_continuous_12 ε z) a₂ A₂
    rw [← intervalIntegral.integral_sub ((hcont_s A₃).intervalIntegrable a₁ A₁)
      ((hcont_s a₃).intervalIntegrable a₁ A₁)]
    have hbound := abs_intervalIntegral_le_mul_abs_sub
      (C := lipConst2 ε * |d₃| * |d₂|) (f := fun s =>
        (∫ t in a₂..A₂, d12SmoothArcL ε s t A₃) - ∫ t in a₂..A₂, d12SmoothArcL ε s t a₃)
      fun s hs => by
        obtain ⟨hsmem, _⟩ := huIcc_mem a₁ A₁ s ha₁ hA₁ hs
        rw [← intervalIntegral.integral_sub ((hd12_cont s A₃).intervalIntegrable a₂ A₂)
          ((hd12_cont s a₃).intervalIntegrable a₂ A₂)]
        exact abs_intervalIntegral_le_mul_abs_sub (C := lipConst2 ε * |d₃|)
          (f := fun t => d12SmoothArcL ε s t A₃ - d12SmoothArcL ε s t a₃) fun t ht => by
          obtain ⟨htmem, _⟩ := huIcc_mem a₂ A₂ t ha₂ hA₂ ht
          calc |d12SmoothArcL ε s t A₃ - d12SmoothArcL ε s t a₃|
              ≤ lipConst2 ε * (|s - s| + |t - t| + |A₃ - a₃|) :=
                d12SmoothArcL_lipschitz hε hsmem htmem ha₃ hsmem htmem hA₃
            _ = lipConst2 ε * |d₃| := by rw [sub_self, sub_self, abs_zero, zero_add, zero_add]
    calc _ ≤ lipConst2 ε * |d₃| * |d₂| * |d₁| := hbound
      _ = lipConst2 ε * |d₁ * d₂ * d₃| := by rw [abs_mul, abs_mul]; ring
  -- Combine all 7 pieces via the exact 3D box inclusion-exclusion identity
  have hid := box_id_3
    (smoothArcL ε a₁ a₂ a₃) (smoothArcL ε A₁ a₂ a₃) (smoothArcL ε a₁ A₂ a₃)
    (smoothArcL ε a₁ a₂ A₃) (smoothArcL ε A₁ A₂ a₃) (smoothArcL ε A₁ a₂ A₃)
    (smoothArcL ε a₁ A₂ A₃) (smoothArcL ε A₁ A₂ A₃)
    (d1SmoothArcL ε a₁ a₂ a₃) (d2SmoothArcL ε a₁ a₂ a₃) (d3SmoothArcL ε a₁ a₂ a₃)
    (d12SmoothArcL ε a₁ a₂ a₃) (d13SmoothArcL ε a₁ a₂ a₃) (d23SmoothArcL ε a₁ a₂ a₃)
    d₁ d₂ d₃
  rw [hid]
  have h12 : -(lipConst2 ε) * (d₁ ^ 2 * |d₂| + |d₁| * d₂ ^ 2) ≤
      (smoothArcL ε A₁ A₂ a₃ - smoothArcL ε a₁ A₂ a₃) -
      (smoothArcL ε A₁ a₂ a₃ - smoothArcL ε a₁ a₂ a₃) -
      d12SmoothArcL ε a₁ a₂ a₃ * d₁ * d₂ := by
    simpa [neg_mul] using (abs_le.mp hrem12).1
  have h13 : -(lipConst2 ε) * (d₁ ^ 2 * |d₃| + |d₁| * d₃ ^ 2) ≤
      (smoothArcL ε A₁ a₂ A₃ - smoothArcL ε a₁ a₂ A₃) -
      (smoothArcL ε A₁ a₂ a₃ - smoothArcL ε a₁ a₂ a₃) -
      d13SmoothArcL ε a₁ a₂ a₃ * d₁ * d₃ := by
    simpa [neg_mul] using (abs_le.mp hrem13).1
  have h23 : -(lipConst2 ε) * (d₂ ^ 2 * |d₃| + |d₂| * d₃ ^ 2) ≤
      (smoothArcL ε a₁ A₂ A₃ - smoothArcL ε a₁ a₂ A₃) -
      (smoothArcL ε a₁ A₂ a₃ - smoothArcL ε a₁ a₂ a₃) -
      d23SmoothArcL ε a₁ a₂ a₃ * d₂ * d₃ := by
    simpa [neg_mul] using (abs_le.mp hrem23).1
  have h123 : -(lipConst2 ε) * |d₁ * d₂ * d₃| ≤
      ((smoothArcL ε A₁ A₂ A₃ - smoothArcL ε a₁ A₂ A₃) -
       (smoothArcL ε A₁ a₂ A₃ - smoothArcL ε a₁ a₂ A₃)) -
      ((smoothArcL ε A₁ A₂ a₃ - smoothArcL ε a₁ A₂ a₃) -
       (smoothArcL ε A₁ a₂ a₃ - smoothArcL ε a₁ a₂ a₃)) := by
    simpa [neg_mul] using (abs_le.mp hrem123).1
  have hcomb := sep_taylor_combine
    (m12 := d12SmoothArcL ε a₁ a₂ a₃ * d₁ * d₂)
    (m13 := d13SmoothArcL ε a₁ a₂ a₃ * d₁ * d₃)
    (m23 := d23SmoothArcL ε a₁ a₂ a₃ * d₂ * d₃)
    hc1 hc2 hc3 h12 h13 h23 h123
  have hre : (d₁ ^ 2 * |d₂| + |d₁| * d₂ ^ 2) + (d₁ ^ 2 * |d₃| + |d₁| * d₃ ^ 2) +
      (d₂ ^ 2 * |d₃| + |d₂| * d₃ ^ 2) + |d₁ * d₂ * d₃| =
      d₁ ^ 2 * |d₂| + |d₁| * d₂ ^ 2 + d₁ ^ 2 * |d₃| + |d₁| * d₃ ^ 2 +
      d₂ ^ 2 * |d₃| + |d₂| * d₃ ^ 2 + |d₁ * d₂ * d₃| := by ring
  rw [hre] at hcomb
  exact hcomb

/-! ### 2. Geometry of `domainD`, Marginals, Symmetries, and Pair-Density `L²` Approximation -/

lemma measurableSet_intervalI : MeasurableSet intervalI := measurableSet_Ioo

lemma measurableSet_domainD : MeasurableSet domainD := by
  have heq : domainD =
      (Prod.fst ⁻¹' intervalI) ∩ (Prod.snd ⁻¹' intervalI) ∩ ((fun p : ℝ × ℝ => p.2 - p.1) ⁻¹' intervalI) := by
    ext p; simp [domainD, and_assoc]
  rw [heq]
  exact ((measurableSet_intervalI.preimage measurable_fst).inter
    (measurableSet_intervalI.preimage measurable_snd)).inter
    (measurableSet_intervalI.preimage (measurable_snd.sub measurable_fst))

lemma domainD_subset_prod : domainD ⊆ intervalI ×ˢ intervalI := fun _ hp => ⟨hp.1, hp.2.1⟩

lemma volume_intervalI : volume intervalI = ENNReal.ofReal (1 / 5) := by
  unfold intervalI
  rw [Real.volume_Ioo]
  norm_num

lemma volume_intervalI_lt_top : volume intervalI < ⊤ := by
  rw [volume_intervalI]; exact ENNReal.ofReal_lt_top

lemma volume_domainD_lt_top : volume domainD < ⊤ := by
  calc volume domainD ≤ volume (intervalI ×ˢ intervalI) := measure_mono domainD_subset_prod
    _ = volume intervalI * volume intervalI := Measure.volume_eq_prod ℝ ℝ ▸ Measure.prod_prod _ _
    _ < ⊤ := ENNReal.mul_lt_top volume_intervalI_lt_top volume_intervalI_lt_top

/-- Bounded measurable functions on a measurable finite-measure set are integrable. -/
lemma integrableOn_of_measurable_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs_meas : MeasurableSet s) (hs : μ s < ⊤) {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x ∈ s, |f x| ≤ C) : IntegrableOn f s μ := by
  refine Integrable.mono' (integrableOn_const hs.ne (C := C)) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs_meas] with x hx
  rw [Real.norm_eq_abs]
  exact hb x hx

lemma integral_domainD_eq_iterated {F : ℝ × ℝ → ℝ} (hF : IntegrableOn F domainD volume) :
    ∫ p in domainD, F p = ∫ u, ∫ v, domainD.indicator F (u, v) := by
  rw [← integral_indicator measurableSet_domainD]
  exact integral_prod _ (hF.integrable_indicator measurableSet_domainD)

lemma mem_domainD_swap {u v : ℝ} : (v, u) ∈ domainD ↔ (u, v) ∈ domainD := by
  simp only [domainD, intervalI, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h2, h1, by linarith, by linarith⟩

lemma mem_domainD_sub_left {u w : ℝ} : (u, u - w) ∈ domainD ↔ (u, w) ∈ domainD := by
  simp only [domainD, intervalI, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor <;> intro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hd1, hd2⟩⟩ <;>
    exact ⟨⟨hu1, hu2⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Marginal of `domainD` in the first coordinate: density is `1/5 - |u|` on `intervalI`. -/
theorem integral_domainD_fst {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ u ∈ intervalI, |f u| ≤ C) :
    ∫ p in domainD, f p.1 = ∫ u in intervalI, (1 / 5 - |u|) * f u := by
  have hint : IntegrableOn (fun p : ℝ × ℝ => f p.1) domainD volume :=
    integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top
      (hf.comp measurable_fst) (fun p hp => hb p.1 hp.1)
  rw [integral_domainD_eq_iterated hint, ← integral_indicator measurableSet_intervalI]
  congr 1
  ext u
  by_cases hu : u ∈ intervalI
  · rw [Set.indicator_of_mem hu]
    have hslice : {v : ℝ | (u, v) ∈ domainD} =
        Set.Ioo (max (-(1 : ℝ) / 10) (u - 1 / 10)) (min (1 / 10) (u + 1 / 10)) := by
      ext v
      simp only [domainD, intervalI, Set.mem_ofPred_eq, Set.mem_Ioo, lt_min_iff, max_lt_iff]
      constructor
      · intro ⟨_, ⟨hv1, hv2⟩, ⟨hd1, hd2⟩⟩
        exact ⟨⟨hv1, by linarith⟩, ⟨hv2, by linarith⟩⟩
      · intro ⟨⟨hv1, hd1⟩, ⟨hv2, hd2⟩⟩
        exact ⟨hu, ⟨hv1, hv2⟩, ⟨by linarith, by linarith⟩⟩
    have hind : (fun v => domainD.indicator (fun p : ℝ × ℝ => f p.1) (u, v)) =
        (Set.Ioo (max (-(1 : ℝ) / 10) (u - 1 / 10)) (min (1 / 10) (u + 1 / 10))).indicator
          (fun _ => f u) := by
      ext v
      by_cases hv : (u, v) ∈ domainD
      · have hv' : v ∈ Set.Ioo (max (-(1 : ℝ) / 10) (u - 1 / 10)) (min (1 / 10) (u + 1 / 10)) := by
          rw [← hslice]; exact hv
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv']
      · have hv' : v ∉ Set.Ioo (max (-(1 : ℝ) / 10) (u - 1 / 10)) (min (1 / 10) (u + 1 / 10)) := by
          rw [← hslice]; exact hv
        rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv']
    rw [hind, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo]
    have hlen : min (1 / 10) (u + 1 / 10) - max (-(1 : ℝ) / 10) (u - 1 / 10) = 1 / 5 - |u| := by
      rcases le_total u 0 with hle | hle
      · rw [abs_of_nonpos hle, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg hle, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hnn : 0 ≤ 1 / 5 - |u| := by
      have : |u| < 1 / 10 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
      linarith
    rw [hlen, ENNReal.toReal_ofReal hnn]
  · rw [Set.indicator_of_notMem hu]
    have hzero : (fun v => domainD.indicator (fun p : ℝ × ℝ => f p.1) (u, v)) = fun _ => 0 := by
      ext v
      have hnot : (u, v) ∉ domainD := fun h => hu h.1
      rw [Set.indicator_of_notMem hnot]
    rw [hzero, integral_zero]

/-- Swap symmetry of `domainD`: `∫_{(u,v) ∈ D} F(v, u) = ∫_{(u,v) ∈ D} F(u, v)`. -/
lemma integral_domainD_swap {F : ℝ × ℝ → ℝ} (hF : IntegrableOn F domainD volume) :
    ∫ p in domainD, F (p.2, p.1) = ∫ p in domainD, F p := by
  have hint_ind : Integrable (domainD.indicator F) volume :=
    hF.integrable_indicator measurableSet_domainD
  have hcomp : domainD.indicator (fun q : ℝ × ℝ => F (q.2, q.1)) =
      (domainD.indicator F) ∘ Prod.swap := by
    ext ⟨u, v⟩
    simp only [Function.comp_apply, Prod.swap_prod_mk]
    by_cases h : (u, v) ∈ domainD
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (mem_domainD_swap.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt mem_domainD_swap.mp h)]
  rw [← integral_indicator measurableSet_domainD, ← integral_indicator measurableSet_domainD, hcomp]
  exact Measure.measurePreserving_swap.integral_comp (MeasurableEquiv.prodComm.measurableEmbedding)
    (domainD.indicator F)

/-- Marginal of `domainD` in the second coordinate. -/
theorem integral_domainD_snd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ u ∈ intervalI, |f u| ≤ C) :
    ∫ p in domainD, f p.2 = ∫ u in intervalI, (1 / 5 - |u|) * f u := by
  have hint : IntegrableOn (fun p : ℝ × ℝ => f p.1) domainD volume :=
    integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top
      (hf.comp measurable_fst) (fun p hp => hb p.1 hp.1)
  have hsw := integral_domainD_swap hint
  simpa using hsw.trans (integral_domainD_fst hf hb)

/-- Change of variables `(u, v) ↦ (u, u - v)` on `domainD`: transforms `(p.1, p.2 - p.1)` to `(p.1, -p.2)`. -/
lemma integral_domainD_fst_sub {F : ℝ × ℝ → ℝ} (hFm : Measurable F) {C : ℝ}
    (hFb : ∀ p, |F p| ≤ C) :
    ∫ p in domainD, F (p.1, p.2 - p.1) = ∫ p in domainD, F (p.1, -p.2) := by
  have h1 : IntegrableOn (fun p : ℝ × ℝ => F (p.1, p.2 - p.1)) domainD volume :=
    integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top
      (hFm.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))) (fun p _ => hFb _)
  have h2 : IntegrableOn (fun p : ℝ × ℝ => F (p.1, -p.2)) domainD volume :=
    integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top
      (hFm.comp (measurable_fst.prodMk measurable_snd.neg)) (fun p _ => hFb _)
  rw [integral_domainD_eq_iterated h1, integral_domainD_eq_iterated h2]
  congr 1; ext u
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun v => domainD.indicator (fun p : ℝ × ℝ => F (p.1, p.2 - p.1)) (u, v)) volume u]
  congr 1; ext w
  by_cases hw : (u, w) ∈ domainD
  · rw [Set.indicator_of_mem (mem_domainD_sub_left.mpr hw), Set.indicator_of_mem hw]
    simp
  · rw [Set.indicator_of_notMem (mt mem_domainD_sub_left.mp hw), Set.indicator_of_notMem hw]

/-- Change of variables `(u, v) ↦ (v, v - u)` on `domainD`. -/
lemma integral_domainD_snd_sub {F : ℝ × ℝ → ℝ} (hFm : Measurable F) {C : ℝ}
    (hFb : ∀ p, |F p| ≤ C) :
    ∫ p in domainD, F (p.2, p.2 - p.1) = ∫ p in domainD, F p := by
  have h0 : IntegrableOn (fun p : ℝ × ℝ => F (p.1, p.1 - p.2)) domainD volume :=
    integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top
      (hFm.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))) (fun p _ => hFb _)
  have hsw := integral_domainD_swap h0
  dsimp only at hsw
  rw [hsw]
  have h2 : IntegrableOn F domainD volume :=
    integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top hFm (fun p _ => hFb _)
  rw [integral_domainD_eq_iterated h0, integral_domainD_eq_iterated h2]
  congr 1; ext u
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun v => domainD.indicator (fun p : ℝ × ℝ => F (p.1, p.1 - p.2)) (u, v)) volume u]
  congr 1; ext w
  by_cases hw : (u, w) ∈ domainD
  · rw [Set.indicator_of_mem (mem_domainD_sub_left.mpr hw), Set.indicator_of_mem hw]
    simp
  · rw [Set.indicator_of_notMem (mt mem_domainD_sub_left.mp hw), Set.indicator_of_notMem hw]

/-- Marginal of `domainD` in the difference coordinate `p.2 - p.1`. -/
theorem integral_domainD_sub {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ u, |f u| ≤ C) :
    ∫ p in domainD, f (p.2 - p.1) = ∫ u in intervalI, (1 / 5 - |u|) * f u := by
  have h := integral_domainD_snd_sub (F := fun p : ℝ × ℝ => f p.2) (hf.comp measurable_snd)
    (fun p => hb p.2)
  exact h.trans (integral_domainD_snd hf (fun u _ => hb u))

/-- Exact area of `domainD`: `∫ p in domainD, 1 = 3 / 100`. -/
lemma integral_domainD_one : ∫ _p in domainD, (1 : ℝ) = 3 / 100 := by
  have h := integral_domainD_fst (f := fun _ => (1 : ℝ)) measurable_const (C := 1) (fun _ _ => by norm_num)
  simp only [mul_one] at h
  rw [h]
  unfold intervalI
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : -(1 : ℝ) / 10 ≤ 1 / 10)]
  have hcont : Continuous (fun u : ℝ => 1 / 5 - |u|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-(1 : ℝ) / 10) 0)
    (hcont.intervalIntegrable (μ := volume) 0 (1 / 10))]
  have hleft : ∫ u in (-(1 : ℝ) / 10)..0, (1 / 5 - |u|) = 3 / 200 := by
    have heq : ∫ u in (-(1 : ℝ) / 10)..0, (1 / 5 - |u|) =
        ∫ u in (-(1 : ℝ) / 10)..0, (1 / 5 + u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [abs_of_nonpos hu.2]; ring
    rw [heq]
    have hd : ∀ u ∈ Set.uIcc (-(1 : ℝ) / 10) 0,
        HasDerivAt (fun x : ℝ => x / 5 + x ^ 2 / 2) (1 / 5 + u) u := fun u _ => by
      have h1 : HasDerivAt (fun x : ℝ => x / 5) (1 / 5) u := by
        simpa using (hasDerivAt_id u).div_const (5 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
        have hp := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
        exact hp.congr_deriv (by ring)
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ => 1 / 5 + u).intervalIntegrable _ _)]
    norm_num
  have hright : ∫ u in (0 : ℝ)..(1 / 10), (1 / 5 - |u|) = 3 / 200 := by
    have heq : ∫ u in (0 : ℝ)..(1 / 10), (1 / 5 - |u|) =
        ∫ u in (0 : ℝ)..(1 / 10), (1 / 5 - u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [abs_of_nonneg hu.1]
    rw [heq]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 10),
        HasDerivAt (fun x : ℝ => x / 5 - x ^ 2 / 2) (1 / 5 - u) u := fun u _ => by
      have h1 : HasDerivAt (fun x : ℝ => x / 5) (1 / 5) u := by
        simpa using (hasDerivAt_id u).div_const (5 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
        have hp := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
        exact hp.congr_deriv (by ring)
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ => 1 / 5 - u).intervalIntegrable _ _)]
    norm_num
  rw [hleft, hright]; norm_num

lemma nuAvg_const (c : ℝ) : nuAvg (fun _ => c) = c := by
  unfold nuAvg
  have h : ∫ _p in domainD, c = c * ∫ _p in domainD, (1 : ℝ) := by
    rw [← MeasureTheory.integral_const_mul]; simp
  rw [h, integral_domainD_one]; ring

/-! #### Elementary Cauchy–Schwarz for integrals -/

lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, g x ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg (f x)
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg (g x)
  have hparam : ∀ t : ℝ, 0 < t →
      |∫ x, f x * g x ∂μ| ≤ (t / 2) * A + (1 / (2 * t)) * B := by
    intro t ht
    calc |∫ x, f x * g x ∂μ|
        ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, ((t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2) ∂μ := by
          refine integral_mono hfg.abs ((hf.const_mul _).add (hg.const_mul _)) fun x => ?_
          have hsq : 0 ≤ (t * |f x| - |g x|) ^ 2 := sq_nonneg _
          have hmul : 2 * t * |f x * g x| ≤ t ^ 2 * f x ^ 2 + g x ^ 2 := by
            rw [abs_mul, ← sq_abs (f x), ← sq_abs (g x)]
            nlinarith
          have hdiv : |f x * g x| ≤ (t ^ 2 * f x ^ 2 + g x ^ 2) / (2 * t) := by
            rw [le_div_iff₀ (by positivity : 0 < 2 * t)]
            linarith
          calc |f x * g x| ≤ (t ^ 2 * f x ^ 2 + g x ^ 2) / (2 * t) := hdiv
            _ = (t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2 := by field_simp [ht.ne']
      _ = (t / 2) * A + (1 / (2 * t)) * B := by
          rw [integral_add (hf.const_mul _) (hg.const_mul _),
            integral_const_mul, integral_const_mul]
  rcases eq_or_lt_of_le hA0 with hA | hA
  · rw [← hA, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    set δ := |∫ x, f x * g x ∂μ|
    have hδ : 0 < δ := hlt
    have hstep := hparam ((B + 1) / δ) (by positivity)
    rw [← hA, mul_zero, zero_add] at hstep
    have h1 : 1 / (2 * ((B + 1) / δ)) * B = δ * B / (2 * (B + 1)) := by
      field_simp [hδ.ne', (show (0 : ℝ) < B + 1 by linarith).ne']
    rw [h1] at hstep
    have h2 : δ * B / (2 * (B + 1)) < δ := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · rcases eq_or_lt_of_le hB0 with hB | hB
    · rw [← hB, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      set δ := |∫ x, f x * g x ∂μ|
      have hδ : 0 < δ := hlt
      have hstep := hparam (δ / (A + 1)) (by positivity)
      rw [← hB, mul_zero, add_zero] at hstep
      have h2 : δ / (A + 1) / 2 * A < δ := by
        have hpos : 0 < 2 * (A + 1) := by linarith
        have heq : δ / (A + 1) / 2 * A = δ * A / (2 * (A + 1)) := by field_simp [hpos.ne']
        rw [heq, div_lt_iff₀ hpos]
        nlinarith
      linarith
    · set t := Real.sqrt (B / A)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hB hA)
      have hstep := hparam t ht
      have hsqrt_div : t = Real.sqrt B / Real.sqrt A := Real.sqrt_div hB0 A
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
      have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
      have hsimp : (t / 2) * A + (1 / (2 * t)) * B = Real.sqrt A * Real.sqrt B := by
        rw [hsqrt_div]
        have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0
        have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
        field_simp [hsA.ne', hsB.ne']
        nlinarith [hsqA, hsqB]
      linarith

lemma integral_abs_intervalI_le_sqrt {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ u, |f u| ≤ C) :
    ∫ u in intervalI, |f u| ≤ Real.sqrt (∫ u in intervalI, f u ^ 2) := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ) ^ 2) (volume.restrict intervalI) :=
    integrableOn_const volume_intervalI_lt_top.ne
  have h2 : Integrable (fun u : ℝ => |f u| ^ 2) (volume.restrict intervalI) :=
    integrableOn_of_measurable_bounded measurableSet_intervalI volume_intervalI_lt_top
      ((continuous_abs.measurable.comp hf).pow_const 2) (C := C ^ 2) (fun u _ => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfb u) 2)
  have h12 : Integrable (fun u : ℝ => (1 : ℝ) * |f u|) (volume.restrict intervalI) := by
    have habs : Measurable (fun u : ℝ => (1 : ℝ) * |f u|) :=
      measurable_const.mul (continuous_abs.measurable.comp hf)
    exact integrableOn_of_measurable_bounded measurableSet_intervalI volume_intervalI_lt_top habs
      (C := C) (fun u _ => by rw [one_mul, abs_abs]; exact hfb u)
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt h1 h2 h12
  simp only [one_pow, one_mul, sq_abs] at hcs
  have hnn : 0 ≤ ∫ u in intervalI, |f u| := integral_nonneg fun u => abs_nonneg (f u)
  rw [abs_of_nonneg hnn] at hcs
  have hvol : ∫ _u in intervalI, (1 : ℝ) = 1 / 5 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_intervalI,
      ENNReal.toReal_ofReal (by norm_num)]
  rw [hvol] at hcs
  have hsq1 : Real.sqrt (1 / 5 : ℝ) ≤ 1 := by
    rw [Real.sqrt_le_one]; norm_num
  have hsq2 : 0 ≤ Real.sqrt (∫ u in intervalI, f u ^ 2) := Real.sqrt_nonneg _
  calc ∫ u in intervalI, |f u|
      ≤ Real.sqrt (1 / 5 : ℝ) * Real.sqrt (∫ u in intervalI, f u ^ 2) := hcs
    _ ≤ 1 * Real.sqrt (∫ u in intervalI, f u ^ 2) := mul_le_mul_of_nonneg_right hsq1 hsq2
    _ = Real.sqrt (∫ u in intervalI, f u ^ 2) := one_mul _

/-! #### Half-open grid partition and `L²` pair-density approximation on `I × I` -/

/-- Half-open version of `subInterval N k` forming a pairwise disjoint partition of `[-1/10, 1/10)`. -/
def subIntervalIco (N : ℕ) (k : Fin N) : Set ℝ :=
  Set.Ico (-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (N : ℝ)))
          (-(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (N : ℝ)))

lemma measurableSet_subInterval (N : ℕ) (k : Fin N) : MeasurableSet (subInterval N k) :=
  measurableSet_Icc

lemma measurableSet_subIntervalIco (N : ℕ) (k : Fin N) : MeasurableSet (subIntervalIco N k) :=
  measurableSet_Ico

lemma integral_subIntervalIco_eq (N : ℕ) (k : Fin N) (f : ℝ → ℝ) :
    ∫ u in subIntervalIco N k, f u = ∫ u in subInterval N k, f u :=
  (MeasureTheory.integral_Icc_eq_integral_Ico).symm

lemma volume_subIntervalIco {N : ℕ} (hN : 0 < N) (k : Fin N) :
    volume (subIntervalIco N k) = ENNReal.ofReal (1 / (5 * (N : ℝ))) := by
  unfold subIntervalIco
  rw [Real.volume_Ico]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  congr 1
  field_simp [hNpos.ne']
  ring

lemma pairwiseDisjoint_subIntervalIco {N : ℕ} (hN : 0 < N) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin N)) (subIntervalIco N) := by
  have hNpos : (0 : ℝ) < 5 * (N : ℝ) := by positivity
  intro j _ k _ hjk
  rw [Function.onFun, Set.disjoint_left]
  intro u huj huk
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · have hle : ((j.1 : ℝ) + 1) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : ((j.1 : ℝ) + 1) / (5 * (N : ℝ)) ≤ (k.1 : ℝ) / (5 * (N : ℝ)) :=
      div_le_div_of_nonneg_right hle hNpos.le
    linarith [huj.2, huk.1]
  · have hle : ((k.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : ((k.1 : ℝ) + 1) / (5 * (N : ℝ)) ≤ (j.1 : ℝ) / (5 * (N : ℝ)) :=
      div_le_div_of_nonneg_right hle hNpos.le
    linarith [huk.2, huj.1]

lemma iUnion_subIntervalIco {N : ℕ} (hN : 0 < N) :
    ⋃ k : Fin N, subIntervalIco N k = Set.Ico (-(1 : ℝ) / 10) (1 / 10) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  ext u
  simp only [Set.mem_iUnion, subIntervalIco, Set.mem_Ico]
  constructor
  · rintro ⟨k, h1, h2⟩
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) / (5 * (N : ℝ)) := by positivity
    have hk1 : ((k.1 : ℝ) + 1) / (5 * (N : ℝ)) ≤ 1 / 5 := by
      have hle : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hu1, hu2⟩
    set t : ℝ := (u + 1 / 10) * (5 * (N : ℝ))
    have ht0 : 0 ≤ t := by
      dsimp [t]
      have h1 : 0 ≤ u + 1 / 10 := by linarith
      positivity
    have htN : t < (N : ℝ) := by
      dsimp [t]
      nlinarith [hNpos]
    set k : ℕ := Nat.floor t
    have hk_lt : k < N := (Nat.floor_lt ht0).mpr htN
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have hfl : (k : ℝ) ≤ t := Nat.floor_le ht0
      have hdiv : (k : ℝ) / (5 * (N : ℝ)) ≤ u + 1 / 10 := by
        rw [div_le_iff₀ (by positivity)]; exact hfl
      linarith
    · have hfl : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
      have hdiv : u + 1 / 10 < ((k : ℝ) + 1) / (5 * (N : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]; exact hfl
      linarith

/-- Grid cell `(j, k)` strictly inside `{|v - u| < 1/10}`. -/
def innerCell (N : ℕ) (j k : Fin N) : Prop :=
  (2 * |(k.1 : ℤ) - (j.1 : ℤ)| + 2 : ℤ) < (N : ℤ)

instance (N : ℕ) (j k : Fin N) : Decidable (innerCell N j k) := by
  unfold innerCell; infer_instance

/-- Grid cell `(j, k)` meeting the boundary of `{|v - u| < 1/10}`. -/
def bdryCell (N : ℕ) (j k : Fin N) : Prop :=
  ¬ innerCell N j k ∧ (2 * |(k.1 : ℤ) - (j.1 : ℤ)| : ℤ) < (N : ℤ) + 2

instance (N : ℕ) (j k : Fin N) : Decidable (bdryCell N j k) := by
  unfold bdryCell; infer_instance

lemma innerCell_subset_domainD {N : ℕ} (hN : 0 < N) {j k : Fin N} (h : innerCell N j k)
    {u v : ℝ} (hu : u ∈ intervalI) (hv : v ∈ intervalI)
    (huj : u ∈ subIntervalIco N j) (hvk : v ∈ subIntervalIco N k) :
    (u, v) ∈ domainD := by
  refine ⟨hu, hv, ?_⟩
  have hNpos : (0 : ℝ) < 5 * (N : ℝ) := by positivity
  have hdiff_hi : v - u < ((k.1 : ℝ) - (j.1 : ℝ) + 1) / (5 * (N : ℝ)) := by
    have : v - u < (-(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (N : ℝ))) -
        (-(1 : ℝ) / 10 + (j.1 : ℝ) / (5 * (N : ℝ))) := by linarith [hvk.2, huj.1]
    calc v - u < (-(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (N : ℝ))) -
          (-(1 : ℝ) / 10 + (j.1 : ℝ) / (5 * (N : ℝ))) := this
      _ = ((k.1 : ℝ) - (j.1 : ℝ) + 1) / (5 * (N : ℝ)) := by ring
  have hdiff_lo : ((k.1 : ℝ) - (j.1 : ℝ) - 1) / (5 * (N : ℝ)) < v - u := by
    have : (-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (N : ℝ))) -
        (-(1 : ℝ) / 10 + ((j.1 : ℝ) + 1) / (5 * (N : ℝ))) < v - u := by linarith [hvk.1, huj.2]
    calc ((k.1 : ℝ) - (j.1 : ℝ) - 1) / (5 * (N : ℝ))
        = (-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (N : ℝ))) -
          (-(1 : ℝ) / 10 + ((j.1 : ℝ) + 1) / (5 * (N : ℝ))) := by ring
      _ < v - u := this
  have hint : 2 * |(k.1 : ℝ) - (j.1 : ℝ)| + 2 < (N : ℝ) := by
    have h' : (2 * |(k.1 : ℤ) - (j.1 : ℤ)| + 2 : ℤ) < (N : ℤ) := h
    exact_mod_cast h'
  have hle_abs : |(k.1 : ℝ) - (j.1 : ℝ)| < (N : ℝ) / 2 - 1 := by linarith
  have h1 := (abs_lt.mp hle_abs).1
  have h2 := (abs_lt.mp hle_abs).2
  have hup : ((k.1 : ℝ) - (j.1 : ℝ) + 1) / (5 * (N : ℝ)) < 1 / 10 := by
    rw [div_lt_div_iff₀ hNpos (by norm_num)]; linarith
  have hlo : -(1 : ℝ) / 10 < ((k.1 : ℝ) - (j.1 : ℝ) - 1) / (5 * (N : ℝ)) := by
    rw [div_lt_div_iff₀ (by norm_num) hNpos]; linarith
  exact ⟨by linarith, by linarith⟩

lemma mem_domainD_not_innerCell_imp_bdryCell {N : ℕ} (hN : 0 < N) {j k : Fin N}
    (hnot : ¬ innerCell N j k) {u v : ℝ} (hd : (u, v) ∈ domainD)
    (huj : u ∈ subIntervalIco N j) (hvk : v ∈ subIntervalIco N k) :
    bdryCell N j k := by
  refine ⟨hnot, ?_⟩
  have hNpos : (0 : ℝ) < 5 * (N : ℝ) := by positivity
  have hdiff_hi : v - u < ((k.1 : ℝ) - (j.1 : ℝ) + 1) / (5 * (N : ℝ)) := by
    calc v - u < (-(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (N : ℝ))) -
          (-(1 : ℝ) / 10 + (j.1 : ℝ) / (5 * (N : ℝ))) := by linarith [hvk.2, huj.1]
      _ = ((k.1 : ℝ) - (j.1 : ℝ) + 1) / (5 * (N : ℝ)) := by ring
  have hdiff_lo : ((k.1 : ℝ) - (j.1 : ℝ) - 1) / (5 * (N : ℝ)) < v - u := by
    calc ((k.1 : ℝ) - (j.1 : ℝ) - 1) / (5 * (N : ℝ))
        = (-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (N : ℝ))) -
          (-(1 : ℝ) / 10 + ((j.1 : ℝ) + 1) / (5 * (N : ℝ))) := by ring
      _ < v - u := by linarith [hvk.1, huj.2]
  have hlo : -(1 : ℝ) / 10 < ((k.1 : ℝ) - (j.1 : ℝ) + 1) / (5 * (N : ℝ)) :=
    lt_trans hd.2.2.1 hdiff_hi
  have hhi : ((k.1 : ℝ) - (j.1 : ℝ) - 1) / (5 * (N : ℝ)) < 1 / 10 :=
    lt_trans hdiff_lo hd.2.2.2
  rw [div_lt_div_iff₀ (by norm_num) hNpos] at hlo
  rw [div_lt_div_iff₀ hNpos (by norm_num)] at hhi
  have hreal : (2 * |(k.1 : ℝ) - (j.1 : ℝ)| : ℝ) < (N : ℝ) + 2 := by
    have : |(k.1 : ℝ) - (j.1 : ℝ)| < ((N : ℝ) + 2) / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  exact_mod_cast hreal

/-- At most `6 * N` cells `(j, k)` lie on the boundary of `{|v - u| < 1/10}`. -/
lemma card_bdryCell_le (N : ℕ) :
    (Finset.univ.filter (fun p : Fin N × Fin N => bdryCell N p.1 p.2)).card ≤ 6 * N := by
  have hrow : ∀ j : Fin N,
      (Finset.univ.filter (fun k : Fin N => bdryCell N j k)).card ≤ 6 := by
    intro j
    let q : ℤ := (N : ℤ) / 2
    let T : Finset ℤ := {q - 1, q, q + 1, -(q - 1), -q, -(q + 1)}
    have hT : T.card ≤ 6 := by
      have h1 := Finset.card_insert_le (q - 1) {q, q + 1, -(q - 1), -q, -(q + 1)}
      have h2 := Finset.card_insert_le q {q + 1, -(q - 1), -q, -(q + 1)}
      have h3 := Finset.card_insert_le (q + 1) {-(q - 1), -q, -(q + 1)}
      have h4 := Finset.card_insert_le (-(q - 1)) {-q, -(q + 1)}
      have h5 := Finset.card_insert_le (-q) {-(q + 1)}
      simp only [Finset.card_singleton] at h5
      change (insert (q - 1) {q, q + 1, -(q - 1), -q, -(q + 1)} : Finset ℤ).card ≤ 6
      omega
    refine (Finset.card_le_card_of_injOn (fun k : Fin N => (k.1 : ℤ) - (j.1 : ℤ))
      (fun k hk => ?_) (fun k₁ _ k₂ _ heq => ?_)).trans hT
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, bdryCell, innerCell,
        not_lt] at hk
      simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      set d : ℤ := (k.1 : ℤ) - (j.1 : ℤ)
      have hq : 2 * q ≤ (N : ℤ) ∧ (N : ℤ) ≤ 2 * q + 1 := by omega
      rcases le_total 0 d with hd | hd
      · rw [abs_of_nonneg hd] at hk
        omega
      · rw [abs_of_nonpos hd] at hk
        omega
    · dsimp only at heq
      have hval : k₁.1 = k₂.1 := by omega
      exact Fin.ext hval
  calc (Finset.univ.filter (fun p : Fin N × Fin N => bdryCell N p.1 p.2)).card
      = ∑ j : Fin N, (Finset.univ.filter (fun k : Fin N => bdryCell N j k)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => ?_) (fun p₁ _ p₂ _ h => ?_)
          (fun ⟨j, k⟩ h => ⟨(j, k), ?_, rfl⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp]
        · rcases p₁ with ⟨j₁, k₁⟩; rcases p₂ with ⟨j₂, k₂⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.1 h.2
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
          simp [h]
    _ ≤ ∑ _j : Fin N, 6 := Finset.sum_le_sum fun j _ => hrow j
    _ = 6 * N := by simp [mul_comm]

/-- Pair-density `L²` grid approximation on `domainD` for any bounded measurable `f, g`. -/
theorem pair_integral_grid_approx {N : ℕ} (hN : 0 < N) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ u, |f u| ≤ 1) (hgb : ∀ u, |g u| ≤ 1) :
    |∫ p in domainD, f p.1 * g p.2| ≤
      (N : ℝ) / 2 * ((∑ k : Fin N, (∫ u in subInterval N k, f u) ^ 2) +
                     (∑ k : Fin N, (∫ u in subInterval N k, g u) ^ 2)) +
      Real.sqrt (6 / (25 * (N : ℝ))) *
        ((∫ u in intervalI, f u ^ 2) + (∫ u in intervalI, g u ^ 2)) / 2 := by
  -- Define step kernel K_N on ℝ × ℝ
  let cell (j k : Fin N) : Set (ℝ × ℝ) := subIntervalIco N j ×ˢ subIntervalIco N k
  let K : ℝ × ℝ → ℝ := fun p =>
    ∑ j : Fin N, ∑ k : Fin N, if innerCell N j k then (cell j k).indicator (fun _ => (1 : ℝ)) p else 0
  have hcell_meas (j k : Fin N) : MeasurableSet (cell j k) :=
    (measurableSet_subIntervalIco N j).prod (measurableSet_subIntervalIco N k)
  have hK_meas : Measurable K := by
    refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => ?_
    split_ifs
    · exact measurable_const.indicator (hcell_meas j k)
    · exact measurable_const
  have hI_prod_meas : MeasurableSet (intervalI ×ˢ intervalI) :=
    measurableSet_intervalI.prod measurableSet_intervalI
  have hI_prod_vol : volume (intervalI ×ˢ intervalI) < ⊤ := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    exact ENNReal.mul_lt_top volume_intervalI_lt_top volume_intervalI_lt_top
  -- Unique cell membership for every p ∈ I × I
  have huniq : ∀ p ∈ intervalI ×ˢ intervalI,
      ∃! jk : Fin N × Fin N, p ∈ cell jk.1 jk.2 := by
    intro ⟨u, v⟩ ⟨hu, hv⟩
    have hu' : u ∈ ⋃ j : Fin N, subIntervalIco N j := by
      rw [iUnion_subIntervalIco hN]; exact ⟨le_of_lt hu.1, hu.2⟩
    have hv' : v ∈ ⋃ k : Fin N, subIntervalIco N k := by
      rw [iUnion_subIntervalIco hN]; exact ⟨le_of_lt hv.1, hv.2⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu'
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv'
    refine ⟨(j, k), ⟨hj, hk⟩, fun ⟨j', k'⟩ ⟨hj', hk'⟩ => ?_⟩
    have hj_eq : j' = j := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_subIntervalIco hN (Set.mem_univ j')
        (Set.mem_univ j) hne) hj' hj
    have hk_eq : k' = k := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_subIntervalIco hN (Set.mem_univ k')
        (Set.mem_univ k) hne) hk' hk
    exact Prod.ext hj_eq hk_eq
  -- Pointwise characterization of 1_D - K on I × I
  let E : ℝ × ℝ → ℝ := fun p => domainD.indicator (fun _ => (1 : ℝ)) p - K p
  have hE_meas : Measurable E :=
    (measurable_const.indicator measurableSet_domainD).sub hK_meas
  have hE_sq_le : ∀ p ∈ intervalI ×ˢ intervalI,
      E p ^ 2 ≤ ∑ j : Fin N, ∑ k : Fin N,
        if bdryCell N j k then (cell j k).indicator (fun _ => (1 : ℝ)) p else 0 := by
    intro p hp
    obtain ⟨⟨j₀, k₀⟩, hp0, huniq0⟩ := huniq p hp
    have hK_val : K p = if innerCell N j₀ k₀ then 1 else 0 := by
      dsimp [K]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single k₀]
        · split_ifs <;> simp [hp0]
        · intro k _ hk
          split_ifs
          · refine Set.indicator_of_notMem (fun hm => hk ?_) _
            exact congrArg Prod.snd (huniq0 (j₀, k) hm)
          · rfl
        · intro h; exact absurd (Finset.mem_univ k₀) h
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · refine Set.indicator_of_notMem (fun hm => hj ?_) _
          exact congrArg Prod.fst (huniq0 (j, k) hm)
        · rfl
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hbdry_val : (∑ j : Fin N, ∑ k : Fin N,
        if bdryCell N j k then (cell j k).indicator (fun _ => (1 : ℝ)) p else 0) =
        if bdryCell N j₀ k₀ then 1 else 0 := by
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single k₀]
        · split_ifs <;> simp [hp0]
        · intro k _ hk
          split_ifs
          · refine Set.indicator_of_notMem (fun hm => hk ?_) _
            exact congrArg Prod.snd (huniq0 (j₀, k) hm)
          · rfl
        · intro h; exact absurd (Finset.mem_univ k₀) h
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · refine Set.indicator_of_notMem (fun hm => hj ?_) _
          exact congrArg Prod.fst (huniq0 (j, k) hm)
        · rfl
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hbdry_val]
    dsimp [E]
    rw [hK_val]
    by_cases hinn : innerCell N j₀ k₀
    · have hd : p ∈ domainD := innerCell_subset_domainD hN hinn hp.1 hp.2 hp0.1 hp0.2
      rw [Set.indicator_of_mem hd]
      simp only [hinn, ↓reduceIte, sub_self, zero_pow two_ne_zero]
      split_ifs <;> norm_num
    · by_cases hd : p ∈ domainD
      · have hb : bdryCell N j₀ k₀ :=
          mem_domainD_not_innerCell_imp_bdryCell hN hinn hd hp0.1 hp0.2
        rw [Set.indicator_of_mem hd]
        simp [hinn, hb]
      · rw [Set.indicator_of_notMem hd]
        simp only [hinn, ↓reduceIte, sub_zero, zero_pow two_ne_zero]
        split_ifs <;> norm_num
  have hE_bdd : ∀ p ∈ intervalI ×ˢ intervalI, |E p| ≤ 1 := by
    intro p hp
    have hle := hE_sq_le p hp
    have hrhs : (∑ j : Fin N, ∑ k : Fin N,
        if bdryCell N j k then (cell j k).indicator (fun _ => (1 : ℝ)) p else 0) ≤ 1 := by
      obtain ⟨⟨j₀, k₀⟩, hp0, huniq0⟩ := huniq p hp
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single k₀]
        · split_ifs <;> simp [hp0]
        · intro k _ hk
          split_ifs
          · exact Set.indicator_of_notMem (fun hm => hk (congrArg Prod.snd (huniq0 (j₀, k) hm))) _
          · rfl
        · intro h; exact absurd (Finset.mem_univ k₀) h
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · exact Set.indicator_of_notMem (fun hm => hj (congrArg Prod.fst (huniq0 (j, k) hm))) _
        · rfl
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hsq1 : E p ^ 2 ≤ 1 := hle.trans hrhs
    rw [← sq_abs] at hsq1
    nlinarith [abs_nonneg (E p)]
  -- Bound ∫_{I × I} E^2 ≤ 6 / (25 N)
  have hE_L2 : ∫ p in intervalI ×ˢ intervalI, E p ^ 2 ≤ 6 / (25 * (N : ℝ)) := by
    have hE2_int : IntegrableOn (fun p => E p ^ 2) (intervalI ×ˢ intervalI) volume :=
      integrableOn_of_measurable_bounded hI_prod_meas hI_prod_vol (hE_meas.pow_const 2) (C := 1)
        (fun p hp => by rw [abs_of_nonneg (sq_nonneg _)]; have := hE_bdd p hp; rw [← sq_abs]; nlinarith [abs_nonneg (E p)])
    have hterm_int (j k : Fin N) :
        IntegrableOn (fun p => if bdryCell N j k then (cell j k).indicator (fun _ => (1 : ℝ)) p else 0)
          (intervalI ×ˢ intervalI) volume := by
      split_ifs
      · exact integrableOn_of_measurable_bounded hI_prod_meas hI_prod_vol
          (measurable_const.indicator (hcell_meas j k)) (C := 1)
          (fun p _ => by by_cases hm : p ∈ cell j k <;> simp [hm])
      · exact integrableOn_zero
    have hsum_int : IntegrableOn (fun p => ∑ j : Fin N, ∑ k : Fin N,
        if bdryCell N j k then (cell j k).indicator (fun _ => (1 : ℝ)) p else 0)
        (intervalI ×ˢ intervalI) volume :=
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hterm_int j k
    calc ∫ p in intervalI ×ˢ intervalI, E p ^ 2
        ≤ ∫ p in intervalI ×ˢ intervalI, ∑ j : Fin N, ∑ k : Fin N,
            if bdryCell N j k then (cell j k).indicator (fun _ => (1 : ℝ)) p else 0 :=
          setIntegral_mono_on hE2_int hsum_int hI_prod_meas hE_sq_le
      _ = ∑ j : Fin N, ∑ k : Fin N, ∫ p in intervalI ×ˢ intervalI,
            if bdryCell N j k then (cell j k).indicator (fun _ => (1 : ℝ)) p else 0 := by
          rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hterm_int j k]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact integral_finsetSum _ fun k _ => hterm_int j k
      _ ≤ ∑ j : Fin N, ∑ k : Fin N,
            if bdryCell N j k then (1 / (5 * (N : ℝ))) * (1 / (5 * (N : ℝ))) else 0 := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · have hsub_le : ∫ p in intervalI ×ˢ intervalI, (cell j k).indicator (fun _ => (1 : ℝ)) p ≤
                ∫ p in cell j k, (1 : ℝ) := by
              rw [integral_indicator (hcell_meas j k), Measure.restrict_restrict (hcell_meas j k)]
              rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
              exact ENNReal.toReal_mono (by
                dsimp [cell]
                rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
                  volume_subIntervalIco hN j, volume_subIntervalIco hN k]
                exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne)
                (measure_mono Set.inter_subset_left)
            have hcell_vol : ∫ _p in cell j k, (1 : ℝ) = (1 / (5 * (N : ℝ))) * (1 / (5 * (N : ℝ))) := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
              dsimp [cell]
              rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
                volume_subIntervalIco hN j, volume_subIntervalIco hN k,
                ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
            exact hsub_le.trans_eq hcell_vol
          · simp
      _ = ((Finset.univ.filter (fun p : Fin N × Fin N => bdryCell N p.1 p.2)).card : ℝ) *
            ((1 / (5 * (N : ℝ))) * (1 / (5 * (N : ℝ)))) := by
          rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((6 * N : ℕ) : ℝ) * ((1 / (5 * (N : ℝ))) * (1 / (5 * (N : ℝ)))) := by
          gcongr
          exact_mod_cast card_bdryCell_le N
      _ = 6 / (25 * (N : ℝ)) := by
          have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          push_cast
          field_simp [hNpos.ne']
          ring
  -- Split ∫_{D} f(u) g(v) = ∫_{I×I} K * f g + ∫_{I×I} E * f g
  have hK_bdd : ∀ p ∈ intervalI ×ˢ intervalI, |K p| ≤ 1 := by
    intro p hp
    obtain ⟨⟨j₀, k₀⟩, hp0, huniq0⟩ := huniq p hp
    have hK_val : K p = if innerCell N j₀ k₀ then 1 else 0 := by
      dsimp [K]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single k₀]
        · split_ifs <;> simp [hp0]
        · intro k _ hk
          split_ifs
          · exact Set.indicator_of_notMem (fun hm => hk (congrArg Prod.snd (huniq0 (j₀, k) hm))) _
          · rfl
        · intro h; exact absurd (Finset.mem_univ k₀) h
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · exact Set.indicator_of_notMem (fun hm => hj (congrArg Prod.fst (huniq0 (j, k) hm))) _
        · rfl
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hK_val]; split_ifs <;> norm_num
  have hfg_meas : Measurable (fun p : ℝ × ℝ => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hfg_bdd : ∀ p : ℝ × ℝ, |f p.1 * g p.2| ≤ 1 := fun p => by
    rw [abs_mul]
    calc |f p.1| * |g p.2| ≤ 1 * 1 := mul_le_mul (hfb p.1) (hgb p.2) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hKfg_int : IntegrableOn (fun p : ℝ × ℝ => K p * (f p.1 * g p.2)) (intervalI ×ˢ intervalI) volume :=
    integrableOn_of_measurable_bounded hI_prod_meas hI_prod_vol (hK_meas.mul hfg_meas) (C := 1)
      (fun p hp => by
        rw [abs_mul]
        calc |K p| * |f p.1 * g p.2| ≤ 1 * 1 := mul_le_mul (hK_bdd p hp) (hfg_bdd p) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  have hEfg_int : IntegrableOn (fun p : ℝ × ℝ => E p * (f p.1 * g p.2)) (intervalI ×ˢ intervalI) volume :=
    integrableOn_of_measurable_bounded hI_prod_meas hI_prod_vol (hE_meas.mul hfg_meas) (C := 1)
      (fun p hp => by
        rw [abs_mul]
        calc |E p| * |f p.1 * g p.2| ≤ 1 * 1 := mul_le_mul (hE_bdd p hp) (hfg_bdd p) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  have hsplit : ∫ p in domainD, f p.1 * g p.2 =
      (∫ p in intervalI ×ˢ intervalI, K p * (f p.1 * g p.2)) +
      (∫ p in intervalI ×ˢ intervalI, E p * (f p.1 * g p.2)) := by
    rw [← integral_add hKfg_int hEfg_int]
    have hpt : (fun p : ℝ × ℝ => K p * (f p.1 * g p.2) + E p * (f p.1 * g p.2)) =
        fun p => domainD.indicator (fun q => f q.1 * g q.2) p := by
      ext p
      dsimp [E]
      by_cases hd : p ∈ domainD
      · simp [hd]; ring
      · simp [hd]
    rw [hpt, integral_indicator measurableSet_domainD,
      Measure.restrict_restrict measurableSet_domainD,
      Set.inter_eq_self_of_subset_left domainD_subset_prod]
  -- Evaluate the grid sum ∫_{I×I} K * f g = ∑_{inner} (∫_{I_j} f) (∫_{I_k} g)
  have hK_eval : ∫ p in intervalI ×ˢ intervalI, K p * (f p.1 * g p.2) =
      ∑ j : Fin N, ∑ k : Fin N,
        if innerCell N j k then (∫ u in subInterval N j, f u) * (∫ v in subInterval N k, g v) else 0 := by
    have hterm (j k : Fin N) :
        IntegrableOn (fun p : ℝ × ℝ =>
          (if innerCell N j k then (cell j k).indicator (fun _ => (1 : ℝ)) p else 0) * (f p.1 * g p.2))
          (intervalI ×ˢ intervalI) volume := by
      split_ifs
      · exact integrableOn_of_measurable_bounded hI_prod_meas hI_prod_vol
          ((measurable_const.indicator (hcell_meas j k)).mul hfg_meas) (C := 1)
          (fun p _ => by
            rw [abs_mul]
            have h1 : |(cell j k).indicator (fun _ => (1 : ℝ)) p| ≤ 1 := by
              by_cases hm : p ∈ cell j k <;> simp [hm]
            calc _ ≤ 1 * 1 := mul_le_mul h1 (hfg_bdd p) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1)
      · simp
    have hdist : (fun p : ℝ × ℝ => K p * (f p.1 * g p.2)) =
        fun p => ∑ j : Fin N, ∑ k : Fin N,
          (if innerCell N j k then (cell j k).indicator (fun _ => (1 : ℝ)) p else 0) * (f p.1 * g p.2) := by
      ext p; dsimp [K]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    rw [hdist, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hterm j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hterm j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · have hind : (fun p : ℝ × ℝ => (cell j k).indicator (fun _ => (1 : ℝ)) p * (f p.1 * g p.2)) =
          (cell j k).indicator (fun p => f p.1 * g p.2) := by
        ext p; by_cases hm : p ∈ cell j k <;> simp [hm]
      rw [hind, integral_indicator (hcell_meas j k), Measure.restrict_restrict (hcell_meas j k)]
      have hae_sub (m : Fin N) : (subIntervalIco N m ∩ intervalI : Set ℝ) =ᵐ[volume] subIntervalIco N m := by
        have hsub : subIntervalIco N m ⊆ Set.Ico (-(1 : ℝ) / 10) (1 / 10) := by
          rw [← iUnion_subIntervalIco hN]; exact Set.subset_iUnion _ m
        have hI_ae : (intervalI : Set ℝ) =ᵐ[volume] Set.Ico (-(1 : ℝ) / 10) (1 / 10) := Ioo_ae_eq_Ico
        calc (subIntervalIco N m ∩ intervalI : Set ℝ)
            =ᵐ[volume] subIntervalIco N m ∩ Set.Ico (-(1 : ℝ) / 10) (1 / 10) :=
              EventuallyEqSet.inter Filter.EventuallyEq.rfl hI_ae
          _ = subIntervalIco N m := Set.inter_eq_self_of_subset_left hsub
      dsimp [cell]
      rw [Set.prod_inter_prod, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
        Measure.restrict_congr_set (hae_sub j), Measure.restrict_congr_set (hae_sub k),
        MeasureTheory.integral_prod_mul, integral_subIntervalIco_eq, integral_subIntervalIco_eq]
    · simp
  -- Bound the grid sum using |xy| ≤ (x^2 + y^2) / 2
  have hK_bound : |∫ p in intervalI ×ˢ intervalI, K p * (f p.1 * g p.2)| ≤
      (N : ℝ) / 2 * ((∑ k : Fin N, (∫ u in subInterval N k, f u) ^ 2) +
                     (∑ k : Fin N, (∫ u in subInterval N k, g u) ^ 2)) := by
    rw [hK_eval]
    calc |∑ j : Fin N, ∑ k : Fin N,
            if innerCell N j k then (∫ u in subInterval N j, f u) * (∫ v in subInterval N k, g v) else 0|
        ≤ ∑ j : Fin N, |∑ k : Fin N,
            if innerCell N j k then (∫ u in subInterval N j, f u) * (∫ v in subInterval N k, g v) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, ∑ k : Fin N,
            |if innerCell N j k then (∫ u in subInterval N j, f u) * (∫ v in subInterval N k, g v) else 0| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, ∑ k : Fin N,
            (((∫ u in subInterval N j, f u) ^ 2 + (∫ v in subInterval N k, g v) ^ 2) / 2) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · rw [abs_mul]
            nlinarith [sq_nonneg (|∫ u in subInterval N j, f u| - |∫ v in subInterval N k, g v|),
              sq_abs (∫ u in subInterval N j, f u), sq_abs (∫ v in subInterval N k, g v)]
          · rw [abs_zero]; positivity
      _ = (N : ℝ) / 2 * ((∑ k : Fin N, (∫ u in subInterval N k, f u) ^ 2) +
                         (∑ k : Fin N, (∫ u in subInterval N k, g u) ^ 2)) := by
          simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
          ring
  -- Bound the error integral via Cauchy–Schwarz + AM-GM
  have hE_bound : |∫ p in intervalI ×ˢ intervalI, E p * (f p.1 * g p.2)| ≤
      Real.sqrt (6 / (25 * (N : ℝ))) *
        ((∫ u in intervalI, f u ^ 2) + (∫ u in intervalI, g u ^ 2)) / 2 := by
    have hE2_int : Integrable (fun p : ℝ × ℝ => E p ^ 2) (volume.restrict (intervalI ×ˢ intervalI)) :=
      integrableOn_of_measurable_bounded hI_prod_meas hI_prod_vol (hE_meas.pow_const 2) (C := 1)
        (fun p hp => by rw [abs_of_nonneg (sq_nonneg _)]; have := hE_bdd p hp; rw [← sq_abs]; nlinarith [abs_nonneg (E p)])
    have hfg2_int : Integrable (fun p : ℝ × ℝ => (f p.1 * g p.2) ^ 2) (volume.restrict (intervalI ×ˢ intervalI)) :=
      integrableOn_of_measurable_bounded hI_prod_meas hI_prod_vol (hfg_meas.pow_const 2) (C := 1)
        (fun p _ => by rw [abs_of_nonneg (sq_nonneg _)]; have := hfg_bdd p; rw [← sq_abs]; nlinarith [abs_nonneg (f p.1 * g p.2)])
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt hE2_int hfg2_int hEfg_int
    have hprod_sq : ∫ p in intervalI ×ˢ intervalI, (f p.1 * g p.2) ^ 2 =
        (∫ u in intervalI, f u ^ 2) * (∫ v in intervalI, g v ^ 2) := by
      have hsq : (fun p : ℝ × ℝ => (f p.1 * g p.2) ^ 2) = fun p => f p.1 ^ 2 * g p.2 ^ 2 := by
        ext p; ring
      rw [hsq, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
        MeasureTheory.integral_prod_mul (f := fun u => f u ^ 2) (g := fun v => g v ^ 2)]
    rw [hprod_sq] at hcs
    have hIf0 : 0 ≤ ∫ u in intervalI, f u ^ 2 := integral_nonneg fun u => sq_nonneg (f u)
    have hIg0 : 0 ≤ ∫ v in intervalI, g v ^ 2 := integral_nonneg fun v => sq_nonneg (g v)
    have hamgm : Real.sqrt ((∫ u in intervalI, f u ^ 2) * (∫ v in intervalI, g v ^ 2)) ≤
        ((∫ u in intervalI, f u ^ 2) + (∫ v in intervalI, g v ^ 2)) / 2 := by
      rw [Real.sqrt_mul hIf0]
      nlinarith [sq_nonneg (Real.sqrt (∫ u in intervalI, f u ^ 2) - Real.sqrt (∫ v in intervalI, g v ^ 2)),
        Real.sq_sqrt hIf0, Real.sq_sqrt hIg0]
    calc |∫ p in intervalI ×ˢ intervalI, E p * (f p.1 * g p.2)|
        ≤ Real.sqrt (∫ p in intervalI ×ˢ intervalI, E p ^ 2) *
            Real.sqrt ((∫ u in intervalI, f u ^ 2) * (∫ v in intervalI, g v ^ 2)) := hcs
      _ ≤ Real.sqrt (6 / (25 * (N : ℝ))) *
            (((∫ u in intervalI, f u ^ 2) + (∫ v in intervalI, g v ^ 2)) / 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hE_L2) hamgm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (6 / (25 * (N : ℝ))) *
            ((∫ u in intervalI, f u ^ 2) + (∫ v in intervalI, g v ^ 2)) / 2 := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hK_bound hE_bound)

/-- Reflection invariance of `intervalI` and `subInterval` sums. -/
lemma integral_intervalI_neg (f : ℝ → ℝ) :
    ∫ u in intervalI, f (-u) = ∫ u in intervalI, f u := by
  rw [← integral_indicator measurableSet_intervalI, ← integral_indicator measurableSet_intervalI]
  rw [← MeasureTheory.integral_neg_eq_self (intervalI.indicator f)]
  congr 1; ext u
  have hmem : -u ∈ intervalI ↔ u ∈ intervalI := by
    simp only [intervalI, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hu : u ∈ intervalI
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]

lemma sum_sq_subInterval_neg {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) :
    ∑ k : Fin N, (∫ u in subInterval N k, f (-u)) ^ 2 =
      ∑ k : Fin N, (∫ u in subInterval N k, f u) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsingle : ∀ k : Fin N,
      ∫ u in subInterval N k, f (-u) =
        ∫ u in subInterval N ⟨N - 1 - k.1, by omega⟩, f u := by
    intro k
    rw [← integral_indicator (measurableSet_subInterval N k),
      ← integral_indicator (measurableSet_subInterval N ⟨N - 1 - k.1, by omega⟩)]
    rw [← MeasureTheory.integral_neg_eq_self ((subInterval N ⟨N - 1 - k.1, by omega⟩).indicator f)]
    congr 1; ext u
    have hmem : -u ∈ subInterval N ⟨N - 1 - k.1, by omega⟩ ↔ u ∈ subInterval N k := by
      simp only [subInterval, Set.mem_Icc]
      have hk1 : ((N - 1 - k.1 : ℕ) : ℝ) = (N : ℝ) - 1 - (k.1 : ℝ) := by
        have h1 : k.1 ≤ N - 1 := Nat.le_sub_one_of_lt k.2
        have h2 : 1 ≤ N := hN
        rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
      rw [hk1]
      have hhi : -(1 : ℝ) / 10 + ((N : ℝ) - 1 - (k.1 : ℝ) + 1) / (5 * (N : ℝ)) =
          -(-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (N : ℝ))) := by
        field_simp [hNpos.ne']; ring
      have hlo : -(1 : ℝ) / 10 + ((N : ℝ) - 1 - (k.1 : ℝ)) / (5 * (N : ℝ)) =
          -(-(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (N : ℝ))) := by
        field_simp [hNpos.ne']; ring
      rw [hlo, hhi]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hu : u ∈ subInterval N k
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]
  simp_rw [hsingle]
  refine Finset.sum_equiv ⟨fun k => ⟨N - 1 - k.1, by omega⟩,
    fun k => ⟨N - 1 - k.1, by omega⟩,
    fun k => Fin.ext (by dsimp; omega), fun k => Fin.ext (by dsimp; omega)⟩ (fun _ => by simp) (fun _ _ => rfl)

/-! ### 3. Small-`V` Bound -/

/-- Helper: `∫_D f(p.1)² * |g(p.2)| ≤ (∫_I f²) * √(∫_I g²)` for bounded measurable `f, g`. -/
private lemma integral_domainD_sq_mul_abs_le {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ u, |f u| ≤ 1) (hgb : ∀ u, |g u| ≤ 1) :
    ∫ p in domainD, f p.1 ^ 2 * |g p.2| ≤
      (∫ u in intervalI, f u ^ 2) * Real.sqrt (∫ v in intervalI, g v ^ 2) := by
  have hI_prod_meas : MeasurableSet (intervalI ×ˢ intervalI) :=
    measurableSet_intervalI.prod measurableSet_intervalI
  have hI_prod_vol : volume (intervalI ×ˢ intervalI) < ⊤ := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    exact ENNReal.mul_lt_top volume_intervalI_lt_top volume_intervalI_lt_top
  have hmeas : Measurable (fun p : ℝ × ℝ => f p.1 ^ 2 * |g p.2|) :=
    ((hf.comp measurable_fst).pow_const 2).mul (continuous_abs.measurable.comp (hg.comp measurable_snd))
  have hint : IntegrableOn (fun p : ℝ × ℝ => f p.1 ^ 2 * |g p.2|) (intervalI ×ˢ intervalI) volume :=
    integrableOn_of_measurable_bounded hI_prod_meas hI_prod_vol hmeas (C := 1) (fun p _ => by
      have h1 : f p.1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hfb p.1, abs_nonneg (f p.1)]
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
      calc f p.1 ^ 2 * |g p.2| ≤ 1 * 1 := mul_le_mul h1 (hgb p.2) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hmono : ∫ p in domainD, f p.1 ^ 2 * |g p.2| ≤
      ∫ p in intervalI ×ˢ intervalI, f p.1 ^ 2 * |g p.2| :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (abs_nonneg _))
      domainD_subset_prod.eventuallyLE
  have hprod : ∫ p in intervalI ×ˢ intervalI, f p.1 ^ 2 * |g p.2| =
      (∫ u in intervalI, f u ^ 2) * (∫ v in intervalI, |g v|) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_mul (f := fun u => f u ^ 2) (g := fun v => |g v|)]
  rw [hprod] at hmono
  have hsq : 0 ≤ ∫ u in intervalI, f u ^ 2 := integral_nonneg fun u => sq_nonneg (f u)
  exact hmono.trans (mul_le_mul_of_nonneg_left (integral_abs_intervalI_le_sqrt hg hgb) hsq)

/-- Helper bounding the 7 third-order remainder integrals on `domainD` by `7 * V * √V`. -/
private lemma integral_domainD_seven_rem_le {δ₁ δ₂ δ₃ : ℝ → ℝ}
    (hδ₁m : Measurable δ₁) (hδ₂m : Measurable δ₂) (hδ₃m : Measurable δ₃)
    (hδ₁b : ∀ u, |δ₁ u| ≤ 1) (hδ₂b : ∀ u, |δ₂ u| ≤ 1) (hδ₃b : ∀ u, |δ₃ u| ≤ 1) :
    let V := (∫ u in intervalI, δ₁ u ^ 2) + (∫ u in intervalI, δ₂ u ^ 2) + (∫ u in intervalI, δ₃ u ^ 2)
    (∫ p in domainD, δ₁ p.1 ^ 2 * |δ₂ p.2|) +
    (∫ p in domainD, |δ₁ p.1| * δ₂ p.2 ^ 2) +
    (∫ p in domainD, δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)|) +
    (∫ p in domainD, |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2) +
    (∫ p in domainD, δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)|) +
    (∫ p in domainD, |δ₂ p.2| * δ₃ (p.2 - p.1) ^ 2) +
    (∫ p in domainD, |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|) ≤ 7 * (V * Real.sqrt V) := by
  intro V
  have hV₁0 : 0 ≤ ∫ u in intervalI, δ₁ u ^ 2 := integral_nonneg fun u => sq_nonneg (δ₁ u)
  have hV₂0 : 0 ≤ ∫ u in intervalI, δ₂ u ^ 2 := integral_nonneg fun u => sq_nonneg (δ₂ u)
  have hV₃0 : 0 ≤ ∫ u in intervalI, δ₃ u ^ 2 := integral_nonneg fun u => sq_nonneg (δ₃ u)
  have hV0 : 0 ≤ V := by dsimp [V]; linarith
  have hdom_int {F : ℝ × ℝ → ℝ} (hFm : Measurable F) {B : ℝ} (hFb : ∀ p, |F p| ≤ B) :
      IntegrableOn F domainD volume :=
    integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top hFm (fun p _ => hFb p)
  have hprod_bdd {F G : ℝ × ℝ → ℝ} (hF : ∀ p, |F p| ≤ 1) (hG : ∀ p, |G p| ≤ 1) :
      ∀ p, |F p * G p| ≤ 1 := fun p => by
    rw [abs_mul]
    calc |F p| * |G p| ≤ 1 * 1 := mul_le_mul (hF p) (hG p) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsq_bdd {F : ℝ × ℝ → ℝ} (hF : ∀ p, |F p| ≤ 1) : ∀ p, |F p ^ 2| ≤ 1 := fun p => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [hF p, abs_nonneg (F p)]
  have hrem_sq12 : ∫ p in domainD, δ₁ p.1 ^ 2 * |δ₂ p.2| ≤ V * Real.sqrt V :=
    (integral_domainD_sq_mul_abs_le hδ₁m hδ₂m hδ₁b hδ₂b).trans
      (mul_le_mul (by dsimp [V]; linarith) (Real.sqrt_le_sqrt (by dsimp [V]; linarith))
        (Real.sqrt_nonneg _) hV0)
  have hrem_sq21 : ∫ p in domainD, |δ₁ p.1| * δ₂ p.2 ^ 2 ≤ V * Real.sqrt V := by
    have hsw := integral_domainD_swap (F := fun p : ℝ × ℝ => δ₂ p.1 ^ 2 * |δ₁ p.2|)
      (hdom_int (((hδ₂m.comp measurable_fst).pow_const 2).mul
        (continuous_abs.measurable.comp (hδ₁m.comp measurable_snd)))
        (hprod_bdd (hsq_bdd (fun p => hδ₂b p.1)) (fun p => by simp [hδ₁b p.2])))
    dsimp only at hsw
    have heq : (fun p : ℝ × ℝ => |δ₁ p.1| * δ₂ p.2 ^ 2) = fun p => δ₂ p.2 ^ 2 * |δ₁ p.1| := by
      ext p; ring
    rw [heq, hsw]
    exact (integral_domainD_sq_mul_abs_le hδ₂m hδ₁m hδ₂b hδ₁b).trans
      (mul_le_mul (by dsimp [V]; linarith) (Real.sqrt_le_sqrt (by dsimp [V]; linarith))
        (Real.sqrt_nonneg _) hV0)
  have hrem_sq13 : ∫ p in domainD, δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)| ≤ V * Real.sqrt V := by
    have heq := integral_domainD_fst_sub (F := fun p : ℝ × ℝ => δ₁ p.1 ^ 2 * |δ₃ p.2|)
      (((hδ₁m.comp measurable_fst).pow_const 2).mul (continuous_abs.measurable.comp (hδ₃m.comp measurable_snd)))
      (C := 1) (hprod_bdd (hsq_bdd (fun p => hδ₁b p.1)) (fun p => by rw [abs_abs]; exact hδ₃b p.2))
    dsimp only at heq
    rw [heq]
    have h := integral_domainD_sq_mul_abs_le hδ₁m (hδ₃m.comp measurable_neg) hδ₁b (fun u => hδ₃b (-u))
    dsimp only [Function.comp_apply] at h
    rw [integral_intervalI_neg (fun u => δ₃ u ^ 2)] at h
    exact h.trans (mul_le_mul (by dsimp [V]; linarith) (Real.sqrt_le_sqrt (by dsimp [V]; linarith))
      (Real.sqrt_nonneg _) hV0)
  have hrem_sq31 : ∫ p in domainD, |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2 ≤ V * Real.sqrt V := by
    have heq := integral_domainD_fst_sub (F := fun p : ℝ × ℝ => |δ₁ p.1| * δ₃ p.2 ^ 2)
      ((continuous_abs.measurable.comp (hδ₁m.comp measurable_fst)).mul ((hδ₃m.comp measurable_snd).pow_const 2))
      (C := 1) (hprod_bdd (fun p => by rw [abs_abs]; exact hδ₁b p.1) (hsq_bdd (fun p => hδ₃b p.2)))
    dsimp only at heq
    rw [heq]
    have hsw := integral_domainD_swap (F := fun p : ℝ × ℝ => δ₃ (-p.1) ^ 2 * |δ₁ p.2|)
      (hdom_int
        ((((hδ₃m.comp measurable_neg).comp measurable_fst).pow_const 2).mul
          (continuous_abs.measurable.comp (hδ₁m.comp measurable_snd)))
        (hprod_bdd (hsq_bdd (fun p => hδ₃b (-p.1))) (fun p => by simp [hδ₁b p.2])))
    dsimp only at hsw
    have hcomm : (fun p : ℝ × ℝ => |δ₁ p.1| * δ₃ (-p.2) ^ 2) = fun p => δ₃ (-p.2) ^ 2 * |δ₁ p.1| := by
      ext p; ring
    rw [hcomm, hsw]
    have h := integral_domainD_sq_mul_abs_le (hδ₃m.comp measurable_neg) hδ₁m (fun u => hδ₃b (-u)) hδ₁b
    dsimp only [Function.comp_apply] at h
    rw [integral_intervalI_neg (fun u => δ₃ u ^ 2)] at h
    exact h.trans (mul_le_mul (by dsimp [V]; linarith) (Real.sqrt_le_sqrt (by dsimp [V]; linarith))
      (Real.sqrt_nonneg _) hV0)
  have hrem_sq23 : ∫ p in domainD, δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)| ≤ V * Real.sqrt V := by
    have heq := integral_domainD_snd_sub (F := fun p : ℝ × ℝ => δ₂ p.1 ^ 2 * |δ₃ p.2|)
      (((hδ₂m.comp measurable_fst).pow_const 2).mul (continuous_abs.measurable.comp (hδ₃m.comp measurable_snd)))
      (C := 1) (hprod_bdd (hsq_bdd (fun p => hδ₂b p.1)) (fun p => by rw [abs_abs]; exact hδ₃b p.2))
    dsimp only at heq
    rw [heq]
    exact (integral_domainD_sq_mul_abs_le hδ₂m hδ₃m hδ₂b hδ₃b).trans
      (mul_le_mul (by dsimp [V]; linarith) (Real.sqrt_le_sqrt (by dsimp [V]; linarith))
        (Real.sqrt_nonneg _) hV0)
  have hrem_sq32 : ∫ p in domainD, |δ₂ p.2| * δ₃ (p.2 - p.1) ^ 2 ≤ V * Real.sqrt V := by
    have heq := integral_domainD_snd_sub (F := fun p : ℝ × ℝ => |δ₂ p.1| * δ₃ p.2 ^ 2)
      ((continuous_abs.measurable.comp (hδ₂m.comp measurable_fst)).mul ((hδ₃m.comp measurable_snd).pow_const 2))
      (C := 1) (hprod_bdd (fun p => by rw [abs_abs]; exact hδ₂b p.1) (hsq_bdd (fun p => hδ₃b p.2)))
    dsimp only at heq
    rw [heq]
    have hsw := integral_domainD_swap (F := fun p : ℝ × ℝ => δ₃ p.1 ^ 2 * |δ₂ p.2|)
      (hdom_int
        (((hδ₃m.comp measurable_fst).pow_const 2).mul (continuous_abs.measurable.comp (hδ₂m.comp measurable_snd)))
        (hprod_bdd (hsq_bdd (fun p => hδ₃b p.1)) (fun p => by simp [hδ₂b p.2])))
    dsimp only at hsw
    have hcomm : (fun p : ℝ × ℝ => |δ₂ p.1| * δ₃ p.2 ^ 2) = fun p => δ₃ p.2 ^ 2 * |δ₂ p.1| := by
      ext p; ring
    rw [hcomm, hsw]
    exact (integral_domainD_sq_mul_abs_le hδ₃m hδ₂m hδ₃b hδ₂b).trans
      (mul_le_mul (by dsimp [V]; linarith) (Real.sqrt_le_sqrt (by dsimp [V]; linarith))
        (Real.sqrt_nonneg _) hV0)
  have hrem_123 : ∫ p in domainD, |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)| ≤ V * Real.sqrt V := by
    have h1m : Measurable (fun p : ℝ × ℝ => δ₁ p.1) := hδ₁m.comp measurable_fst
    have h2m : Measurable (fun p : ℝ × ℝ => δ₂ p.2) := hδ₂m.comp measurable_snd
    have h3m : Measurable (fun p : ℝ × ℝ => δ₃ (p.2 - p.1)) := hδ₃m.comp (measurable_snd.sub measurable_fst)
    have h3a : Measurable (fun p : ℝ × ℝ => |δ₃ (p.2 - p.1)|) := continuous_abs.measurable.comp h3m
    have h123m : Measurable (fun p : ℝ × ℝ => |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|) :=
      continuous_abs.measurable.comp ((h1m.mul h2m).mul h3m)
    have hint_lhs : IntegrableOn (fun p : ℝ × ℝ => |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|) domainD volume :=
      hdom_int h123m (B := 1) (fun p => by rw [abs_abs]; exact hprod_bdd (hprod_bdd (fun q => hδ₁b q.1) (fun q => hδ₂b q.2)) (fun q => hδ₃b (q.2 - q.1)) p)
    have hint_r1 : IntegrableOn (fun p : ℝ × ℝ => δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)|) domainD volume :=
      hdom_int ((h1m.pow_const 2).mul h3a) (hprod_bdd (hsq_bdd (fun q => hδ₁b q.1)) (fun q => by rw [abs_abs]; exact hδ₃b (q.2 - q.1)))
    have hint_r2 : IntegrableOn (fun p : ℝ × ℝ => δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)|) domainD volume :=
      hdom_int ((h2m.pow_const 2).mul h3a) (hprod_bdd (hsq_bdd (fun q => hδ₂b q.2)) (fun q => by rw [abs_abs]; exact hδ₃b (q.2 - q.1)))
    have hpt : ∀ p : ℝ × ℝ, |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)| ≤
        (1 / 2 : ℝ) * (δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)|) + (1 / 2 : ℝ) * (δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)|) := fun p => by
      rw [abs_mul, abs_mul]
      have ham : |δ₁ p.1| * |δ₂ p.2| ≤ (δ₁ p.1 ^ 2 + δ₂ p.2 ^ 2) / 2 := by
        nlinarith [sq_nonneg (|δ₁ p.1| - |δ₂ p.2|), sq_abs (δ₁ p.1), sq_abs (δ₂ p.2)]
      nlinarith [abs_nonneg (δ₃ (p.2 - p.1))]
    calc ∫ p in domainD, |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|
        ≤ ∫ p in domainD, ((1 / 2 : ℝ) * (δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)|) +
            (1 / 2 : ℝ) * (δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)|)) :=
          integral_mono hint_lhs ((hint_r1.const_mul _).add (hint_r2.const_mul _)) hpt
      _ = (1 / 2 : ℝ) * (∫ p in domainD, δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)|) +
          (1 / 2 : ℝ) * (∫ p in domainD, δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)|) := by
          rw [integral_add (hint_r1.const_mul _) (hint_r2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ V * Real.sqrt V := by linarith only [hrem_sq13, hrem_sq23]
  linarith only [hrem_sq12, hrem_sq21, hrem_sq13, hrem_sq31, hrem_sq23, hrem_sq32, hrem_123]

private lemma measurable_comp_triple {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f)
    {A₁ A₂ A₃ : ℝ → ℝ} (h₁ : Measurable A₁) (h₂ : Measurable A₂) (h₃ : Measurable A₃) :
    Measurable (fun p : ℝ × ℝ => f (A₁ p.1, A₂ p.2, A₃ (p.2 - p.1))) :=
  hf.comp ((h₁.comp measurable_fst).prodMk
    ((h₂.comp measurable_snd).prodMk (h₃.comp (measurable_snd.sub measurable_fst))))

/-- Small-`V` relative error bound: for any `ε ∈ (0, 1)` and `lam > 0`, there exist `N₀ > 0`,
`C₀ ≥ 0`, and `V₀ > 0` such that Eq. (3) holds whenever `V ≤ V₀`. -/
theorem eq3_small_V {ε lam : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hlam : 0 < lam) :
    ∃ (N₀ : ℕ) (C₀ V₀ : ℝ), 0 < N₀ ∧ 0 ≤ C₀ ∧ 0 < V₀ ∧
      ∀ (A₁ A₂ A₃ : ℝ → ℝ) (a₁ a₂ a₃ : ℝ),
        Measurable A₁ → Measurable A₂ → Measurable A₃ →
        (∀ u, A₁ u ∈ Icc (0 : ℝ) 1) →
        (∀ u, A₂ u ∈ Icc (0 : ℝ) 1) →
        (∀ u, A₃ u ∈ Icc (0 : ℝ) 1) →
        a₁ ∈ Icc (0 : ℝ) 1 → a₂ ∈ Icc (0 : ℝ) 1 → a₃ ∈ Icc (0 : ℝ) 1 →
        (∫ u in intervalI, (A₁ u - a₁) ^ 2) +
          (∫ u in intervalI, (A₂ u - a₂) ^ 2) +
          (∫ u in intervalI, (A₃ u - a₃) ^ 2) ≤ V₀ →
        -lam * ((∫ u in intervalI, (A₁ u - a₁) ^ 2) +
                (∫ u in intervalI, (A₂ u - a₂) ^ 2) +
                (∫ u in intervalI, (A₃ u - a₃) ^ 2))
        - C₀ * ∑ k : Fin N₀, ((∫ u in subInterval N₀ k, (A₁ u - a₁)) ^ 2 +
                              (∫ u in subInterval N₀ k, (A₂ u - a₂)) ^ 2 +
                              (∫ u in subInterval N₀ k, (A₃ u - a₃)) ^ 2)
        ≤ nuAvg (fun p =>
            smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1))
            - smoothArcL ε a₁ a₂ a₃
            - d1SmoothArcL ε a₁ a₂ a₃ * (A₁ p.1 - a₁)
            - d2SmoothArcL ε a₁ a₂ a₃ * (A₂ p.2 - a₂)
            - d3SmoothArcL ε a₁ a₂ a₃ * (A₃ (p.2 - p.1) - a₃)) := by
  let M₂ : ℝ := 108000 * ((1 - ε) / ε) ^ 2
  let L₂ : ℝ := lipConst2 ε
  have hM₂0 : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hL₂0 : 0 ≤ L₂ := by
    dsimp [L₂]; unfold lipConst2
    have h1 : 0 ≤ 1 - ε := by linarith [hε.2]
    have h2 : 0 < ε := hε.1
    positivity
  let N₀ : ℕ := Nat.floor (2400 * M₂ ^ 2 / lam ^ 2) + 1
  have hN₀ : 0 < N₀ := Nat.succ_pos _
  let C₀ : ℝ := 50 * M₂ * (N₀ : ℝ)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let V₀ : ℝ := (lam / (2 * ((700 / 3 : ℝ) * L₂ + 1))) ^ 2
  have hV₀ : 0 < V₀ := by
    dsimp [V₀]
    have hden : 0 < 2 * ((700 / 3 : ℝ) * L₂ + 1) := by linarith
    positivity
  -- Check the two smallness bounds from our choice of N₀ and V₀
  have hN₀_bound : 50 * M₂ * Real.sqrt (6 / (25 * (N₀ : ℝ))) ≤ lam / 2 := by
    have hNreal : 2400 * M₂ ^ 2 / lam ^ 2 < (N₀ : ℝ) := by
      dsimp [N₀]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (2400 * M₂ ^ 2 / lam ^ 2)
    have hNpos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
    have hsq : (50 * M₂ * Real.sqrt (6 / (25 * (N₀ : ℝ)))) ^ 2 ≤ (lam / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : 2400 * M₂ ^ 2 < lam ^ 2 * (N₀ : ℝ) := by
        have h' := (div_lt_iff₀ (by positivity : (0 : ℝ) < lam ^ 2)).mp hNreal
        linarith
      have h2 : (50 * M₂) ^ 2 * (6 / (25 * (N₀ : ℝ))) = 600 * M₂ ^ 2 / (N₀ : ℝ) := by
        field_simp [hNpos.ne']; ring
      rw [h2, div_le_iff₀ hNpos]
      linarith
    have hlhs0 : 0 ≤ 50 * M₂ * Real.sqrt (6 / (25 * (N₀ : ℝ))) := by positivity
    nlinarith
  have hV₀_bound : ∀ V : ℝ, 0 ≤ V → V ≤ V₀ → (700 / 3 : ℝ) * L₂ * Real.sqrt V ≤ lam / 2 := by
    intro V hV0 hVle
    have hden : 0 < 2 * ((700 / 3 : ℝ) * L₂ + 1) := by linarith
    have hsqV : Real.sqrt V ≤ lam / (2 * ((700 / 3 : ℝ) * L₂ + 1)) := by
      calc Real.sqrt V ≤ Real.sqrt V₀ := Real.sqrt_le_sqrt hVle
        _ = lam / (2 * ((700 / 3 : ℝ) * L₂ + 1)) := Real.sqrt_sq (by positivity)
    calc (700 / 3 : ℝ) * L₂ * Real.sqrt V
        ≤ (700 / 3 : ℝ) * L₂ * (lam / (2 * ((700 / 3 : ℝ) * L₂ + 1))) :=
          mul_le_mul_of_nonneg_left hsqV (by positivity)
      _ ≤ ((700 / 3 : ℝ) * L₂ + 1) * (lam / (2 * ((700 / 3 : ℝ) * L₂ + 1))) := by
          gcongr; linarith
      _ = lam / 2 := by field_simp [hden.ne']
  refine ⟨N₀, C₀, V₀, hN₀, hC₀, hV₀, fun A₁ A₂ A₃ a₁ a₂ a₃ hA₁m hA₂m hA₃m hA₁ hA₂ hA₃ ha₁ ha₂ ha₃ hVle => ?_⟩
  let δ₁ : ℝ → ℝ := fun u => A₁ u - a₁
  let δ₂ : ℝ → ℝ := fun u => A₂ u - a₂
  let δ₃ : ℝ → ℝ := fun u => A₃ u - a₃
  have hδ₁m : Measurable δ₁ := hA₁m.sub measurable_const
  have hδ₂m : Measurable δ₂ := hA₂m.sub measurable_const
  have hδ₃m : Measurable δ₃ := hA₃m.sub measurable_const
  have hδ₁b : ∀ u, |δ₁ u| ≤ 1 := fun u => abs_le.mpr ⟨by linarith [(hA₁ u).1, ha₁.2], by linarith [(hA₁ u).2, ha₁.1]⟩
  have hδ₂b : ∀ u, |δ₂ u| ≤ 1 := fun u => abs_le.mpr ⟨by linarith [(hA₂ u).1, ha₂.2], by linarith [(hA₂ u).2, ha₂.1]⟩
  have hδ₃b : ∀ u, |δ₃ u| ≤ 1 := fun u => abs_le.mpr ⟨by linarith [(hA₃ u).1, ha₃.2], by linarith [(hA₃ u).2, ha₃.1]⟩
  set V₁ := ∫ u in intervalI, δ₁ u ^ 2
  set V₂ := ∫ u in intervalI, δ₂ u ^ 2
  set V₃ := ∫ u in intervalI, δ₃ u ^ 2
  set V := V₁ + V₂ + V₃
  have hV₁0 : 0 ≤ V₁ := integral_nonneg fun u => sq_nonneg (δ₁ u)
  have hV₂0 : 0 ≤ V₂ := integral_nonneg fun u => sq_nonneg (δ₂ u)
  have hV₃0 : 0 ≤ V₃ := integral_nonneg fun u => sq_nonneg (δ₃ u)
  have hV0 : 0 ≤ V := by dsimp [V]; linarith
  set S₁ := ∑ k : Fin N₀, (∫ u in subInterval N₀ k, δ₁ u) ^ 2
  set S₂ := ∑ k : Fin N₀, (∫ u in subInterval N₀ k, δ₂ u) ^ 2
  set S₃ := ∑ k : Fin N₀, (∫ u in subInterval N₀ k, δ₃ u) ^ 2
  set S := ∑ k : Fin N₀, ((∫ u in subInterval N₀ k, δ₁ u) ^ 2 +
                          (∫ u in subInterval N₀ k, δ₂ u) ^ 2 +
                          (∫ u in subInterval N₀ k, δ₃ u) ^ 2)
  have hS_eq : S = S₁ + S₂ + S₃ := by
    dsimp [S, S₁, S₂, S₃]; simp_rw [Finset.sum_add_distrib]
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS₃0 : 0 ≤ S₃ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Integrability of all pieces on domainD
  let R : ℝ × ℝ → ℝ := fun p =>
    smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1))
    - smoothArcL ε a₁ a₂ a₃
    - d1SmoothArcL ε a₁ a₂ a₃ * δ₁ p.1
    - d2SmoothArcL ε a₁ a₂ a₃ * δ₂ p.2
    - d3SmoothArcL ε a₁ a₂ a₃ * δ₃ (p.2 - p.1)
  have hR_int : IntegrableOn R domainD volume := by
    have hcomp : Measurable (fun p : ℝ × ℝ => smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1))) :=
      measurable_comp_triple (smoothArcL_continuous ε).measurable hA₁m hA₂m hA₃m
    have hRm : Measurable R :=
      (((hcomp.sub measurable_const).sub (measurable_const.mul (hδ₁m.comp measurable_fst))).sub
        (measurable_const.mul (hδ₂m.comp measurable_snd))).sub
        (measurable_const.mul (hδ₃m.comp (measurable_snd.sub measurable_fst)))
    have hεc : ε ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hε.1, le_of_lt hε.2⟩
    refine integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top hRm
      (C := 2 + 3 * (54000 * ((1 - ε) / ε))) fun p _ => ?_
    have hs1 : |smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1))| ≤ 1 := by
      rw [abs_of_nonneg (smoothArcL_nonneg hεc (hA₁ _) (hA₂ _) (hA₃ _))]
      exact smoothArcL_le_one hεc (hA₁ _) (hA₂ _) (hA₃ _)
    have hs0 : |smoothArcL ε a₁ a₂ a₃| ≤ 1 := by
      rw [abs_of_nonneg (smoothArcL_nonneg hεc ha₁ ha₂ ha₃)]
      exact smoothArcL_le_one hεc ha₁ ha₂ ha₃
    have hnn1 : 0 ≤ 54000 * ((1 - ε) / ε) := by
      have h1 : 0 ≤ 1 - ε := by linarith [hε.2]
      have h2 : 0 < ε := hε.1
      positivity
    have hd1 : |d1SmoothArcL ε a₁ a₂ a₃ * δ₁ p.1| ≤ 54000 * ((1 - ε) / ε) := by
      rw [abs_mul]
      calc |d1SmoothArcL ε a₁ a₂ a₃| * |δ₁ p.1|
          ≤ (54000 * ((1 - ε) / ε)) * 1 :=
            mul_le_mul (d1SmoothArcL_bound hε ha₁ ha₂ ha₃) (hδ₁b _) (abs_nonneg _) hnn1
        _ = 54000 * ((1 - ε) / ε) := mul_one _
    have hd2 : |d2SmoothArcL ε a₁ a₂ a₃ * δ₂ p.2| ≤ 54000 * ((1 - ε) / ε) := by
      rw [abs_mul]
      calc |d2SmoothArcL ε a₁ a₂ a₃| * |δ₂ p.2|
          ≤ (54000 * ((1 - ε) / ε)) * 1 :=
            mul_le_mul (d2SmoothArcL_bound hε ha₁ ha₂ ha₃) (hδ₂b _) (abs_nonneg _) hnn1
        _ = 54000 * ((1 - ε) / ε) := mul_one _
    have hd3 : |d3SmoothArcL ε a₁ a₂ a₃ * δ₃ (p.2 - p.1)| ≤ 54000 * ((1 - ε) / ε) := by
      rw [abs_mul]
      calc |d3SmoothArcL ε a₁ a₂ a₃| * |δ₃ (p.2 - p.1)|
          ≤ (54000 * ((1 - ε) / ε)) * 1 :=
            mul_le_mul (d3SmoothArcL_bound hε ha₁ ha₂ ha₃) (hδ₃b _) (abs_nonneg _) hnn1
        _ = 54000 * ((1 - ε) / ε) := mul_one _
    dsimp [R]
    have t1 := abs_sub (smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1)) - smoothArcL ε a₁ a₂ a₃ -
      d1SmoothArcL ε a₁ a₂ a₃ * δ₁ p.1 - d2SmoothArcL ε a₁ a₂ a₃ * δ₂ p.2)
      (d3SmoothArcL ε a₁ a₂ a₃ * δ₃ (p.2 - p.1))
    have t2 := abs_sub (smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1)) - smoothArcL ε a₁ a₂ a₃ -
      d1SmoothArcL ε a₁ a₂ a₃ * δ₁ p.1) (d2SmoothArcL ε a₁ a₂ a₃ * δ₂ p.2)
    have t3 := abs_sub (smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1)) - smoothArcL ε a₁ a₂ a₃)
      (d1SmoothArcL ε a₁ a₂ a₃ * δ₁ p.1)
    have t4 := abs_sub (smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1))) (smoothArcL ε a₁ a₂ a₃)
    linarith only [t1, t2, t3, t4, hs1, hs0, hd1, hd2, hd3]
  -- Helper for integrability of any bounded measurable function on domainD
  have hdom_int {F : ℝ × ℝ → ℝ} (hFm : Measurable F) {B : ℝ} (hFb : ∀ p, |F p| ≤ B) :
      IntegrableOn F domainD volume :=
    integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top hFm (fun p _ => hFb p)
  have h1m : Measurable (fun p : ℝ × ℝ => δ₁ p.1) := hδ₁m.comp measurable_fst
  have h2m : Measurable (fun p : ℝ × ℝ => δ₂ p.2) := hδ₂m.comp measurable_snd
  have h3m : Measurable (fun p : ℝ × ℝ => δ₃ (p.2 - p.1)) := hδ₃m.comp (measurable_snd.sub measurable_fst)
  have h1a : Measurable (fun p : ℝ × ℝ => |δ₁ p.1|) := continuous_abs.measurable.comp h1m
  have h2a : Measurable (fun p : ℝ × ℝ => |δ₂ p.2|) := continuous_abs.measurable.comp h2m
  have h3a : Measurable (fun p : ℝ × ℝ => |δ₃ (p.2 - p.1)|) := continuous_abs.measurable.comp h3m
  have h1b : ∀ p : ℝ × ℝ, |δ₁ p.1| ≤ 1 := fun p => hδ₁b p.1
  have h2b : ∀ p : ℝ × ℝ, |δ₂ p.2| ≤ 1 := fun p => hδ₂b p.2
  have h3b : ∀ p : ℝ × ℝ, |δ₃ (p.2 - p.1)| ≤ 1 := fun p => hδ₃b (p.2 - p.1)
  have hprod_bdd {F G : ℝ × ℝ → ℝ} (hF : ∀ p, |F p| ≤ 1) (hG : ∀ p, |G p| ≤ 1) :
      ∀ p, |F p * G p| ≤ 1 := fun p => by
    rw [abs_mul]
    calc |F p| * |G p| ≤ 1 * 1 := mul_le_mul (hF p) (hG p) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsq_bdd {F : ℝ × ℝ → ℝ} (hF : ∀ p, |F p| ≤ 1) : ∀ p, |F p ^ 2| ≤ 1 := fun p => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [hF p, abs_nonneg (F p)]
  -- Bound the 3 mixed quadratic integrals
  have hq12 : |∫ p in domainD, δ₁ p.1 * δ₂ p.2| ≤
      (N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2 := by
    have h := pair_integral_grid_approx hN₀ hδ₁m hδ₂m hδ₁b hδ₂b
    have hV12 : V₁ + V₂ ≤ V := by dsimp [V]; linarith
    have hS12 : S₁ + S₂ ≤ S := by rw [hS_eq]; linarith
    have h1 : (N₀ : ℝ) / 2 * (S₁ + S₂) ≤ (N₀ : ℝ) / 2 * S :=
      mul_le_mul_of_nonneg_left hS12 (by positivity)
    have h2 : Real.sqrt (6 / (25 * (N₀ : ℝ))) * (V₁ + V₂) / 2 ≤
        Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2 := by
      gcongr
    linarith only [h, h1, h2]
  have hq13 : |∫ p in domainD, δ₁ p.1 * δ₃ (p.2 - p.1)| ≤
      (N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2 := by
    have heq := integral_domainD_fst_sub (F := fun p : ℝ × ℝ => δ₁ p.1 * δ₃ p.2)
      ((hδ₁m.comp measurable_fst).mul (hδ₃m.comp measurable_snd)) (C := 1)
      (fun p => by rw [abs_mul]; calc _ ≤ 1 * 1 := mul_le_mul (hδ₁b p.1) (hδ₃b p.2) (abs_nonneg _) zero_le_one
                                      _ = 1 := one_mul 1)
    dsimp only at heq
    rw [heq]
    have h := pair_integral_grid_approx hN₀ hδ₁m (hδ₃m.comp measurable_neg) hδ₁b (fun u => hδ₃b (-u))
    have hneg_I : ∫ u in intervalI, (δ₃ (-u)) ^ 2 = V₃ :=
      integral_intervalI_neg (fun u => δ₃ u ^ 2)
    have hneg_S : ∑ k : Fin N₀, (∫ u in subInterval N₀ k, δ₃ (-u)) ^ 2 = S₃ :=
      sum_sq_subInterval_neg hN₀ δ₃
    dsimp only [Function.comp_apply] at h
    rw [hneg_I, hneg_S] at h
    have hV13 : V₁ + V₃ ≤ V := by dsimp [V]; linarith
    have hS13 : S₁ + S₃ ≤ S := by rw [hS_eq]; linarith
    have h1 : (N₀ : ℝ) / 2 * (S₁ + S₃) ≤ (N₀ : ℝ) / 2 * S :=
      mul_le_mul_of_nonneg_left hS13 (by positivity)
    have h2 : Real.sqrt (6 / (25 * (N₀ : ℝ))) * (V₁ + V₃) / 2 ≤
        Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2 := by gcongr
    linarith only [h, h1, h2]
  have hq23 : |∫ p in domainD, δ₂ p.2 * δ₃ (p.2 - p.1)| ≤
      (N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2 := by
    have heq := integral_domainD_snd_sub (F := fun p : ℝ × ℝ => δ₂ p.1 * δ₃ p.2)
      ((hδ₂m.comp measurable_fst).mul (hδ₃m.comp measurable_snd)) (C := 1)
      (fun p => by rw [abs_mul]; calc _ ≤ 1 * 1 := mul_le_mul (hδ₂b p.1) (hδ₃b p.2) (abs_nonneg _) zero_le_one
                                      _ = 1 := one_mul 1)
    dsimp only at heq
    rw [heq]
    have h := pair_integral_grid_approx hN₀ hδ₂m hδ₃m hδ₂b hδ₃b
    have hV23 : V₂ + V₃ ≤ V := by dsimp [V]; linarith
    have hS23 : S₂ + S₃ ≤ S := by rw [hS_eq]; linarith
    have h1 : (N₀ : ℝ) / 2 * (S₂ + S₃) ≤ (N₀ : ℝ) / 2 * S :=
      mul_le_mul_of_nonneg_left hS23 (by positivity)
    have h2 : Real.sqrt (6 / (25 * (N₀ : ℝ))) * (V₂ + V₃) / 2 ≤
        Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2 := by gcongr
    linarith only [h, h1, h2]
  -- Bound the 7 remainder integrals by 7 * V * √V via helper
  have hrem_seven := integral_domainD_seven_rem_le hδ₁m hδ₂m hδ₃m hδ₁b hδ₂b hδ₃b
  -- Integrate the separated Taylor lower bound over domainD
  let Q : ℝ × ℝ → ℝ := fun p =>
    d12SmoothArcL ε a₁ a₂ a₃ * (δ₁ p.1 * δ₂ p.2) +
    d13SmoothArcL ε a₁ a₂ a₃ * (δ₁ p.1 * δ₃ (p.2 - p.1)) +
    d23SmoothArcL ε a₁ a₂ a₃ * (δ₂ p.2 * δ₃ (p.2 - p.1)) -
    L₂ * (δ₁ p.1 ^ 2 * |δ₂ p.2| + |δ₁ p.1| * δ₂ p.2 ^ 2 +
          δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2 +
          δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₂ p.2| * δ₃ (p.2 - p.1) ^ 2 +
          |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|)
  have hi12 : IntegrableOn (fun p : ℝ × ℝ => δ₁ p.1 * δ₂ p.2) domainD volume :=
    hdom_int (h1m.mul h2m) (hprod_bdd h1b h2b)
  have hi13 : IntegrableOn (fun p : ℝ × ℝ => δ₁ p.1 * δ₃ (p.2 - p.1)) domainD volume :=
    hdom_int (h1m.mul h3m) (hprod_bdd h1b h3b)
  have hi23 : IntegrableOn (fun p : ℝ × ℝ => δ₂ p.2 * δ₃ (p.2 - p.1)) domainD volume :=
    hdom_int (h2m.mul h3m) (hprod_bdd h2b h3b)
  have hr1 : IntegrableOn (fun p : ℝ × ℝ => δ₁ p.1 ^ 2 * |δ₂ p.2|) domainD volume :=
    hdom_int ((h1m.pow_const 2).mul h2a) (hprod_bdd (hsq_bdd h1b) (fun p => by rw [abs_abs]; exact h2b p))
  have hr2 : IntegrableOn (fun p : ℝ × ℝ => |δ₁ p.1| * δ₂ p.2 ^ 2) domainD volume :=
    hdom_int (h1a.mul (h2m.pow_const 2)) (hprod_bdd (fun p => by rw [abs_abs]; exact h1b p) (hsq_bdd h2b))
  have hr3 : IntegrableOn (fun p : ℝ × ℝ => δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)|) domainD volume :=
    hdom_int ((h1m.pow_const 2).mul h3a) (hprod_bdd (hsq_bdd h1b) (fun p => by rw [abs_abs]; exact h3b p))
  have hr4 : IntegrableOn (fun p : ℝ × ℝ => |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2) domainD volume :=
    hdom_int (h1a.mul (h3m.pow_const 2)) (hprod_bdd (fun p => by rw [abs_abs]; exact h1b p) (hsq_bdd h3b))
  have hr5 : IntegrableOn (fun p : ℝ × ℝ => δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)|) domainD volume :=
    hdom_int ((h2m.pow_const 2).mul h3a) (hprod_bdd (hsq_bdd h2b) (fun p => by rw [abs_abs]; exact h3b p))
  have hr6 : IntegrableOn (fun p : ℝ × ℝ => |δ₂ p.2| * δ₃ (p.2 - p.1) ^ 2) domainD volume :=
    hdom_int (h2a.mul (h3m.pow_const 2)) (hprod_bdd (fun p => by rw [abs_abs]; exact h2b p) (hsq_bdd h3b))
  have hr7 : IntegrableOn (fun p : ℝ × ℝ => |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|) domainD volume := by
    have h123m : Measurable (fun p : ℝ × ℝ => |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|) :=
      continuous_abs.measurable.comp ((h1m.mul h2m).mul h3m)
    exact hdom_int h123m (B := 1) (fun p => by rw [abs_abs]; exact hprod_bdd (hprod_bdd h1b h2b) h3b p)
  have hQ_int : IntegrableOn Q domainD volume :=
    (((hi12.const_mul _).add (hi13.const_mul _)).add (hi23.const_mul _)).sub
      (((((((hr1.add hr2).add hr3).add hr4).add hr5).add hr6).add hr7).const_mul L₂)
  have hQ_le_R : ∀ p : ℝ × ℝ, Q p ≤ R p := fun p => by
    have ht := smoothArcL_separated_taylor hε ha₁ ha₂ ha₃ (hA₁ p.1) (hA₂ p.2) (hA₃ (p.2 - p.1))
    dsimp only [Q, R, L₂, δ₁, δ₂, δ₃]
    dsimp only at ht
    rw [mul_assoc (d12SmoothArcL ε a₁ a₂ a₃), mul_assoc (d13SmoothArcL ε a₁ a₂ a₃),
      mul_assoc (d23SmoothArcL ε a₁ a₂ a₃)] at ht
    exact ht
  have hint_le : ∫ p in domainD, Q p ≤ ∫ p in domainD, R p :=
    integral_mono hQ_int hR_int hQ_le_R
  have hQ_eval : ∫ p in domainD, Q p =
      d12SmoothArcL ε a₁ a₂ a₃ * (∫ p in domainD, δ₁ p.1 * δ₂ p.2) +
      d13SmoothArcL ε a₁ a₂ a₃ * (∫ p in domainD, δ₁ p.1 * δ₃ (p.2 - p.1)) +
      d23SmoothArcL ε a₁ a₂ a₃ * (∫ p in domainD, δ₂ p.2 * δ₃ (p.2 - p.1)) -
      L₂ * ((∫ p in domainD, δ₁ p.1 ^ 2 * |δ₂ p.2|) +
            (∫ p in domainD, |δ₁ p.1| * δ₂ p.2 ^ 2) +
            (∫ p in domainD, δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)|) +
            (∫ p in domainD, |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2) +
            (∫ p in domainD, δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)|) +
            (∫ p in domainD, |δ₂ p.2| * δ₃ (p.2 - p.1) ^ 2) +
            (∫ p in domainD, |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|)) := by
    have hm12i : IntegrableOn (fun p : ℝ × ℝ => d12SmoothArcL ε a₁ a₂ a₃ * (δ₁ p.1 * δ₂ p.2)) domainD volume :=
      hi12.const_mul _
    have hm13i : IntegrableOn (fun p : ℝ × ℝ => d13SmoothArcL ε a₁ a₂ a₃ * (δ₁ p.1 * δ₃ (p.2 - p.1))) domainD volume :=
      hi13.const_mul _
    have hm23i : IntegrableOn (fun p : ℝ × ℝ => d23SmoothArcL ε a₁ a₂ a₃ * (δ₂ p.2 * δ₃ (p.2 - p.1))) domainD volume :=
      hi23.const_mul _
    have hm1213 : IntegrableOn (fun p : ℝ × ℝ =>
        d12SmoothArcL ε a₁ a₂ a₃ * (δ₁ p.1 * δ₂ p.2) +
        d13SmoothArcL ε a₁ a₂ a₃ * (δ₁ p.1 * δ₃ (p.2 - p.1))) domainD volume :=
      hm12i.add hm13i
    have h1 : IntegrableOn (fun p : ℝ × ℝ =>
        d12SmoothArcL ε a₁ a₂ a₃ * (δ₁ p.1 * δ₂ p.2) +
        d13SmoothArcL ε a₁ a₂ a₃ * (δ₁ p.1 * δ₃ (p.2 - p.1)) +
        d23SmoothArcL ε a₁ a₂ a₃ * (δ₂ p.2 * δ₃ (p.2 - p.1))) domainD volume :=
      hm1213.add hm23i
    have h12 : IntegrableOn (fun p : ℝ × ℝ => δ₁ p.1 ^ 2 * |δ₂ p.2| + |δ₁ p.1| * δ₂ p.2 ^ 2) domainD volume :=
      hr1.add hr2
    have h13 : IntegrableOn (fun p : ℝ × ℝ => δ₁ p.1 ^ 2 * |δ₂ p.2| + |δ₁ p.1| * δ₂ p.2 ^ 2 +
        δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)|) domainD volume := h12.add hr3
    have h14 : IntegrableOn (fun p : ℝ × ℝ => δ₁ p.1 ^ 2 * |δ₂ p.2| + |δ₁ p.1| * δ₂ p.2 ^ 2 +
        δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2) domainD volume := h13.add hr4
    have h15 : IntegrableOn (fun p : ℝ × ℝ => δ₁ p.1 ^ 2 * |δ₂ p.2| + |δ₁ p.1| * δ₂ p.2 ^ 2 +
        δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2 +
        δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)|) domainD volume := h14.add hr5
    have h16 : IntegrableOn (fun p : ℝ × ℝ => δ₁ p.1 ^ 2 * |δ₂ p.2| + |δ₁ p.1| * δ₂ p.2 ^ 2 +
        δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2 +
        δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₂ p.2| * δ₃ (p.2 - p.1) ^ 2) domainD volume := h15.add hr6
    have h17 : IntegrableOn (fun p : ℝ × ℝ => δ₁ p.1 ^ 2 * |δ₂ p.2| + |δ₁ p.1| * δ₂ p.2 ^ 2 +
        δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2 +
        δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₂ p.2| * δ₃ (p.2 - p.1) ^ 2 +
        |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|) domainD volume := h16.add hr7
    have h2 : IntegrableOn (fun p : ℝ × ℝ =>
        L₂ * (δ₁ p.1 ^ 2 * |δ₂ p.2| + |δ₁ p.1| * δ₂ p.2 ^ 2 +
              δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2 +
              δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₂ p.2| * δ₃ (p.2 - p.1) ^ 2 +
              |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|)) domainD volume := h17.const_mul L₂
    change ∫ p in domainD, ((d12SmoothArcL ε a₁ a₂ a₃ * (δ₁ p.1 * δ₂ p.2) +
        d13SmoothArcL ε a₁ a₂ a₃ * (δ₁ p.1 * δ₃ (p.2 - p.1)) +
        d23SmoothArcL ε a₁ a₂ a₃ * (δ₂ p.2 * δ₃ (p.2 - p.1))) -
        L₂ * (δ₁ p.1 ^ 2 * |δ₂ p.2| + |δ₁ p.1| * δ₂ p.2 ^ 2 +
              δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2 +
              δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)| + |δ₂ p.2| * δ₃ (p.2 - p.1) ^ 2 +
              |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|)) = _
    rw [integral_sub h1 h2, integral_add hm1213 hm23i, integral_add hm12i hm13i,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add h16 hr7, integral_add h15 hr6, integral_add h14 hr5,
        integral_add h13 hr4, integral_add h12 hr3, integral_add hr1 hr2]
  -- Lower bound each mixed term using |d_ij| ≤ M₂
  have hm12 : -(M₂ * ((N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2)) ≤
      d12SmoothArcL ε a₁ a₂ a₃ * (∫ p in domainD, δ₁ p.1 * δ₂ p.2) := by
    have habs : |d12SmoothArcL ε a₁ a₂ a₃ * (∫ p in domainD, δ₁ p.1 * δ₂ p.2)| ≤
        M₂ * ((N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2) := by
      rw [abs_mul]
      exact mul_le_mul (d12SmoothArcL_bound hε ha₁ ha₂ ha₃) hq12 (abs_nonneg _) hM₂0
    exact (abs_le.mp habs).1
  have hm13 : -(M₂ * ((N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2)) ≤
      d13SmoothArcL ε a₁ a₂ a₃ * (∫ p in domainD, δ₁ p.1 * δ₃ (p.2 - p.1)) := by
    have habs : |d13SmoothArcL ε a₁ a₂ a₃ * (∫ p in domainD, δ₁ p.1 * δ₃ (p.2 - p.1))| ≤
        M₂ * ((N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2) := by
      rw [abs_mul]
      exact mul_le_mul (d13SmoothArcL_bound hε ha₁ ha₂ ha₃) hq13 (abs_nonneg _) hM₂0
    exact (abs_le.mp habs).1
  have hm23 : -(M₂ * ((N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2)) ≤
      d23SmoothArcL ε a₁ a₂ a₃ * (∫ p in domainD, δ₂ p.2 * δ₃ (p.2 - p.1)) := by
    have habs : |d23SmoothArcL ε a₁ a₂ a₃ * (∫ p in domainD, δ₂ p.2 * δ₃ (p.2 - p.1))| ≤
        M₂ * ((N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2) := by
      rw [abs_mul]
      exact mul_le_mul (d23SmoothArcL_bound hε ha₁ ha₂ ha₃) hq23 (abs_nonneg _) hM₂0
    exact (abs_le.mp habs).1
  have hrem_sum : L₂ * ((∫ p in domainD, δ₁ p.1 ^ 2 * |δ₂ p.2|) +
      (∫ p in domainD, |δ₁ p.1| * δ₂ p.2 ^ 2) +
      (∫ p in domainD, δ₁ p.1 ^ 2 * |δ₃ (p.2 - p.1)|) +
      (∫ p in domainD, |δ₁ p.1| * δ₃ (p.2 - p.1) ^ 2) +
      (∫ p in domainD, δ₂ p.2 ^ 2 * |δ₃ (p.2 - p.1)|) +
      (∫ p in domainD, |δ₂ p.2| * δ₃ (p.2 - p.1) ^ 2) +
      (∫ p in domainD, |δ₁ p.1 * δ₂ p.2 * δ₃ (p.2 - p.1)|)) ≤ L₂ * (7 * (V * Real.sqrt V)) :=
    mul_le_mul_of_nonneg_left hrem_seven hL₂0
  have hQ_lb : -(3 * M₂ * ((N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2)) -
      L₂ * (7 * (V * Real.sqrt V)) ≤ ∫ p in domainD, Q p := by
    rw [hQ_eval]
    linarith only [hm12, hm13, hm23, hrem_sum]
  have hV_small := hV₀_bound V hV0 hVle
  have hcomb_V : (50 * M₂ * Real.sqrt (6 / (25 * (N₀ : ℝ))) + (700 / 3 : ℝ) * L₂ * Real.sqrt V) * V ≤
      lam * V :=
    mul_le_mul_of_nonneg_right (by linarith only [hN₀_bound, hV_small]) hV0
  change -lam * V - C₀ * S ≤ nuAvg R
  unfold nuAvg
  have hscale : (100 / 3 : ℝ) * (-(3 * M₂ * ((N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2)) -
      L₂ * (7 * (V * Real.sqrt V))) =
      -((50 * M₂ * Real.sqrt (6 / (25 * (N₀ : ℝ))) + (700 / 3 : ℝ) * L₂ * Real.sqrt V) * V) - C₀ * S := by
    dsimp [C₀]; ring
  have hmul_le : (100 / 3 : ℝ) * (∫ p in domainD, Q p) ≤ (100 / 3 : ℝ) * (∫ p in domainD, R p) :=
    mul_le_mul_of_nonneg_left hint_le (by norm_num)
  have hmul_lb : (100 / 3 : ℝ) * (-(3 * M₂ * ((N₀ : ℝ) / 2 * S + Real.sqrt (6 / (25 * (N₀ : ℝ))) * V / 2)) -
      L₂ * (7 * (V * Real.sqrt V))) ≤ (100 / 3 : ℝ) * (∫ p in domainD, Q p) :=
    mul_le_mul_of_nonneg_left hQ_lb (by norm_num)
  linarith only [hcomb_V, hscale, hmul_le, hmul_lb]

/-! ### 4. Refinement, Dyadic Weak Convergence, Compactness, and Full Eq. (3) -/

/-- Partition refinement: every `subIntervalIco N k` is the disjoint union of `m` finer
subintervals of `subIntervalIco (N * m)`. -/
lemma subIntervalIco_eq_biUnion_refine {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (k : Fin N) :
    subIntervalIco N k =
      ⋃ r : Fin m, subIntervalIco (N * m) ⟨k.1 * m + r.1, by nlinarith [k.2, r.2]⟩ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  ext u
  simp only [Set.mem_iUnion, subIntervalIco, Set.mem_Ico]
  constructor
  · intro ⟨hu1, hu2⟩
    set t : ℝ := (u + 1 / 10) * (5 * ((N * m : ℕ) : ℝ)) - ((k.1 * m : ℕ) : ℝ)
    have ht0 : 0 ≤ t := by
      dsimp [t]; push_cast
      have h1 : (k.1 : ℝ) / (5 * (N : ℝ)) ≤ u + 1 / 10 := by linarith
      have h2 : (k.1 : ℝ) ≤ (u + 1 / 10) * (5 * (N : ℝ)) :=
        (div_le_iff₀ (by positivity)).mp h1
      nlinarith
    have htm : t < (m : ℝ) := by
      dsimp [t]; push_cast
      have h1 : u + 1 / 10 < ((k.1 : ℝ) + 1) / (5 * (N : ℝ)) := by linarith
      have h2 : (u + 1 / 10) * (5 * (N : ℝ)) < (k.1 : ℝ) + 1 :=
        (lt_div_iff₀ (by positivity)).mp h1
      nlinarith
    set r : ℕ := Nat.floor t
    have hr_lt : r < m := (Nat.floor_lt ht0).mpr htm
    refine ⟨⟨r, hr_lt⟩, ?_, ?_⟩
    · have hfl : (r : ℝ) ≤ t := Nat.floor_le ht0
      have hle : ((k.1 * m + r : ℕ) : ℝ) ≤ (u + 1 / 10) * (5 * ((N * m : ℕ) : ℝ)) := by
        dsimp [t] at hfl; push_cast at hfl ⊢; linarith
      have hdiv : ((k.1 * m + r : ℕ) : ℝ) / (5 * ((N * m : ℕ) : ℝ)) ≤ u + 1 / 10 :=
        (div_le_iff₀ (by positivity)).mpr hle
      linarith
    · have hfl : t < (r : ℝ) + 1 := Nat.lt_floor_add_one t
      have hlt : (u + 1 / 10) * (5 * ((N * m : ℕ) : ℝ)) < ((k.1 * m + r : ℕ) : ℝ) + 1 := by
        dsimp [t] at hfl; push_cast at hfl ⊢; linarith
      have hdiv : u + 1 / 10 < (((k.1 * m + r : ℕ) : ℝ) + 1) / (5 * ((N * m : ℕ) : ℝ)) :=
        (lt_div_iff₀ (by positivity)).mpr hlt
      linarith
  · rintro ⟨r, h1, h2⟩
    have hlo : (k.1 : ℝ) / (5 * (N : ℝ)) ≤ ((k.1 * m + r.1 : ℕ) : ℝ) / (5 * ((N * m : ℕ) : ℝ)) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hhi : (((k.1 * m + r.1 : ℕ) : ℝ) + 1) / (5 * ((N * m : ℕ) : ℝ)) ≤
        ((k.1 : ℝ) + 1) / (5 * (N : ℝ)) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hr : (r.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.2
      nlinarith
    exact ⟨by linarith, by linarith⟩

/-- Elementary Cauchy–Schwarz on a finite sum: `(∑ i ∈ s, f i)² ≤ s.card * ∑ i ∈ s, (f i)²`. -/
private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hpt : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := fun _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Refinement inequality for `subInterval` squared integrals:
`∑_{k : Fin N} (∫_{I_k} f)² ≤ m * ∑_{j : Fin (N * m)} (∫_{J_j} f)²`. -/
lemma subInterval_sum_sq_refine {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ u, |f u| ≤ C) :
    ∑ k : Fin N, (∫ u in subInterval N k, f u) ^ 2 ≤
      (m : ℝ) * ∑ j : Fin (N * m), (∫ u in subInterval (N * m) j, f u) ^ 2 := by
  have hNm : 0 < N * m := Nat.mul_pos hN hm
  have hsplit : ∀ k : Fin N,
      ∫ u in subInterval N k, f u =
        ∑ r : Fin m, ∫ u in subInterval (N * m) ⟨k.1 * m + r.1, by nlinarith [k.2, r.2]⟩, f u := by
    intro k
    rw [← integral_subIntervalIco_eq, subIntervalIco_eq_biUnion_refine hN hm k]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
        (fun r : Fin m => subIntervalIco (N * m) ⟨k.1 * m + r.1, by nlinarith [k.2, r.2]⟩) := by
      intro r₁ _ r₂ _ hne
      refine pairwiseDisjoint_subIntervalIco hNm (Set.mem_univ _) (Set.mem_univ _) ?_
      intro heq
      apply hne
      have hval : k.1 * m + r₁.1 = k.1 * m + r₂.1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    have hmeas : ∀ r ∈ (Finset.univ : Finset (Fin m)),
        MeasurableSet (subIntervalIco (N * m) ⟨k.1 * m + r.1, by nlinarith [k.2, r.2]⟩) :=
      fun _ _ => measurableSet_subIntervalIco _ _
    have hint : ∀ r ∈ (Finset.univ : Finset (Fin m)),
        IntegrableOn f (subIntervalIco (N * m) ⟨k.1 * m + r.1, by nlinarith [k.2, r.2]⟩) volume :=
      fun r _ => integrableOn_of_measurable_bounded (measurableSet_subIntervalIco _ _)
        (by rw [volume_subIntervalIco hNm]; exact ENNReal.ofReal_lt_top) hf (fun u _ => hfb u)
    have hunion : (⋃ r : Fin m, subIntervalIco (N * m) ⟨k.1 * m + r.1, by nlinarith [k.2, r.2]⟩) =
        ⋃ r ∈ (Finset.univ : Finset (Fin m)),
          subIntervalIco (N * m) ⟨k.1 * m + r.1, by nlinarith [k.2, r.2]⟩ := by simp
    rw [hunion, integral_biUnion_finset Finset.univ hmeas hdisj hint]
    refine Finset.sum_congr rfl fun r _ => integral_subIntervalIco_eq _ _ _
  calc ∑ k : Fin N, (∫ u in subInterval N k, f u) ^ 2
      = ∑ k : Fin N, (∑ r : Fin m,
          ∫ u in subInterval (N * m) ⟨k.1 * m + r.1, by nlinarith [k.2, r.2]⟩, f u) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => by rw [hsplit k]
    _ ≤ ∑ k : Fin N, (m : ℝ) * ∑ r : Fin m,
          (∫ u in subInterval (N * m) ⟨k.1 * m + r.1, by nlinarith [k.2, r.2]⟩, f u) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin m))
          (fun r : Fin m => ∫ u in subInterval (N * m) ⟨k.1 * m + r.1, by nlinarith [k.2, r.2]⟩, f u)
        simpa [Finset.card_univ, Fintype.card_fin] using hcs
    _ = (m : ℝ) * ∑ k : Fin N, ∑ r : Fin m,
          (∫ u in subInterval (N * m) ⟨k.1 * m + r.1, by nlinarith [k.2, r.2]⟩, f u) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (m : ℝ) * ∑ j : Fin (N * m), (∫ u in subInterval (N * m) j, f u) ^ 2 := by
        congr 1
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_equiv
          ⟨fun p : Fin N × Fin m => ⟨p.1.1 * m + p.2.1, by nlinarith [p.1.2, p.2.2]⟩,
           fun j : Fin (N * m) => (⟨j.1 / m, Nat.div_lt_of_lt_mul (mul_comm N m ▸ j.2)⟩,
                                   ⟨j.1 % m, Nat.mod_lt j.1 hm⟩),
           fun ⟨k, r⟩ => Prod.ext
             (Fin.ext (by
               dsimp
               rw [mul_comm k.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]))
             (Fin.ext (by
               dsimp
               rw [mul_comm k.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2])),
           fun j => Fin.ext (by
             dsimp
             rw [mul_comm (j.1 / m) m, Nat.div_add_mod])⟩
          (fun _ => by simp) (fun _ _ => rfl)

/-- If dyadic `subInterval` averages of `A_n - a_n` tend to `0` and `a_n → a*`,
then `∫_{[p,q]} A_n → (q - p) * a*` for every `[p, q] ⊆ [-1/10, 1/10]`. -/
lemma tendsto_integral_Icc_of_dyadic {N₀ : ℕ} (hN₀ : 0 < N₀)
    {A_n : ℕ → ℝ → ℝ} {a_n : ℕ → ℝ} {aStar : ℝ}
    (hAm : ∀ n, Measurable (A_n n))
    (hAb : ∀ n u, A_n n u ∈ Icc (0 : ℝ) 1)
    (hab : ∀ n, a_n n ∈ Icc (0 : ℝ) 1)
    (ha_lim : Tendsto a_n atTop (nhds aStar))
    (hdyad : ∀ (m : ℕ) (k : Fin (N₀ * 2 ^ m)),
      Tendsto (fun n => ∫ u in subInterval (N₀ * 2 ^ m) k, (A_n n u - a_n n)) atTop (nhds 0))
    {p q : ℝ} (hp : -(1 : ℝ) / 10 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 10) :
    Tendsto (fun n => ∫ u in Set.Icc p q, A_n n u) atTop (nhds ((q - p) * aStar)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose dyadic level m with 2 / (5 * N₀ * 2^m) < η / 3
  let m : ℕ := Nat.floor (6 / η) + 1
  let M : ℕ := N₀ * 2 ^ m
  have hM : 0 < M := Nat.mul_pos hN₀ (pow_pos (by norm_num) m)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_large : 2 / (5 * (M : ℝ)) < η / 3 := by
    have h2m : m < 2 ^ m := Nat.lt_two_pow_self
    have hm_gt : 6 / η < (m : ℝ) := by
      dsimp [m]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have hM_ge : (m : ℝ) < (M : ℝ) := by
      have h1 : m < N₀ * 2 ^ m := lt_of_lt_of_le h2m (Nat.le_mul_of_pos_left _ hN₀)
      exact_mod_cast h1
    have h6M : 6 / η < (M : ℝ) := hm_gt.trans hM_ge
    rw [div_lt_iff₀ hη] at h6M
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- Finset J of cells inside Icc p q
  let J : Finset (Fin M) := Finset.univ.filter (fun k : Fin M =>
    p ≤ -(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ)) ∧
    -(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (M : ℝ)) ≤ q)
  let U : Set ℝ := ⋃ k ∈ J, subIntervalIco M k
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion J fun k _ => measurableSet_subIntervalIco M k
  have hU_sub : U ⊆ Set.Icc p q := by
    intro u hu
    simp only [U, Set.mem_iUnion] at hu
    rcases hu with ⟨k, hk, huk⟩
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨hk.1.trans huk.1, (le_of_lt huk.2).trans hk.2⟩
  -- Bound volume ((Icc p q) \ U) ≤ 2 / (5 M)
  have hdiff_sub : Set.Icc p q \ U ⊆
      Set.Icc p (p + 1 / (5 * (M : ℝ))) ∪ Set.Icc (q - 1 / (5 * (M : ℝ))) q ∪ {(1 : ℝ) / 10} := by
    intro u ⟨hu_pq, hu_notU⟩
    by_cases hu_end : u = 1 / 10
    · exact Or.inr hu_end
    · left
      have hu_ico : u ∈ Set.Ico (-(1 : ℝ) / 10) (1 / 10) :=
        ⟨hp.trans hu_pq.1, lt_of_le_of_ne (hu_pq.2.trans hq) hu_end⟩
      rw [← iUnion_subIntervalIco hM] at hu_ico
      obtain ⟨k, huk⟩ := Set.mem_iUnion.mp hu_ico
      have hk_notJ : k ∉ J := fun hkJ => hu_notU (Set.mem_biUnion hkJ huk)
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hk_notJ
      rcases hk_notJ with hlt | hgt
      · left
        refine ⟨hu_pq.1, ?_⟩
        have hstep : (-(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (M : ℝ))) -
            (-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ))) = 1 / (5 * (M : ℝ)) := by ring
        linarith [huk.2]
      · right
        refine ⟨?_, hu_pq.2⟩
        have hstep : (-(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (M : ℝ))) -
            (-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ))) = 1 / (5 * (M : ℝ)) := by ring
        linarith [huk.1]
  have hvol_diff : (volume (Set.Icc p q \ U)).toReal ≤ 2 / (5 * (M : ℝ)) := by
    have h1 : volume (Set.Icc p q \ U) ≤
        volume (Set.Icc p (p + 1 / (5 * (M : ℝ)))) + volume (Set.Icc (q - 1 / (5 * (M : ℝ))) q) +
        volume ({(1 : ℝ) / 10} : Set ℝ) := by
      calc volume (Set.Icc p q \ U)
          ≤ volume ((Set.Icc p (p + 1 / (5 * (M : ℝ))) ∪ Set.Icc (q - 1 / (5 * (M : ℝ))) q) ∪
              {(1 : ℝ) / 10}) := measure_mono hdiff_sub
        _ ≤ volume (Set.Icc p (p + 1 / (5 * (M : ℝ))) ∪ Set.Icc (q - 1 / (5 * (M : ℝ))) q) +
              volume ({(1 : ℝ) / 10} : Set ℝ) := measure_union_le _ _
        _ ≤ volume (Set.Icc p (p + 1 / (5 * (M : ℝ)))) + volume (Set.Icc (q - 1 / (5 * (M : ℝ))) q) +
              volume ({(1 : ℝ) / 10} : Set ℝ) := by gcongr; exact measure_union_le _ _
    have h2 : volume (Set.Icc p (p + 1 / (5 * (M : ℝ)))) + volume (Set.Icc (q - 1 / (5 * (M : ℝ))) q) +
        volume ({(1 : ℝ) / 10} : Set ℝ) = ENNReal.ofReal (2 / (5 * (M : ℝ))) := by
      have hp1 : 0 ≤ p + 1 / (5 * (M : ℝ)) - p := by
        rw [show p + 1 / (5 * (M : ℝ)) - p = 1 / (5 * (M : ℝ)) by ring]; positivity
      have hq1 : 0 ≤ q - (q - 1 / (5 * (M : ℝ))) := by
        rw [show q - (q - 1 / (5 * (M : ℝ))) = 1 / (5 * (M : ℝ)) by ring]; positivity
      rw [Real.volume_Icc, Real.volume_Icc, Real.volume_singleton, add_zero,
        ← ENNReal.ofReal_add hp1 hq1]
      congr 1; ring
    rw [h2] at h1
    calc (volume (Set.Icc p q \ U)).toReal
        ≤ (ENNReal.ofReal (2 / (5 * (M : ℝ)))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h1
      _ = 2 / (5 * (M : ℝ)) := ENNReal.toReal_ofReal (by positivity)
  -- Dyadic sum converges to 0 and (q - p) * a_n → (q - p) * aStar
  have hsum_lim : Tendsto (fun n => ∑ k ∈ J, ∫ u in subInterval M k, (A_n n u - a_n n)) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _k ∈ J, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finsetSum J fun k _ => hdyad m k
  have ha_scaled : Tendsto (fun n => (q - p) * a_n n) atTop (nhds ((q - p) * aStar)) :=
    ha_lim.const_mul (q - p)
  rw [Metric.tendsto_atTop] at hsum_lim ha_scaled
  obtain ⟨N₁, hN₁⟩ := hsum_lim (η / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := ha_scaled (η / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hn1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have hn2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero] at hn1
  rw [Real.dist_eq] at hn2
  have hdiff_bdd : ∀ u, |A_n n u - a_n n| ≤ 1 := fun u =>
    abs_le.mpr ⟨by linarith [(hAb n u).1, (hab n).2], by linarith [(hAb n u).2, (hab n).1]⟩
  have hIcc_lt : volume (Set.Icc p q) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hAn_int : IntegrableOn (A_n n) (Set.Icc p q) volume :=
    integrableOn_of_measurable_bounded measurableSet_Icc hIcc_lt (hAm n) (C := 1)
      (fun u _ => abs_le.mpr ⟨by linarith [(hAb n u).1], (hAb n u).2⟩)
  have han_int : IntegrableOn (fun _ : ℝ => a_n n) (Set.Icc p q) volume :=
    integrableOn_const hIcc_lt.ne
  have hsub_int : IntegrableOn (fun u => A_n n u - a_n n) (Set.Icc p q) volume :=
    hAn_int.sub han_int
  -- Split ∫_{Icc p q} (A_n - a_n) = ∫_U (A_n - a_n) + ∫_{(Icc p q) \ U} (A_n - a_n)
  have hU_split : ∫ u in Set.Icc p q, (A_n n u - a_n n) =
      (∑ k ∈ J, ∫ u in subInterval M k, (A_n n u - a_n n)) +
      ∫ u in Set.Icc p q \ U, (A_n n u - a_n n) := by
    have hunion_eq : U ∪ (Set.Icc p q \ U) = Set.Icc p q := Set.union_sdiff_cancel hU_sub
    have hdisj_U : Disjoint U (Set.Icc p q \ U) := disjoint_sdiff_self_right
    have h1 : ∫ u in Set.Icc p q, (A_n n u - a_n n) =
        (∫ u in U, (A_n n u - a_n n)) + ∫ u in Set.Icc p q \ U, (A_n n u - a_n n) := by
      conv_lhs => rw [← hunion_eq]
      exact setIntegral_union hdisj_U (measurableSet_Icc.diff hU_meas)
        (hsub_int.mono_set hU_sub) (hsub_int.mono_set Set.sdiff_subset)
    rw [h1]
    congr 1
    have hdisj_J : Set.PairwiseDisjoint (J : Set (Fin M)) (subIntervalIco M) :=
      fun j _ k _ hjk => pairwiseDisjoint_subIntervalIco hM (Set.mem_univ j) (Set.mem_univ k) hjk
    have hint_J : ∀ k ∈ J, IntegrableOn (fun u => A_n n u - a_n n) (subIntervalIco M k) volume :=
      fun k hk => hsub_int.mono_set
        ((Set.subset_biUnion_of_mem (u := fun k => subIntervalIco M k) (Finset.mem_coe.mpr hk)).trans hU_sub)
    rw [integral_biUnion_finset J (fun k _ => measurableSet_subIntervalIco M k) hdisj_J hint_J]
    exact Finset.sum_congr rfl fun k _ => integral_subIntervalIco_eq M k _
  have htail : |∫ u in Set.Icc p q \ U, (A_n n u - a_n n)| ≤ 2 / (5 * (M : ℝ)) := by
    have hdiff_lt : volume (Set.Icc p q \ U) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) hIcc_lt
    calc |∫ u in Set.Icc p q \ U, (A_n n u - a_n n)|
        ≤ ∫ u in Set.Icc p q \ U, |A_n n u - a_n n| := abs_integral_le_integral_abs
      _ ≤ ∫ _u in Set.Icc p q \ U, (1 : ℝ) :=
          integral_mono ((hsub_int.mono_set Set.sdiff_subset).abs)
            (integrableOn_const hdiff_lt.ne) hdiff_bdd
      _ = (volume (Set.Icc p q \ U)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      _ ≤ 2 / (5 * (M : ℝ)) := hvol_diff
  have hconst_int : ∫ _u in Set.Icc p q, a_n n = (q - p) * a_n n := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
  rw [show (∫ u in Set.Icc p q, A_n n u) - (q - p) * aStar =
      (∫ u in Set.Icc p q, (A_n n u - a_n n)) + ((q - p) * a_n n - (q - p) * aStar) by
        rw [integral_sub hAn_int han_int, hconst_int]; ring]
  rw [hU_split]
  have t1 := abs_add_le
    ((∑ k ∈ J, ∫ u in subInterval M k, (A_n n u - a_n n)) +
     ∫ u in Set.Icc p q \ U, (A_n n u - a_n n)) ((q - p) * a_n n - (q - p) * aStar)
  have t2 := abs_add_le (∑ k ∈ J, ∫ u in subInterval M k, (A_n n u - a_n n))
    (∫ u in Set.Icc p q \ U, (A_n n u - a_n n))
  linarith only [t1, t2, hn1, hn2, htail, hM_large]

/-- If dyadic `subInterval` averages of `A_n - a_n` tend to `0`, then the marginal linear integral
`∫_I (1/5 - |u|) (A_n u - a_n) → 0`. -/
lemma tendsto_integral_weight_sub {N₀ : ℕ} (hN₀ : 0 < N₀)
    {A_n : ℕ → ℝ → ℝ} {a_n : ℕ → ℝ}
    (hAm : ∀ n, Measurable (A_n n))
    (hAb : ∀ n u, A_n n u ∈ Icc (0 : ℝ) 1)
    (hab : ∀ n, a_n n ∈ Icc (0 : ℝ) 1)
    (hdyad : ∀ (m : ℕ) (k : Fin (N₀ * 2 ^ m)),
      Tendsto (fun n => ∫ u in subInterval (N₀ * 2 ^ m) k, (A_n n u - a_n n)) atTop (nhds 0)) :
    Tendsto (fun n => ∫ u in intervalI, (1 / 5 - |u|) * (A_n n u - a_n n)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let m : ℕ := Nat.floor (1 / η) + 1
  let M : ℕ := N₀ * 2 ^ m
  have hM : 0 < M := Nat.mul_pos hN₀ (pow_pos (by norm_num) m)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_large : 1 / (25 * (M : ℝ)) < η / 2 := by
    have h2m : m < 2 ^ m := Nat.lt_two_pow_self
    have hm_gt : 1 / η < (m : ℝ) := by
      dsimp [m]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have hM_ge : (m : ℝ) < (M : ℝ) := by
      have h1 : m < N₀ * 2 ^ m := lt_of_lt_of_le h2m (Nat.le_mul_of_pos_left _ hN₀)
      exact_mod_cast h1
    have h1M : 1 / η < (M : ℝ) := hm_gt.trans hM_ge
    rw [div_lt_iff₀ hη] at h1M
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let w_k (k : Fin M) : ℝ := 1 / 5 - |-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ))|
  have hsum_lim : Tendsto (fun n => ∑ k : Fin M, w_k k *
      ∫ u in subInterval M k, (A_n n u - a_n n)) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _k : Fin M, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun k _ => ?_
    simpa [mul_zero] using (hdyad m k).const_mul (w_k k)
  rw [Metric.tendsto_atTop] at hsum_lim
  obtain ⟨N₁, hN₁⟩ := hsum_lim (η / 2) (by positivity)
  refine ⟨N₁, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hn1 := hN₁ n hn
  rw [Real.dist_eq, sub_zero] at hn1
  have hdiff_bdd : ∀ u, |A_n n u - a_n n| ≤ 1 := fun u =>
    abs_le.mpr ⟨by linarith [(hAb n u).1, (hab n).2], by linarith [(hAb n u).2, (hab n).1]⟩
  have hIco_eq : (volume.restrict intervalI) = volume.restrict (Set.Ico (-(1 : ℝ) / 10) (1 / 10)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ico
  have hf_int : IntegrableOn (fun u => (1 / 5 - |u|) * (A_n n u - a_n n))
      (Set.Ico (-(1 : ℝ) / 10) (1 / 10)) volume := by
    have hIco_lt : volume (Set.Ico (-(1 : ℝ) / 10) (1 / 10)) < ⊤ := by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    refine integrableOn_of_measurable_bounded measurableSet_Ico hIco_lt
      ((measurable_const.sub continuous_abs.measurable).mul ((hAm n).sub measurable_const))
      (C := 1) fun u hu => ?_
    rw [abs_mul]
    have hw : abs (1 / 5 - |u|) ≤ 1 := by
      have huabs : |u| ≤ 1 / 10 := abs_le.mpr ⟨by linarith [hu.1], le_of_lt hu.2⟩
      exact abs_le.mpr ⟨by linarith, by linarith [abs_nonneg u]⟩
    calc abs (1 / 5 - |u|) * |A_n n u - a_n n| ≤ 1 * 1 :=
          mul_le_mul hw (hdiff_bdd u) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsplit : ∫ u in intervalI, (1 / 5 - |u|) * (A_n n u - a_n n) =
      ∑ k : Fin M, ∫ u in subIntervalIco M k, (1 / 5 - |u|) * (A_n n u - a_n n) := by
    rw [hIco_eq, ← iUnion_subIntervalIco hM]
    have hunion : (⋃ k : Fin M, subIntervalIco M k) =
        ⋃ k ∈ (Finset.univ : Finset (Fin M)), subIntervalIco M k := by simp
    rw [hunion]
    exact integral_biUnion_finset Finset.univ
      (fun k _ => measurableSet_subIntervalIco M k)
      (fun j _ k _ hjk => pairwiseDisjoint_subIntervalIco hM (Set.mem_univ j) (Set.mem_univ k) hjk)
      (fun k _ => hf_int.mono_set (by rw [← iUnion_subIntervalIco hM]; exact Set.subset_iUnion _ k))
  have hstep_err : |(∫ u in intervalI, (1 / 5 - |u|) * (A_n n u - a_n n)) -
      ∑ k : Fin M, w_k k * ∫ u in subInterval M k, (A_n n u - a_n n)| ≤ 1 / (25 * (M : ℝ)) := by
    rw [hsplit]
    have hsub_sum : (∑ k : Fin M, ∫ u in subIntervalIco M k, (1 / 5 - |u|) * (A_n n u - a_n n)) -
        (∑ k : Fin M, w_k k * ∫ u in subInterval M k, (A_n n u - a_n n)) =
        ∑ k : Fin M, ∫ u in subIntervalIco M k, ((1 / 5 - |u|) - w_k k) * (A_n n u - a_n n) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← integral_subIntervalIco_eq M k, ← integral_const_mul]
      have hint1 : IntegrableOn (fun u => (1 / 5 - |u|) * (A_n n u - a_n n)) (subIntervalIco M k) volume :=
        hf_int.mono_set (by rw [← iUnion_subIntervalIco hM]; exact Set.subset_iUnion _ k)
      have hint2 : IntegrableOn (fun u => w_k k * (A_n n u - a_n n)) (subIntervalIco M k) volume :=
        (integrableOn_of_measurable_bounded (measurableSet_subIntervalIco M k)
          (by rw [volume_subIntervalIco hM]; exact ENNReal.ofReal_lt_top)
          ((hAm n).sub measurable_const) (C := 1) (fun u _ => hdiff_bdd u)).const_mul (w_k k)
      rw [← integral_sub hint1 hint2]
      congr 1; ext u; ring
    rw [hsub_sum]
    calc |∑ k : Fin M, ∫ u in subIntervalIco M k, ((1 / 5 - |u|) - w_k k) * (A_n n u - a_n n)|
        ≤ ∑ k : Fin M, |∫ u in subIntervalIco M k, ((1 / 5 - |u|) - w_k k) * (A_n n u - a_n n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin M, (1 / (5 * (M : ℝ))) * (1 / (5 * (M : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hvol_lt : volume (subIntervalIco M k) < ⊤ := by
            rw [volume_subIntervalIco hM]; exact ENNReal.ofReal_lt_top
          have hint_k : IntegrableOn (fun u => ((1 / 5 - |u|) - w_k k) * (A_n n u - a_n n))
              (subIntervalIco M k) volume := by
            refine integrableOn_of_measurable_bounded (measurableSet_subIntervalIco M k) hvol_lt
              (((measurable_const.sub continuous_abs.measurable).sub measurable_const).mul
                ((hAm n).sub measurable_const)) (C := 1 / (5 * (M : ℝ))) fun u hu => ?_
            rw [abs_mul]
            have hlip : |(1 / 5 - |u|) - w_k k| ≤ 1 / (5 * (M : ℝ)) := by
              dsimp [w_k]
              have hsub_eq : (1 / 5 - |u|) - (1 / 5 - |-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ))|) =
                  |-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ))| - |u| := by ring
              rw [hsub_eq]
              have habs_le := abs_abs_sub_abs_le_abs_sub
                (-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ))) u
              have hdist : |-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ)) - u| ≤ 1 / (5 * (M : ℝ)) := by
                rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.1])]
                have hstep : (-(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (M : ℝ))) -
                    (-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ))) = 1 / (5 * (M : ℝ)) := by ring
                linarith [hu.2]
              exact habs_le.trans hdist
            calc |(1 / 5 - |u|) - w_k k| * |A_n n u - a_n n|
                ≤ (1 / (5 * (M : ℝ))) * 1 :=
                  mul_le_mul hlip (hdiff_bdd u) (abs_nonneg _) (by positivity)
              _ = 1 / (5 * (M : ℝ)) := mul_one _
          calc |∫ u in subIntervalIco M k, ((1 / 5 - |u|) - w_k k) * (A_n n u - a_n n)|
              ≤ ∫ u in subIntervalIco M k, |((1 / 5 - |u|) - w_k k) * (A_n n u - a_n n)| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _u in subIntervalIco M k, (1 / (5 * (M : ℝ))) := by
                refine setIntegral_mono_on hint_k.abs (integrableOn_const hvol_lt.ne)
                  (measurableSet_subIntervalIco M k) fun u hu => ?_
                rw [abs_mul]
                have hlip : |(1 / 5 - |u|) - w_k k| ≤ 1 / (5 * (M : ℝ)) := by
                  dsimp [w_k]
                  have hsub_eq : (1 / 5 - |u|) - (1 / 5 - |-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ))|) =
                      |-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ))| - |u| := by ring
                  rw [hsub_eq]
                  have habs_le := abs_abs_sub_abs_le_abs_sub
                    (-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ))) u
                  have hdist : |-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ)) - u| ≤ 1 / (5 * (M : ℝ)) := by
                    rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.1])]
                    have hstep : (-(1 : ℝ) / 10 + ((k.1 : ℝ) + 1) / (5 * (M : ℝ))) -
                        (-(1 : ℝ) / 10 + (k.1 : ℝ) / (5 * (M : ℝ))) = 1 / (5 * (M : ℝ)) := by ring
                    linarith [hu.2]
                  exact habs_le.trans hdist
                calc |(1 / 5 - |u|) - w_k k| * |A_n n u - a_n n|
                    ≤ (1 / (5 * (M : ℝ))) * 1 :=
                      mul_le_mul hlip (hdiff_bdd u) (abs_nonneg _) (by positivity)
                  _ = 1 / (5 * (M : ℝ)) := mul_one _
            _ = (1 / (5 * (M : ℝ))) * (1 / (5 * (M : ℝ))) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, volume_subIntervalIco hM,
                  ENNReal.toReal_ofReal (by positivity)]
      _ = 1 / (25 * (M : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hMpos.ne']; ring
  have htri := abs_add_le
    ((∫ u in intervalI, (1 / 5 - |u|) * (A_n n u - a_n n)) -
      ∑ k : Fin M, w_k k * ∫ u in subInterval M k, (A_n n u - a_n n))
    (∑ k : Fin M, w_k k * ∫ u in subInterval M k, (A_n n u - a_n n))
  have hadd : ((∫ u in intervalI, (1 / 5 - |u|) * (A_n n u - a_n n)) -
      ∑ k : Fin M, w_k k * ∫ u in subInterval M k, (A_n n u - a_n n)) +
      (∑ k : Fin M, w_k k * ∫ u in subInterval M k, (A_n n u - a_n n)) =
      ∫ u in intervalI, (1 / 5 - |u|) * (A_n n u - a_n n) := by ring
  rw [hadd] at htri
  linarith only [htri, hstep_err, hn1, hM_large]

private lemma sum_subInterval_congr {N₁ N₂ : ℕ} (h : N₁ = N₂) (f : ℝ → ℝ) :
    ∑ j : Fin N₁, (∫ u in subInterval N₁ j, f u) ^ 2 =
      ∑ j : Fin N₂, (∫ u in subInterval N₂ j, f u) ^ 2 := by
  subst h; rfl

private lemma tendsto_comp_triple {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f)
    {u v w : ℕ → ℝ} {a b c : ℝ}
    (hu : Tendsto u atTop (nhds a)) (hv : Tendsto v atTop (nhds b)) (hw : Tendsto w atTop (nhds c)) :
    Tendsto (fun n => f (u n, v n, w n)) atTop (nhds (f (a, b, c))) :=
  hf.continuousAt.tendsto.comp (hu.prodMk_nhds (hv.prodMk_nhds hw))

/-- Full Part I, Eq. (3) relative error bound. -/
theorem eq3_relative_error {ε lam : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hlam : 0 < lam) (hEq2 : Eq2SmoothProp ε) :
    ∃ (N : ℕ) (C : ℝ), 0 < N ∧ 0 ≤ C ∧
      ∀ (A₁ A₂ A₃ : ℝ → ℝ) (a₁ a₂ a₃ : ℝ),
        Measurable A₁ → Measurable A₂ → Measurable A₃ →
        (∀ u, A₁ u ∈ Set.Icc (0 : ℝ) 1) →
        (∀ u, A₂ u ∈ Set.Icc (0 : ℝ) 1) →
        (∀ u, A₃ u ∈ Set.Icc (0 : ℝ) 1) →
        a₁ ∈ Set.Icc (0 : ℝ) 1 → a₂ ∈ Set.Icc (0 : ℝ) 1 → a₃ ∈ Set.Icc (0 : ℝ) 1 →
        -lam * ((∫ u in intervalI, (A₁ u - a₁) ^ 2) +
                (∫ u in intervalI, (A₂ u - a₂) ^ 2) +
                (∫ u in intervalI, (A₃ u - a₃) ^ 2))
        - C * ∑ k : Fin N, ((∫ u in subInterval N k, (A₁ u - a₁)) ^ 2 +
                            (∫ u in subInterval N k, (A₂ u - a₂)) ^ 2 +
                            (∫ u in subInterval N k, (A₃ u - a₃)) ^ 2)
        ≤ nuAvg (fun p =>
            Graham.TriangleMotion.smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1))
            - Graham.TriangleMotion.smoothArcL ε a₁ a₂ a₃
            - d1SmoothArcL ε a₁ a₂ a₃ * (A₁ p.1 - a₁)
            - d2SmoothArcL ε a₁ a₂ a₃ * (A₂ p.2 - a₂)
            - d3SmoothArcL ε a₁ a₂ a₃ * (A₃ (p.2 - p.1) - a₃)) := by
  have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  have hεc : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hε01.1, le_of_lt hε01.2⟩
  obtain ⟨N₀, C₀, V₀, hN₀, hC₀, hV₀, hsmall⟩ := eq3_small_V hε01 hlam
  by_contra hcontra
  push Not at hcontra
  -- For each n : ℕ, test N_n = N₀ * 2^n and C_n = (C₀ + n) * 2^n
  let Nseq (n : ℕ) : ℕ := N₀ * 2 ^ n
  let Cseq (n : ℕ) : ℝ := (C₀ + (n : ℝ)) * (2 : ℝ) ^ n
  have hNseq_pos (n : ℕ) : 0 < Nseq n := Nat.mul_pos hN₀ (pow_pos (by norm_num) n)
  have hCseq_nn (n : ℕ) : 0 ≤ Cseq n := by dsimp [Cseq]; positivity
  -- Extract a sequence of counterexamples
  have hex : ∀ n : ℕ, ∃ (A₁ A₂ A₃ : ℝ → ℝ) (a₁ a₂ a₃ : ℝ),
      Measurable A₁ ∧ Measurable A₂ ∧ Measurable A₃ ∧
      (∀ u, A₁ u ∈ Icc (0 : ℝ) 1) ∧ (∀ u, A₂ u ∈ Icc (0 : ℝ) 1) ∧ (∀ u, A₃ u ∈ Icc (0 : ℝ) 1) ∧
      a₁ ∈ Icc (0 : ℝ) 1 ∧ a₂ ∈ Icc (0 : ℝ) 1 ∧ a₃ ∈ Icc (0 : ℝ) 1 ∧
      nuAvg (fun p =>
        smoothArcL ε (A₁ p.1) (A₂ p.2) (A₃ (p.2 - p.1))
        - smoothArcL ε a₁ a₂ a₃
        - d1SmoothArcL ε a₁ a₂ a₃ * (A₁ p.1 - a₁)
        - d2SmoothArcL ε a₁ a₂ a₃ * (A₂ p.2 - a₂)
        - d3SmoothArcL ε a₁ a₂ a₃ * (A₃ (p.2 - p.1) - a₃)) <
      -lam * ((∫ u in intervalI, (A₁ u - a₁) ^ 2) +
              (∫ u in intervalI, (A₂ u - a₂) ^ 2) +
              (∫ u in intervalI, (A₃ u - a₃) ^ 2))
      - Cseq n * ∑ k : Fin (Nseq n), ((∫ u in subInterval (Nseq n) k, (A₁ u - a₁)) ^ 2 +
                                       (∫ u in subInterval (Nseq n) k, (A₂ u - a₂)) ^ 2 +
                                       (∫ u in subInterval (Nseq n) k, (A₃ u - a₃)) ^ 2) := by
    intro n
    obtain ⟨A₁, A₂, A₃, a₁, a₂, a₃, h1, h2, h3, h4, h5, h6, h7, h8, h9, hlt⟩ :=
      hcontra (Nseq n) (Cseq n) (hNseq_pos n) (hCseq_nn n)
    exact ⟨A₁, A₂, A₃, a₁, a₂, a₃, h1, h2, h3, h4, h5, h6, h7, h8, h9, hlt⟩
  choose A₁ A₂ A₃ a₁ a₂ a₃ hA₁m hA₂m hA₃m hA₁ hA₂ hA₃ ha₁ ha₂ ha₃ hlt using hex
  -- Define shorthands for V, S_m, and nuAvg(remainder) at step n
  let Vseq (n : ℕ) : ℝ :=
    (∫ u in intervalI, (A₁ n u - a₁ n) ^ 2) +
    (∫ u in intervalI, (A₂ n u - a₂ n) ^ 2) +
    (∫ u in intervalI, (A₃ n u - a₃ n) ^ 2)
  let Sseq (m n : ℕ) : ℝ :=
    ∑ k : Fin (Nseq m), ((∫ u in subInterval (Nseq m) k, (A₁ n u - a₁ n)) ^ 2 +
                          (∫ u in subInterval (Nseq m) k, (A₂ n u - a₂ n)) ^ 2 +
                          (∫ u in subInterval (Nseq m) k, (A₃ n u - a₃ n)) ^ 2)
  let Rseq (n : ℕ) : ℝ := nuAvg (fun p =>
    smoothArcL ε (A₁ n p.1) (A₂ n p.2) (A₃ n (p.2 - p.1))
    - smoothArcL ε (a₁ n) (a₂ n) (a₃ n)
    - d1SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₁ n p.1 - a₁ n)
    - d2SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₂ n p.2 - a₂ n)
    - d3SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₃ n (p.2 - p.1) - a₃ n))
  let Lseq (n : ℕ) : ℝ := nuAvg (fun p =>
    smoothArcL ε (A₁ n p.1) (A₂ n p.2) (A₃ n (p.2 - p.1)))
  -- Refinement inequality: for m ≤ n, Sseq m k ≤ 2^(n - m) * Sseq n k
  have hS_refine (m n k : ℕ) (hmn : m ≤ n) :
      Sseq m k ≤ (2 : ℝ) ^ (n - m) * Sseq n k := by
    have hpow : Nseq n = Nseq m * 2 ^ (n - m) := by
      dsimp [Nseq]
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmn]
    have hpos_pow : 0 < 2 ^ (n - m) := pow_pos (by norm_num) _
    have hdiff_bdd1 : ∀ u, |A₁ k u - a₁ k| ≤ 1 := fun u =>
      abs_le.mpr ⟨by linarith [(hA₁ k u).1, (ha₁ k).2], by linarith [(hA₁ k u).2, (ha₁ k).1]⟩
    have hdiff_bdd2 : ∀ u, |A₂ k u - a₂ k| ≤ 1 := fun u =>
      abs_le.mpr ⟨by linarith [(hA₂ k u).1, (ha₂ k).2], by linarith [(hA₂ k u).2, (ha₂ k).1]⟩
    have hdiff_bdd3 : ∀ u, |A₃ k u - a₃ k| ≤ 1 := fun u =>
      abs_le.mpr ⟨by linarith [(hA₃ k u).1, (ha₃ k).2], by linarith [(hA₃ k u).2, (ha₃ k).1]⟩
    have hr1 := subInterval_sum_sq_refine (hNseq_pos m) hpos_pow (f := fun u => A₁ k u - a₁ k)
      ((hA₁m k).sub measurable_const) hdiff_bdd1
    have hr2 := subInterval_sum_sq_refine (hNseq_pos m) hpos_pow (f := fun u => A₂ k u - a₂ k)
      ((hA₂m k).sub measurable_const) hdiff_bdd2
    have hr3 := subInterval_sum_sq_refine (hNseq_pos m) hpos_pow (f := fun u => A₃ k u - a₃ k)
      ((hA₃m k).sub measurable_const) hdiff_bdd3
    have hcast : ((2 ^ (n - m) : ℕ) : ℝ) = (2 : ℝ) ^ (n - m) := by push_cast; rfl
    rw [hcast] at hr1 hr2 hr3
    rw [sum_subInterval_congr hpow.symm] at hr1 hr2 hr3
    dsimp [Sseq]
    simp_rw [Finset.sum_add_distrib]
    linarith only [hr1, hr2, hr3]
  -- 1. Large V: Vseq n > V₀ for every n
  have hV_gt : ∀ n : ℕ, V₀ < Vseq n := by
    intro n
    by_contra hle
    push Not at hle
    have hsm := hsmall (A₁ n) (A₂ n) (A₃ n) (a₁ n) (a₂ n) (a₃ n)
      (hA₁m n) (hA₂m n) (hA₃m n) (hA₁ n) (hA₂ n) (hA₃ n) (ha₁ n) (ha₂ n) (ha₃ n) hle
    have href := hS_refine 0 n n (Nat.zero_le n)
    have hN0 : Nseq 0 = N₀ := by dsimp [Nseq]; ring
    have hS0 : Sseq 0 n = ∑ k : Fin N₀, ((∫ u in subInterval N₀ k, (A₁ n u - a₁ n)) ^ 2 +
        (∫ u in subInterval N₀ k, (A₂ n u - a₂ n)) ^ 2 +
        (∫ u in subInterval N₀ k, (A₃ n u - a₃ n)) ^ 2) := by
      dsimp [Sseq]
      simp_rw [Finset.sum_add_distrib]
      rw [sum_subInterval_congr hN0, sum_subInterval_congr hN0, sum_subInterval_congr hN0]
    rw [hS0, Nat.sub_zero] at href
    have hSnn : 0 ≤ Sseq n n := Finset.sum_nonneg fun _ _ => by positivity
    have hC_ge : C₀ * (2 : ℝ) ^ n ≤ Cseq n := by
      dsimp [Cseq]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    have hCS : C₀ * Sseq 0 n ≤ Cseq n * Sseq n n := by
      rw [hS0]
      calc C₀ * ∑ k : Fin N₀, _ ≤ C₀ * ((2 : ℝ) ^ n * Sseq n n) := mul_le_mul_of_nonneg_left href hC₀
        _ = (C₀ * (2 : ℝ) ^ n) * Sseq n n := by ring
        _ ≤ Cseq n * Sseq n n := mul_le_mul_of_nonneg_right hC_ge hSnn
    have hlt_n := hlt n
    change Rseq n < -lam * Vseq n - Cseq n * Sseq n n at hlt_n
    rw [← hS0] at hsm
    change -lam * Vseq n - C₀ * Sseq 0 n ≤ Rseq n at hsm
    linarith only [hsm, hlt_n, hCS]
  -- 2. Uniform lower bound on Rseq n and decay of Sseq m n → 0 as n → ∞
  let B : ℝ := 1 + 3 * (54000 * ((1 - ε) / ε))
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have h1 : 0 ≤ 1 - ε := by linarith [hε01.2]
    have h2 : 0 < ε := hε01.1
    positivity
  have hR_lb : ∀ n : ℕ, -B ≤ Rseq n := by
    intro n
    have hcomp : Measurable (fun p : ℝ × ℝ => smoothArcL ε (A₁ n p.1) (A₂ n p.2) (A₃ n (p.2 - p.1))) :=
      measurable_comp_triple (smoothArcL_continuous ε).measurable (hA₁m n) (hA₂m n) (hA₃m n)
    have hRm : Measurable (fun p : ℝ × ℝ =>
        smoothArcL ε (A₁ n p.1) (A₂ n p.2) (A₃ n (p.2 - p.1))
        - smoothArcL ε (a₁ n) (a₂ n) (a₃ n)
        - d1SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₁ n p.1 - a₁ n)
        - d2SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₂ n p.2 - a₂ n)
        - d3SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₃ n (p.2 - p.1) - a₃ n)) :=
      (((hcomp.sub measurable_const).sub (measurable_const.mul (((hA₁m n).sub measurable_const).comp measurable_fst))).sub
        (measurable_const.mul (((hA₂m n).sub measurable_const).comp measurable_snd))).sub
        (measurable_const.mul (((hA₃m n).sub measurable_const).comp (measurable_snd.sub measurable_fst)))
    have hpt_lb : ∀ p : ℝ × ℝ, -B ≤
        smoothArcL ε (A₁ n p.1) (A₂ n p.2) (A₃ n (p.2 - p.1))
        - smoothArcL ε (a₁ n) (a₂ n) (a₃ n)
        - d1SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₁ n p.1 - a₁ n)
        - d2SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₂ n p.2 - a₂ n)
        - d3SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₃ n (p.2 - p.1) - a₃ n) := fun p => by
      have hs0 := smoothArcL_nonneg hεc (hA₁ n p.1) (hA₂ n p.2) (hA₃ n (p.2 - p.1))
      have hs1 := smoothArcL_le_one hεc (ha₁ n) (ha₂ n) (ha₃ n)
      have hb1 : |A₁ n p.1 - a₁ n| ≤ 1 := abs_le.mpr ⟨by linarith [(hA₁ n p.1).1, (ha₁ n).2], by linarith [(hA₁ n p.1).2, (ha₁ n).1]⟩
      have hb2 : |A₂ n p.2 - a₂ n| ≤ 1 := abs_le.mpr ⟨by linarith [(hA₂ n p.2).1, (ha₂ n).2], by linarith [(hA₂ n p.2).2, (ha₂ n).1]⟩
      have hb3 : |A₃ n (p.2 - p.1) - a₃ n| ≤ 1 := abs_le.mpr ⟨by linarith [(hA₃ n (p.2 - p.1)).1, (ha₃ n).2], by linarith [(hA₃ n (p.2 - p.1)).2, (ha₃ n).1]⟩
      have hnn : 0 ≤ 54000 * ((1 - ε) / ε) := by
        have h1 : 0 ≤ 1 - ε := by linarith [hε01.2]
        have h2 : 0 < ε := hε01.1
        positivity
      have hd1 : |d1SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₁ n p.1 - a₁ n)| ≤ 54000 * ((1 - ε) / ε) := by
        rw [abs_mul]; exact (mul_le_mul (d1SmoothArcL_bound hε01 (ha₁ n) (ha₂ n) (ha₃ n)) hb1 (abs_nonneg _) hnn).trans_eq (mul_one _)
      have hd2 : |d2SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₂ n p.2 - a₂ n)| ≤ 54000 * ((1 - ε) / ε) := by
        rw [abs_mul]; exact (mul_le_mul (d2SmoothArcL_bound hε01 (ha₁ n) (ha₂ n) (ha₃ n)) hb2 (abs_nonneg _) hnn).trans_eq (mul_one _)
      have hd3 : |d3SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₃ n (p.2 - p.1) - a₃ n)| ≤ 54000 * ((1 - ε) / ε) := by
        rw [abs_mul]; exact (mul_le_mul (d3SmoothArcL_bound hε01 (ha₁ n) (ha₂ n) (ha₃ n)) hb3 (abs_nonneg _) hnn).trans_eq (mul_one _)
      dsimp [B]
      linarith only [hs0, hs1, (abs_le.mp hd1).2, (abs_le.mp hd2).2, (abs_le.mp hd3).2]
    have hR_int : IntegrableOn (fun p : ℝ × ℝ =>
        smoothArcL ε (A₁ n p.1) (A₂ n p.2) (A₃ n (p.2 - p.1))
        - smoothArcL ε (a₁ n) (a₂ n) (a₃ n)
        - d1SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₁ n p.1 - a₁ n)
        - d2SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₂ n p.2 - a₂ n)
        - d3SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₃ n (p.2 - p.1) - a₃ n)) domainD volume := by
      refine integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top hRm
        (C := B + 1) fun p _ => abs_le.mpr ⟨by linarith [hpt_lb p], ?_⟩
      have hs1 := smoothArcL_le_one hεc (hA₁ n p.1) (hA₂ n p.2) (hA₃ n (p.2 - p.1))
      have hs0 := smoothArcL_nonneg hεc (ha₁ n) (ha₂ n) (ha₃ n)
      have hb1 : |A₁ n p.1 - a₁ n| ≤ 1 := abs_le.mpr ⟨by linarith [(hA₁ n p.1).1, (ha₁ n).2], by linarith [(hA₁ n p.1).2, (ha₁ n).1]⟩
      have hb2 : |A₂ n p.2 - a₂ n| ≤ 1 := abs_le.mpr ⟨by linarith [(hA₂ n p.2).1, (ha₂ n).2], by linarith [(hA₂ n p.2).2, (ha₂ n).1]⟩
      have hb3 : |A₃ n (p.2 - p.1) - a₃ n| ≤ 1 := abs_le.mpr ⟨by linarith [(hA₃ n (p.2 - p.1)).1, (ha₃ n).2], by linarith [(hA₃ n (p.2 - p.1)).2, (ha₃ n).1]⟩
      have hnn : 0 ≤ 54000 * ((1 - ε) / ε) := by
        have h1 : 0 ≤ 1 - ε := by linarith [hε01.2]
        have h2 : 0 < ε := hε01.1
        positivity
      have hd1 : |d1SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₁ n p.1 - a₁ n)| ≤ 54000 * ((1 - ε) / ε) := by
        rw [abs_mul]; exact (mul_le_mul (d1SmoothArcL_bound hε01 (ha₁ n) (ha₂ n) (ha₃ n)) hb1 (abs_nonneg _) hnn).trans_eq (mul_one _)
      have hd2 : |d2SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₂ n p.2 - a₂ n)| ≤ 54000 * ((1 - ε) / ε) := by
        rw [abs_mul]; exact (mul_le_mul (d2SmoothArcL_bound hε01 (ha₁ n) (ha₂ n) (ha₃ n)) hb2 (abs_nonneg _) hnn).trans_eq (mul_one _)
      have hd3 : |d3SmoothArcL ε (a₁ n) (a₂ n) (a₃ n) * (A₃ n (p.2 - p.1) - a₃ n)| ≤ 54000 * ((1 - ε) / ε) := by
        rw [abs_mul]; exact (mul_le_mul (d3SmoothArcL_bound hε01 (ha₁ n) (ha₂ n) (ha₃ n)) hb3 (abs_nonneg _) hnn).trans_eq (mul_one _)
      dsimp [B]
      linarith only [hs0, hs1, (abs_le.mp hd1).1, (abs_le.mp hd2).1, (abs_le.mp hd3).1]
    have hconst : -B = nuAvg (fun _ => -B) := (nuAvg_const (-B)).symm
    rw [hconst]
    dsimp [Rseq, nuAvg]
    exact mul_le_mul_of_nonneg_left
      (integral_mono (integrableOn_const volume_domainD_lt_top.ne) hR_int hpt_lb) (by norm_num)
  have hS_decay : ∀ m n : ℕ, m ≤ n → 0 < n → Sseq m n ≤ B / (n : ℝ) := by
    intro m n hmn hn
    have hVnn : 0 ≤ Vseq n := by
      dsimp [Vseq]
      have h1 : 0 ≤ ∫ u in intervalI, (A₁ n u - a₁ n) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have h2 : 0 ≤ ∫ u in intervalI, (A₂ n u - a₂ n) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have h3 : 0 ≤ ∫ u in intervalI, (A₃ n u - a₃ n) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      linarith
    have hlt_n := hlt n
    change Rseq n < -lam * Vseq n - Cseq n * Sseq n n at hlt_n
    have hCS_le : Cseq n * Sseq n n ≤ B := by
      have h1 := hR_lb n
      nlinarith
    have hSnn : 0 ≤ Sseq n n := Finset.sum_nonneg fun _ _ => by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2_ge : (2 : ℝ) ^ (n - m) ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le n m)
    have hC_ge : (n : ℝ) * (2 : ℝ) ^ (n - m) ≤ Cseq n := by
      dsimp [Cseq]
      calc (n : ℝ) * (2 : ℝ) ^ (n - m) ≤ (n : ℝ) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left h2_ge hn_pos.le
        _ ≤ (C₀ + (n : ℝ)) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) n)
    have hmul : (n : ℝ) * Sseq m n ≤ B := by
      calc (n : ℝ) * Sseq m n
          ≤ (n : ℝ) * ((2 : ℝ) ^ (n - m) * Sseq n n) :=
            mul_le_mul_of_nonneg_left (hS_refine m n n hmn) hn_pos.le
        _ = ((n : ℝ) * (2 : ℝ) ^ (n - m)) * Sseq n n := by ring
        _ ≤ Cseq n * Sseq n n := mul_le_mul_of_nonneg_right hC_ge hSnn
        _ ≤ B := hCS_le
    rwa [le_div_iff₀ hn_pos, mul_comm]
  -- 3. Compactness: extract a subsequence along which (a₁, a₂, a₃, Lseq) converges
  have hLseq_mem : ∀ n : ℕ, Lseq n ∈ Icc (0 : ℝ) 1 := by
    intro n
    have hcomp : Measurable (fun p : ℝ × ℝ => smoothArcL ε (A₁ n p.1) (A₂ n p.2) (A₃ n (p.2 - p.1))) :=
      measurable_comp_triple (smoothArcL_continuous ε).measurable (hA₁m n) (hA₂m n) (hA₃m n)
    have hint : IntegrableOn (fun p : ℝ × ℝ => smoothArcL ε (A₁ n p.1) (A₂ n p.2) (A₃ n (p.2 - p.1)))
        domainD volume :=
      integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top hcomp (C := 1)
        (fun p _ => by
          rw [abs_of_nonneg (smoothArcL_nonneg hεc (hA₁ n p.1) (hA₂ n p.2) (hA₃ n (p.2 - p.1)))]
          exact smoothArcL_le_one hεc (hA₁ n p.1) (hA₂ n p.2) (hA₃ n (p.2 - p.1)))
    constructor
    · dsimp [Lseq, nuAvg]
      exact mul_nonneg (by norm_num) (integral_nonneg fun p =>
        smoothArcL_nonneg hεc (hA₁ n p.1) (hA₂ n p.2) (hA₃ n (p.2 - p.1)))
    · rw [← nuAvg_const 1]
      dsimp [Lseq, nuAvg]
      exact mul_le_mul_of_nonneg_left (integral_mono hint (integrableOn_const volume_domainD_lt_top.ne)
        fun p => smoothArcL_le_one hεc (hA₁ n p.1) (hA₂ n p.2) (hA₃ n (p.2 - p.1))) (by norm_num)
  let K : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  let seq : ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun n => ((a₁ n, a₂ n), (a₃ n, Lseq n))
  have hseq_mem : ∀ n, seq n ∈ K := fun n => ⟨⟨ha₁ n, ha₂ n⟩, ⟨ha₃ n, hLseq_mem n⟩⟩
  obtain ⟨⟨⟨a₁Star, a₂Star⟩, ⟨a₃Star, LStar⟩⟩, ⟨⟨ha₁Star, ha₂Star⟩, ⟨ha₃Star, _⟩⟩,
    φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hseq_mem
  have ha₁_lim : Tendsto (fun n => a₁ (φ n)) atTop (nhds a₁Star) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hφ_lim
  have ha₂_lim : Tendsto (fun n => a₂ (φ n)) atTop (nhds a₂Star) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hφ_lim
  have ha₃_lim : Tendsto (fun n => a₃ (φ n)) atTop (nhds a₃Star) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
  have hL_lim : Tendsto (fun n => Lseq (φ n)) atTop (nhds LStar) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
  -- 4. Dyadic subInterval integrals vanish along the subsequence φ
  have hdyad_vanish : ∀ (m : ℕ) (k : Fin (N₀ * 2 ^ m)),
      Tendsto (fun n => ∫ u in subInterval (N₀ * 2 ^ m) k, (A₁ (φ n) u - a₁ (φ n))) atTop (nhds 0) ∧
      Tendsto (fun n => ∫ u in subInterval (N₀ * 2 ^ m) k, (A₂ (φ n) u - a₂ (φ n))) atTop (nhds 0) ∧
      Tendsto (fun n => ∫ u in subInterval (N₀ * 2 ^ m) k, (A₃ (φ n) u - a₃ (φ n))) atTop (nhds 0) := by
    intro m k
    have hsq_tendsto : ∀ (F : ℕ → ℝ),
        (∀ n, m ≤ φ n → 0 < φ n → F n ^ 2 ≤ B / (φ n : ℝ)) →
        Tendsto F atTop (nhds 0) := by
      intro F hF
      rw [Metric.tendsto_atTop]
      intro η hη
      refine ⟨max (m + 1) (Nat.floor (B / η ^ 2) + 1), fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hφ_ge : n ≤ φ n := hφ_mono.id_le n
      have hmn : m ≤ φ n := by omega
      have hφ_pos : 0 < φ n := by omega
      have hbound := hF n hmn hφ_pos
      have hgt : B / η ^ 2 < (φ n : ℝ) := by
        have h1 : Nat.floor (B / η ^ 2) + 1 ≤ φ n := le_trans (le_max_right _ _) hn |>.trans hφ_ge
        have h2 : B / η ^ 2 < ((Nat.floor (B / η ^ 2) + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
        exact lt_of_lt_of_le h2 (by exact_mod_cast h1)
      have hsq_lt : F n ^ 2 < η ^ 2 := by
        have hφr : (0 : ℝ) < (φ n : ℝ) := Nat.cast_pos.mpr hφ_pos
        have hdiv_lt : B / (φ n : ℝ) < η ^ 2 := by
          rw [div_lt_iff₀ hφr]
          have h' := (div_lt_iff₀ (by positivity : 0 < η ^ 2)).mp hgt
          linarith
        exact hbound.trans_lt hdiv_lt
      rw [← sq_abs] at hsq_lt
      nlinarith [abs_nonneg (F n)]
    refine ⟨hsq_tendsto _ fun n hmn hφ_pos => ?_, hsq_tendsto _ fun n hmn hφ_pos => ?_,
      hsq_tendsto _ fun n hmn hφ_pos => ?_⟩
    · have hle : (∫ u in subInterval (Nseq m) k, (A₁ (φ n) u - a₁ (φ n))) ^ 2 ≤ Sseq m (φ n) := by
        have hterm : (∫ u in subInterval (Nseq m) k, (A₁ (φ n) u - a₁ (φ n))) ^ 2 ≤
            (∫ u in subInterval (Nseq m) k, (A₁ (φ n) u - a₁ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₂ (φ n) u - a₂ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₃ (φ n) u - a₃ (φ n))) ^ 2 := by
          linarith only [sq_nonneg (∫ u in subInterval (Nseq m) k, (A₂ (φ n) u - a₂ (φ n))),
            sq_nonneg (∫ u in subInterval (Nseq m) k, (A₃ (φ n) u - a₃ (φ n)))]
        have hsum : (∫ u in subInterval (Nseq m) k, (A₁ (φ n) u - a₁ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₂ (φ n) u - a₂ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₃ (φ n) u - a₃ (φ n))) ^ 2 ≤ Sseq m (φ n) :=
          Finset.single_le_sum (f := fun j : Fin (Nseq m) =>
            (∫ u in subInterval (Nseq m) j, (A₁ (φ n) u - a₁ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) j, (A₂ (φ n) u - a₂ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) j, (A₃ (φ n) u - a₃ (φ n))) ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ k)
        exact hterm.trans hsum
      exact hle.trans (hS_decay m (φ n) hmn hφ_pos)
    · have hle : (∫ u in subInterval (Nseq m) k, (A₂ (φ n) u - a₂ (φ n))) ^ 2 ≤ Sseq m (φ n) := by
        have hterm : (∫ u in subInterval (Nseq m) k, (A₂ (φ n) u - a₂ (φ n))) ^ 2 ≤
            (∫ u in subInterval (Nseq m) k, (A₁ (φ n) u - a₁ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₂ (φ n) u - a₂ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₃ (φ n) u - a₃ (φ n))) ^ 2 := by
          linarith only [sq_nonneg (∫ u in subInterval (Nseq m) k, (A₁ (φ n) u - a₁ (φ n))),
            sq_nonneg (∫ u in subInterval (Nseq m) k, (A₃ (φ n) u - a₃ (φ n)))]
        have hsum : (∫ u in subInterval (Nseq m) k, (A₁ (φ n) u - a₁ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₂ (φ n) u - a₂ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₃ (φ n) u - a₃ (φ n))) ^ 2 ≤ Sseq m (φ n) :=
          Finset.single_le_sum (f := fun j : Fin (Nseq m) =>
            (∫ u in subInterval (Nseq m) j, (A₁ (φ n) u - a₁ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) j, (A₂ (φ n) u - a₂ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) j, (A₃ (φ n) u - a₃ (φ n))) ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ k)
        exact hterm.trans hsum
      exact hle.trans (hS_decay m (φ n) hmn hφ_pos)
    · have hle : (∫ u in subInterval (Nseq m) k, (A₃ (φ n) u - a₃ (φ n))) ^ 2 ≤ Sseq m (φ n) := by
        have hterm : (∫ u in subInterval (Nseq m) k, (A₃ (φ n) u - a₃ (φ n))) ^ 2 ≤
            (∫ u in subInterval (Nseq m) k, (A₁ (φ n) u - a₁ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₂ (φ n) u - a₂ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₃ (φ n) u - a₃ (φ n))) ^ 2 := by
          linarith only [sq_nonneg (∫ u in subInterval (Nseq m) k, (A₁ (φ n) u - a₁ (φ n))),
            sq_nonneg (∫ u in subInterval (Nseq m) k, (A₂ (φ n) u - a₂ (φ n)))]
        have hsum : (∫ u in subInterval (Nseq m) k, (A₁ (φ n) u - a₁ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₂ (φ n) u - a₂ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) k, (A₃ (φ n) u - a₃ (φ n))) ^ 2 ≤ Sseq m (φ n) :=
          Finset.single_le_sum (f := fun j : Fin (Nseq m) =>
            (∫ u in subInterval (Nseq m) j, (A₁ (φ n) u - a₁ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) j, (A₂ (φ n) u - a₂ (φ n))) ^ 2 +
            (∫ u in subInterval (Nseq m) j, (A₃ (φ n) u - a₃ (φ n))) ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ k)
        exact hterm.trans hsum
      exact hle.trans (hS_decay m (φ n) hmn hφ_pos)
  -- 5. Apply Eq2SmoothProp ε to get smoothArcL ε a₁* a₂* a₃* ≤ L*
  have hEq2_lb : smoothArcL ε a₁Star a₂Star a₃Star ≤ LStar :=
    hEq2 (fun n => A₁ (φ n)) (fun n => A₂ (φ n)) (fun n => A₃ (φ n)) a₁Star a₂Star a₃Star LStar
      (fun n => hA₁m (φ n)) (fun n => hA₂m (φ n)) (fun n => hA₃m (φ n))
      (fun n => hA₁ (φ n)) (fun n => hA₂ (φ n)) (fun n => hA₃ (φ n))
      ha₁Star ha₂Star ha₃Star
      (fun p q hp hpq hq => tendsto_integral_Icc_of_dyadic hN₀ (fun n => hA₁m (φ n))
        (fun n => hA₁ (φ n)) (fun n => ha₁ (φ n)) ha₁_lim (fun m k => (hdyad_vanish m k).1) hp hpq hq)
      (fun p q hp hpq hq => tendsto_integral_Icc_of_dyadic hN₀ (fun n => hA₂m (φ n))
        (fun n => hA₂ (φ n)) (fun n => ha₂ (φ n)) ha₂_lim (fun m k => (hdyad_vanish m k).2.1) hp hpq hq)
      (fun p q hp hpq hq => tendsto_integral_Icc_of_dyadic hN₀ (fun n => hA₃m (φ n))
        (fun n => hA₃ (φ n)) (fun n => ha₃ (φ n)) ha₃_lim (fun m k => (hdyad_vanish m k).2.2) hp hpq hq)
      hL_lim
  -- 6. Show Rseq (φ n) → L* - smoothArcL ε a₁* a₂* a₃*
  have hlin1 : Tendsto (fun n => (100 / 3 : ℝ) * (d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
      ∫ p in domainD, (A₁ (φ n) p.1 - a₁ (φ n)))) atTop (nhds 0) := by
    have hm1 : Tendsto (fun n => ∫ u in intervalI, (1 / 5 - |u|) * (A₁ (φ n) u - a₁ (φ n)))
        atTop (nhds 0) :=
      tendsto_integral_weight_sub hN₀ (fun n => hA₁m (φ n)) (fun n => hA₁ (φ n))
        (fun n => ha₁ (φ n)) (fun m k => (hdyad_vanish m k).1)
    have hd1_lim : Tendsto (fun n => d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n))) atTop
        (nhds (d1SmoothArcL ε a₁Star a₂Star a₃Star)) :=
      tendsto_comp_triple (d1SmoothArcL_continuous ε) ha₁_lim ha₂_lim ha₃_lim
    have heq : (fun n => (100 / 3 : ℝ) * (d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
        ∫ p in domainD, (A₁ (φ n) p.1 - a₁ (φ n)))) =
        fun n => (100 / 3 : ℝ) * (d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
        ∫ u in intervalI, (1 / 5 - |u|) * (A₁ (φ n) u - a₁ (φ n))) := by
      ext n; congr 2
      exact integral_domainD_fst (f := fun u => A₁ (φ n) u - a₁ (φ n))
        ((hA₁m (φ n)).sub measurable_const) (C := 1)
        (fun u _ => abs_le.mpr ⟨by linarith [(hA₁ (φ n) u).1, (ha₁ (φ n)).2],
          by linarith [(hA₁ (φ n) u).2, (ha₁ (φ n)).1]⟩)
    rw [heq]
    simpa [mul_zero] using (hd1_lim.mul hm1).const_mul (100 / 3 : ℝ)
  have hlin2 : Tendsto (fun n => (100 / 3 : ℝ) * (d2SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
      ∫ p in domainD, (A₂ (φ n) p.2 - a₂ (φ n)))) atTop (nhds 0) := by
    have hm2 : Tendsto (fun n => ∫ u in intervalI, (1 / 5 - |u|) * (A₂ (φ n) u - a₂ (φ n)))
        atTop (nhds 0) :=
      tendsto_integral_weight_sub hN₀ (fun n => hA₂m (φ n)) (fun n => hA₂ (φ n))
        (fun n => ha₂ (φ n)) (fun m k => (hdyad_vanish m k).2.1)
    have hd2_lim : Tendsto (fun n => d2SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n))) atTop
        (nhds (d2SmoothArcL ε a₁Star a₂Star a₃Star)) :=
      tendsto_comp_triple (d2SmoothArcL_continuous ε) ha₁_lim ha₂_lim ha₃_lim
    have heq : (fun n => (100 / 3 : ℝ) * (d2SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
        ∫ p in domainD, (A₂ (φ n) p.2 - a₂ (φ n)))) =
        fun n => (100 / 3 : ℝ) * (d2SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
        ∫ u in intervalI, (1 / 5 - |u|) * (A₂ (φ n) u - a₂ (φ n))) := by
      ext n; congr 2
      exact integral_domainD_snd (f := fun u => A₂ (φ n) u - a₂ (φ n))
        ((hA₂m (φ n)).sub measurable_const) (C := 1)
        (fun u _ => abs_le.mpr ⟨by linarith [(hA₂ (φ n) u).1, (ha₂ (φ n)).2],
          by linarith [(hA₂ (φ n) u).2, (ha₂ (φ n)).1]⟩)
    rw [heq]
    simpa [mul_zero] using (hd2_lim.mul hm2).const_mul (100 / 3 : ℝ)
  have hlin3 : Tendsto (fun n => (100 / 3 : ℝ) * (d3SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
      ∫ p in domainD, (A₃ (φ n) (p.2 - p.1) - a₃ (φ n)))) atTop (nhds 0) := by
    have hm3 : Tendsto (fun n => ∫ u in intervalI, (1 / 5 - |u|) * (A₃ (φ n) u - a₃ (φ n)))
        atTop (nhds 0) :=
      tendsto_integral_weight_sub hN₀ (fun n => hA₃m (φ n)) (fun n => hA₃ (φ n))
        (fun n => ha₃ (φ n)) (fun m k => (hdyad_vanish m k).2.2)
    have hd3_lim : Tendsto (fun n => d3SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n))) atTop
        (nhds (d3SmoothArcL ε a₁Star a₂Star a₃Star)) :=
      tendsto_comp_triple (d3SmoothArcL_continuous ε) ha₁_lim ha₂_lim ha₃_lim
    have heq : (fun n => (100 / 3 : ℝ) * (d3SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
        ∫ p in domainD, (A₃ (φ n) (p.2 - p.1) - a₃ (φ n)))) =
        fun n => (100 / 3 : ℝ) * (d3SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
        ∫ u in intervalI, (1 / 5 - |u|) * (A₃ (φ n) u - a₃ (φ n))) := by
      ext n; congr 2
      exact integral_domainD_sub (f := fun u => A₃ (φ n) u - a₃ (φ n))
        ((hA₃m (φ n)).sub measurable_const) (C := 1)
        (fun u => abs_le.mpr ⟨by linarith [(hA₃ (φ n) u).1, (ha₃ (φ n)).2],
          by linarith [(hA₃ (φ n) u).2, (ha₃ (φ n)).1]⟩)
    rw [heq]
    simpa [mul_zero] using (hd3_lim.mul hm3).const_mul (100 / 3 : ℝ)
  have hR_expand : ∀ n : ℕ, Rseq (φ n) =
      Lseq (φ n) - smoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n))
      - (100 / 3 : ℝ) * (d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
          ∫ p in domainD, (A₁ (φ n) p.1 - a₁ (φ n)))
      - (100 / 3 : ℝ) * (d2SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
          ∫ p in domainD, (A₂ (φ n) p.2 - a₂ (φ n)))
      - (100 / 3 : ℝ) * (d3SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
          ∫ p in domainD, (A₃ (φ n) (p.2 - p.1) - a₃ (φ n))) := by
    intro n
    have hi0 : IntegrableOn (fun p : ℝ × ℝ => smoothArcL ε (A₁ (φ n) p.1) (A₂ (φ n) p.2)
        (A₃ (φ n) (p.2 - p.1))) domainD volume :=
      integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top
        (measurable_comp_triple (smoothArcL_continuous ε).measurable (hA₁m (φ n)) (hA₂m (φ n)) (hA₃m (φ n)))
        (C := 1) (fun p _ => by
          rw [abs_of_nonneg (smoothArcL_nonneg hεc (hA₁ (φ n) _) (hA₂ (φ n) _) (hA₃ (φ n) _))]
          exact smoothArcL_le_one hεc (hA₁ (φ n) _) (hA₂ (φ n) _) (hA₃ (φ n) _))
    have hic : IntegrableOn (fun _ : ℝ × ℝ => smoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)))
        domainD volume := integrableOn_const volume_domainD_lt_top.ne
    have hi1 : IntegrableOn (fun p : ℝ × ℝ => A₁ (φ n) p.1 - a₁ (φ n)) domainD volume :=
      integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top
        (((hA₁m (φ n)).sub measurable_const).comp measurable_fst) (C := 1)
        (fun p _ => abs_le.mpr ⟨by linarith [(hA₁ (φ n) p.1).1, (ha₁ (φ n)).2],
          by linarith [(hA₁ (φ n) p.1).2, (ha₁ (φ n)).1]⟩)
    have hi2 : IntegrableOn (fun p : ℝ × ℝ => A₂ (φ n) p.2 - a₂ (φ n)) domainD volume :=
      integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top
        (((hA₂m (φ n)).sub measurable_const).comp measurable_snd) (C := 1)
        (fun p _ => abs_le.mpr ⟨by linarith [(hA₂ (φ n) p.2).1, (ha₂ (φ n)).2],
          by linarith [(hA₂ (φ n) p.2).2, (ha₂ (φ n)).1]⟩)
    have hi3 : IntegrableOn (fun p : ℝ × ℝ => A₃ (φ n) (p.2 - p.1) - a₃ (φ n)) domainD volume :=
      integrableOn_of_measurable_bounded measurableSet_domainD volume_domainD_lt_top
        (((hA₃m (φ n)).sub measurable_const).comp (measurable_snd.sub measurable_fst)) (C := 1)
        (fun p _ => abs_le.mpr ⟨by linarith [(hA₃ (φ n) (p.2 - p.1)).1, (ha₃ (φ n)).2],
          by linarith [(hA₃ (φ n) (p.2 - p.1)).2, (ha₃ (φ n)).1]⟩)
    dsimp [Rseq, Lseq, nuAvg]
    have h1 : IntegrableOn (fun p : ℝ × ℝ =>
        d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (A₁ (φ n) p.1 - a₁ (φ n))) domainD volume :=
      hi1.const_mul (d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)))
    have h2 : IntegrableOn (fun p : ℝ × ℝ =>
        d2SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (A₂ (φ n) p.2 - a₂ (φ n))) domainD volume :=
      hi2.const_mul (d2SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)))
    have h3 : IntegrableOn (fun p : ℝ × ℝ =>
        d3SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (A₃ (φ n) (p.2 - p.1) - a₃ (φ n))) domainD volume :=
      hi3.const_mul (d3SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)))
    have ha0 : IntegrableOn (fun p : ℝ × ℝ =>
        smoothArcL ε (A₁ (φ n) p.1) (A₂ (φ n) p.2) (A₃ (φ n) (p.2 - p.1))
        - smoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n))) domainD volume := hi0.sub hic
    have ha1 : IntegrableOn (fun p : ℝ × ℝ =>
        smoothArcL ε (A₁ (φ n) p.1) (A₂ (φ n) p.2) (A₃ (φ n) (p.2 - p.1))
        - smoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n))
        - d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (A₁ (φ n) p.1 - a₁ (φ n))) domainD volume :=
      ha0.sub h1
    have ha2 : IntegrableOn (fun p : ℝ × ℝ =>
        smoothArcL ε (A₁ (φ n) p.1) (A₂ (φ n) p.2) (A₃ (φ n) (p.2 - p.1))
        - smoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n))
        - d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (A₁ (φ n) p.1 - a₁ (φ n))
        - d2SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (A₂ (φ n) p.2 - a₂ (φ n))) domainD volume :=
      ha1.sub h2
    have hsub1 : ∫ p in domainD,
        (smoothArcL ε (A₁ (φ n) p.1) (A₂ (φ n) p.2) (A₃ (φ n) (p.2 - p.1))
        - smoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n))
        - d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (A₁ (φ n) p.1 - a₁ (φ n))
        - d2SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (A₂ (φ n) p.2 - a₂ (φ n))
        - d3SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (A₃ (φ n) (p.2 - p.1) - a₃ (φ n))) =
        (∫ p in domainD, smoothArcL ε (A₁ (φ n) p.1) (A₂ (φ n) p.2) (A₃ (φ n) (p.2 - p.1)))
        - (∫ _p in domainD, smoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)))
        - d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (∫ p in domainD, (A₁ (φ n) p.1 - a₁ (φ n)))
        - d2SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (∫ p in domainD, (A₂ (φ n) p.2 - a₂ (φ n)))
        - d3SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) * (∫ p in domainD, (A₃ (φ n) (p.2 - p.1) - a₃ (φ n))) := by
      rw [integral_sub ha2 h3, integral_sub ha1 h2, integral_sub ha0 h1, integral_sub hi0 hic,
          integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hsub1]
    have hc_val : (100 / 3 : ℝ) * ∫ _p in domainD, smoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) =
        smoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) := nuAvg_const _
    linarith only [hc_val]
  have hs_lim : Tendsto (fun n => smoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n))) atTop
      (nhds (smoothArcL ε a₁Star a₂Star a₃Star)) :=
    tendsto_comp_triple (smoothArcL_continuous ε) ha₁_lim ha₂_lim ha₃_lim
  have hR_lim : Tendsto (fun n => Rseq (φ n)) atTop (nhds (LStar - smoothArcL ε a₁Star a₂Star a₃Star)) := by
    have hfun : (fun n => Rseq (φ n)) = fun n =>
        Lseq (φ n) - smoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n))
        - (100 / 3 : ℝ) * (d1SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
            ∫ p in domainD, (A₁ (φ n) p.1 - a₁ (φ n)))
        - (100 / 3 : ℝ) * (d2SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
            ∫ p in domainD, (A₂ (φ n) p.2 - a₂ (φ n)))
        - (100 / 3 : ℝ) * (d3SmoothArcL ε (a₁ (φ n)) (a₂ (φ n)) (a₃ (φ n)) *
            ∫ p in domainD, (A₃ (φ n) (p.2 - p.1) - a₃ (φ n))) := funext hR_expand
    rw [hfun]
    simpa [sub_zero] using (((hL_lim.sub hs_lim).sub hlin1).sub hlin2).sub hlin3
  -- 7. Contradiction: Rseq (φ n) ≤ -lam * V₀ for all n, so L* - smoothArcL ε a* ≤ -lam * V₀ < 0
  have hR_upper : ∀ n : ℕ, Rseq (φ n) ≤ -lam * V₀ := by
    intro n
    have hlt_n := hlt (φ n)
    change Rseq (φ n) < -lam * Vseq (φ n) - Cseq (φ n) * Sseq (φ n) (φ n) at hlt_n
    have hV_n := hV_gt (φ n)
    have hSnn : 0 ≤ Sseq (φ n) (φ n) := Finset.sum_nonneg fun _ _ => by positivity
    have hCnn := hCseq_nn (φ n)
    nlinarith
  have hlim_le : LStar - smoothArcL ε a₁Star a₂Star a₃Star ≤ -lam * V₀ :=
    le_of_tendsto hR_lim (Filter.Eventually.of_forall hR_upper)
  nlinarith

end Graham.RelativeError

#print axioms Graham.RelativeError.hasDerivAt_smoothArcL_1
#print axioms Graham.RelativeError.hasDerivAt_smoothArcL_2
#print axioms Graham.RelativeError.hasDerivAt_smoothArcL_3
#print axioms Graham.RelativeError.smoothArcL_convex_first
#print axioms Graham.RelativeError.smoothArcL_convex_second
#print axioms Graham.RelativeError.d1SmoothArcL_lipschitz
#print axioms Graham.RelativeError.smoothArcL_second_order_taylor
#print axioms Graham.RelativeError.smoothArcL_separated_taylor
#print axioms Graham.RelativeError.eq3_relative_error
