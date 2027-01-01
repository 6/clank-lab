import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Radial integration for nonnegative functions
-/

noncomputable section

namespace NBody

open Set MeasureTheory Metric Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Polar coordinates for a nonnegative radial function. -/
lemma lintegral_radial [Nontrivial E] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f ‖x‖ = (finrank ℝ E * volume (ball (0 : E) 1)) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f r := by
  have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have h₁ : ∫⁻ x : E, f ‖x‖ =
      ∫⁻ x : ({(0 : E)}ᶜ : Set E), f ‖x.1‖ ∂((volume : Measure E).comap Subtype.val) := by
    rw [← restrict_compl_singleton (μ := (volume : Measure E)) 0,
      ← lintegral_subtype_comap (measurableSet_singleton _).compl]
    simp [restrict_compl_singleton]
  have h₂ : ∫⁻ x : ({(0 : E)}ᶜ : Set E), f ‖x.1‖ ∂((volume : Measure E).comap Subtype.val) =
      ∫⁻ x, f x.2 ∂(volume : Measure E).toSphere.prod (.volumeIoiPow (finrank ℝ E - 1)) := by
    have h := hp.lintegral_comp (f := fun x => f x.2)
      (hf.comp (measurable_subtype_coe.comp measurable_snd))
    simpa using h
  have h₃ : Measurable fun r : Ioi (0 : ℝ) => f r := hf.comp measurable_subtype_coe
  rw [h₁, h₂, lintegral_prod (fun x : sphere (0 : E) 1 × Ioi (0 : ℝ) => f x.2)
    (h₃.comp measurable_snd).aemeasurable]
  simp only [lintegral_const, Measure.toSphere_apply_univ]
  rw [mul_comm]
  congr 1
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) h₃]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r => ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f r)

/-- The singular integral of `‖x‖ ^ (-(n - 1))` over a ball of radius `R` in dimension `n`
is linear in `R`. This is the exact cancellation used in the angular momentum bound. -/
lemma lintegral_inv_pow_ball [Nontrivial E] {R : ℝ} :
    ∫⁻ x in closedBall (0 : E) R, ENNReal.ofReal ((‖x‖ ^ (finrank ℝ E - 1))⁻¹) ≤
      (finrank ℝ E * volume (ball (0 : E) 1)) * ENNReal.ofReal R := by
  let g : ℝ → ℝ≥0∞ := (Iic R).indicator fun r => ENNReal.ofReal ((r ^ (finrank ℝ E - 1))⁻¹)
  have hg : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Iic
  have he : ∫⁻ x in closedBall (0 : E) R, ENNReal.ofReal ((‖x‖ ^ (finrank ℝ E - 1))⁻¹) =
      ∫⁻ x : E, g ‖x‖ := by
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun x => ?_
    by_cases h : ‖x‖ ≤ R <;> simp [g, indicator, h]
  rw [he, lintegral_radial hg]
  gcongr
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), (Iic R).indicator 1 r := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      by_cases h : r ≤ R
      · simp only [g, indicator, mem_Iic, h, ite_true, Pi.one_apply]
        rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
          ENNReal.ofReal_one]
      · simp [g, indicator, h]
    _ = volume (Iic R ∩ Ioi 0) := by
      rw [lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    _ ≤ volume (Ioc 0 R) := measure_mono fun r hr => ⟨hr.2, hr.1⟩
    _ = _ := by simp

end NBody
