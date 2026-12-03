import TailCore
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open scoped BigOperators

namespace NikovaTail

/-- The complex base of the normalized Gegenbauer Laplace representation. -/
noncomputable def laplaceBase (t u : ℝ) : ℂ :=
  (t : ℂ) + (Real.sqrt (1 - t ^ 2) * u : ℝ) * Complex.I

/-- The Laplace representation at one evaluation point as an explicit
    hypothesis. See DLMF 18.10.4 for the normalized Gegenbauer integral. -/
def LaplaceFormula (ν : Measure ℝ) (l : ℕ) (t P : ℝ) : Prop :=
  (P : ℂ) = ∫ u, laplaceBase t u ^ l ∂ν

noncomputable def realMoment (μ : Measure ℝ) (k : ℕ) : ℝ := ∫ u, u ^ k ∂μ

theorem laplaceBase_sq_norm {t : ℝ} (ht : t ^ 2 ≤ 1) (u : ℝ) :
    ‖laplaceBase t u‖ ^ 2 = t ^ 2 + (1 - t ^ 2) * u ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [laplaceBase, ← sq, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht)]

theorem abs_le_tail_moment (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hSupport : ∀ᵐ u ∂ν, u ^ 2 ≤ 1) {e l : ℕ} (hl : 4 * e ≤ l)
    {t P : ℝ} (ht : t ^ 2 ≤ 1) (hLaplace : LaplaceFormula ν l t P) :
    |P| ≤ tailFactor e * (t ^ (4 * e) + realMoment ν (4 * e)) := by
  have hMomentInt : Integrable (fun u : ℝ => u ^ (4 * e)) ν := by
    refine ⟨(continuous_id.pow _).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    filter_upwards [hSupport] with u hu
    have hExp : 4 * e = 2 * (2 * e) := by omega
    rw [Real.norm_eq_abs, hExp, pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg u) _)]
    exact pow_le_one₀ (sq_nonneg _) hu
  have hNormInt : Integrable (fun u => ‖laplaceBase t u ^ l‖) ν := by
    have hK : Continuous (fun u => ‖laplaceBase t u ^ l‖) := by
      unfold laplaceBase
      fun_prop
    refine ⟨hK.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    filter_upwards [hSupport] with u hu
    have hNormSq : ‖laplaceBase t u‖ ^ 2 ≤ 1 := by
      rw [laplaceBase_sq_norm ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)]
    have hNorm : ‖laplaceBase t u‖ ≤ 1 := by
      nlinarith [sq_nonneg (‖laplaceBase t u‖ - 1)]
    rw [Real.norm_of_nonneg (norm_nonneg _), Complex.norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hNorm
  have hConstInt : Integrable (fun _ : ℝ => t ^ (4 * e)) ν := integrable_const _
  have hRhsInt : Integrable (fun u : ℝ => tailFactor e * (t ^ (4 * e) + u ^ (4 * e))) ν :=
    (hConstInt.add hMomentInt).const_mul (tailFactor e)
  calc
    |P| = ‖∫ u, laplaceBase t u ^ l ∂ν‖ := by
      rw [← hLaplace, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∫ u, ‖laplaceBase t u ^ l‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ u, tailFactor e * (t ^ (4 * e) + u ^ (4 * e)) ∂ν := by
      apply integral_mono_ae hNormInt hRhsInt
      filter_upwards [hSupport] with u hu
      rw [Complex.norm_pow]
      exact laplace_power_bound hl ht hu (norm_nonneg _) (laplaceBase_sq_norm ht u)
    _ = tailFactor e * (t ^ (4 * e) + realMoment ν (4 * e)) := by
      rw [integral_const_mul, integral_add hConstInt hMomentInt, integral_const]
      simp [realMoment, measureReal_def]

/-- The all-degree tail inequality from the normalized Laplace formula and
    the endpoint-inclusive exactness of the quadrature. -/
theorem interior_abs_le_of_laplace {ι : Type*} (s : Finset ι) (ρ t P : ι → ℝ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure ν] {e l : ℕ} {w r : ℝ}
    (hl : 4 * e ≤ l) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) (ht : ∀ i ∈ s, |t i| ≤ r)
    (htUnit : ∀ i ∈ s, (t i) ^ 2 ≤ 1)
    (hMass : w + ∑ i ∈ s, ρ i = 1)
    (hQuad : w + ∑ i ∈ s, ρ i * t i ^ (2 * e) = realMoment μ (2 * e))
    (hSupport : ∀ᵐ u ∂ν, u ^ 2 ≤ 1)
    (hLaplace : ∀ i ∈ s, LaplaceFormula ν l (t i) (P i)) :
    (∑ i ∈ s, ρ i * |P i|) ≤
      tailFactor e * (r ^ (2 * e) * realMoment μ (2 * e) + realMoment ν (4 * e)) := by
  have hU : 0 ≤ realMoment ν (4 * e) := by
    apply integral_nonneg
    intro u
    change 0 ≤ u ^ (4 * e)
    have hExp : 4 * e = 2 * (2 * e) := by omega
    rw [hExp, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  exact interior_abs_le s ρ t P hw hr hU hρ ht hMass hQuad
    (fun i hi => abs_le_tail_moment ν hSupport hl (htUnit i hi) (hLaplace i hi))

/-- Positivity of the full quadrature evaluation at every high degree once
    the two normalized moment bounds have been established. -/
theorem pole_plus_interior_pos_of_laplace {ι : Type*} (s : Finset ι) (ρ t P : ι → ℝ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure ν] {e l : ℕ} {M r : ℝ}
    (he : 2 ≤ e) (hl : 4 * e ≤ l) (hM : 0 < M) (hr : 0 ≤ r)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) (ht : ∀ i ∈ s, |t i| ≤ r)
    (htUnit : ∀ i ∈ s, (t i) ^ 2 ≤ 1)
    (hMass : M⁻¹ + ∑ i ∈ s, ρ i = 1)
    (hQuad : M⁻¹ + ∑ i ∈ s, ρ i * t i ^ (2 * e) = realMoment μ (2 * e))
    (hSupport : ∀ᵐ u ∂ν, u ^ 2 ≤ 1)
    (hLaplace : ∀ i ∈ s, LaplaceFormula ν l (t i) (P i))
    (hTEnvelope : M * tailFactor e * (r ^ (2 * e) * realMoment μ (2 * e)) ≤ (33 / 64 : ℝ) ^ e)
    (hUEnvelope : M * tailFactor e * realMoment ν (4 * e) ≤ (33 / 64 : ℝ) ^ e) :
    0 < M⁻¹ + ∑ i ∈ s, ρ i * P i :=
  pole_plus_interior_pos s ρ P he hM hρ
    (interior_abs_le_of_laplace s ρ t P μ ν hl (inv_nonneg.mpr hM.le) hr hρ ht htUnit
      hMass hQuad hSupport hLaplace) hTEnvelope hUEnvelope

#print axioms laplaceBase_sq_norm
#print axioms abs_le_tail_moment
#print axioms interior_abs_le_of_laplace
#print axioms pole_plus_interior_pos_of_laplace

end NikovaTail
