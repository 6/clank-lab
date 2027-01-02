import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B: the product test on translated intervals

We use two thin rectangles along the axes and integrate the remaining two
pieces in the first coordinate. Only the lengths of the original intervals
enter the rectangle bounds.
-/

set_option autoImplicit false

namespace Planar.Strips

open MeasureTheory Set
open scoped ENNReal

private def wing (d R t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc d R ∧ |p.2| ≤ t / p.1}

private theorem wing_area {d R t : ℝ} (hd : 0 < d) (hdR : d ≤ R) (ht : 0 ≤ t) :
    (volume.prod volume) (wing d R t) = ENNReal.ofReal (2 * t * Real.log (R / d)) := by
  have hm : MeasurableSet (wing d R t) :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_le continuous_snd.abs.measurable (measurable_const.div measurable_fst))
  have hs : ∀ x : ℝ, volume (Prod.mk x ⁻¹' wing d R t) =
      (Icc d R).indicator (fun u => ENNReal.ofReal (2 * t * u⁻¹)) x := by
    intro x
    by_cases hx : x ∈ Icc d R
    · have he : Prod.mk x ⁻¹' wing d R t = Icc (-(t / x)) (t / x) := by
        ext y
        change (x ∈ Icc d R ∧ |y| ≤ t / x) ↔ _
        rw [and_iff_right hx, abs_le, mem_Icc]
      rw [he, Real.volume_Icc, indicator_of_mem hx]
      congr 1
      ring
    · have he : Prod.mk x ⁻¹' wing d R t = ∅ := by
        ext y
        change (x ∈ Icc d R ∧ |y| ≤ t / x) ↔ _
        simp only [hx, false_and, notMem_empty, iff_self]
      rw [he, measure_empty, indicator_of_notMem hx]
  have hc : ContinuousOn (fun x : ℝ => 2 * t * x⁻¹) (Icc d R) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun _ hx => (hd.trans_le hx.1).ne')
  have hn : 0 ≤ᵐ[volume.restrict (Icc d R)] (fun x : ℝ => 2 * t * x⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hx0 : 0 < x := hd.trans_le hx.1
    change 0 ≤ 2 * t * x⁻¹
    positivity
  have hz : (0 : ℝ) ∉ uIcc d R := by
    rw [uIcc_of_le hdR]
    exact fun h => hd.not_ge h.1
  rw [Measure.prod_apply hm]
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    hc.integrableOn_Icc hn, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hdR, integral_inv hz]

/-- Outside the two rectangles of half-width `d = t / R`, the first
coordinate has absolute value between `d` and `R`. -/
private theorem cover (I J : Set ℝ) {d R t : ℝ} (hd : 0 < d) (hRd : R * d = t) :
    {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ J ∧ |p.1 * p.2| ≤ t} ⊆
      ((I ×ˢ Icc (-d) d) ∪ (Icc (-d) d ×ˢ J)) ∪
        (wing d R t ∪ Neg.neg ⁻¹' wing d R t) := by
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  change |x * y| ≤ t at hxy
  rw [abs_mul] at hxy
  by_cases hys : |y| ≤ d
  · exact Or.inl (Or.inl ⟨hx, abs_le.mp hys⟩)
  by_cases hxs : |x| ≤ d
  · exact Or.inl (Or.inr ⟨abs_le.mp hxs, hy⟩)
  have hx0 : 0 < |x| := hd.trans (lt_of_not_ge hxs)
  have hxr : |x| ≤ R := by
    apply le_of_mul_le_mul_right _ hd
    rw [hRd]
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge hys) hx0.le).trans hxy
  have h : |x| ∈ Icc d R ∧ |y| ≤ t / |x| :=
    ⟨⟨le_of_not_ge hxs, hxr⟩, (le_div_iff₀ hx0).mpr (by rwa [mul_comm])⟩
  rcases le_total 0 x with hx' | hx'
  · rw [abs_of_nonneg hx'] at h
    exact Or.inr (Or.inl h)
  · rw [abs_of_nonpos hx'] at h
    right
    right
    change -x ∈ Icc d R ∧ |-y| ≤ t / -x
    rwa [abs_neg]

private theorem area_zero (I J : Set ℝ) :
    (volume.prod volume) {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ J ∧ |p.1 * p.2| ≤ 0} = 0 := by
  have h : {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ J ∧ |p.1 * p.2| ≤ 0} ⊆
      (({0} : Set ℝ) ×ˢ J) ∪ (I ×ˢ ({0} : Set ℝ)) := by
    rintro p ⟨hx, hy, hp⟩
    rcases mul_eq_zero.mp (abs_nonpos_iff.mp hp) with h₁ | h₂
    · exact Or.inl ⟨h₁, hy⟩
    · exact Or.inr ⟨hx, h₂⟩
  refine le_zero_iff.mp ((measure_mono h).trans ((measure_union_le _ _).trans ?_))
  simp [Measure.prod_prod]

/-- The product test for arbitrary sets of Lebesgue measure at most `R`.
No regularity of the two sets is needed for this upper bound. -/
theorem product_area_le {I J : Set ℝ} {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hI : volume I ≤ ENNReal.ofReal R) (hJ : volume J ≤ ENNReal.ofReal R) :
    (volume.prod volume) {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ J ∧ |p.1 * p.2| ≤ t} ≤
      ENNReal.ofReal (4 * t * (1 + max 0 (Real.log (R ^ 2 / t)))) := by
  rcases le_or_gt (R ^ 2) t with hbig | hsmall
  · have hsub : {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ J ∧ |p.1 * p.2| ≤ t} ⊆ I ×ˢ J :=
      fun _ h => ⟨h.1, h.2.1⟩
    refine (measure_mono hsub).trans ?_
    rw [Measure.prod_prod]
    refine (mul_le_mul' hI hJ).trans ?_
    rw [← ENNReal.ofReal_mul hR]
    apply ENNReal.ofReal_le_ofReal
    have hlog := le_max_left (0 : ℝ) (Real.log (R ^ 2 / t))
    nlinarith [mul_nonneg ht hlog]
  rcases ht.eq_or_lt with rfl | ht'
  · rw [area_zero]
    exact bot_le
  have hR' : 0 < R := hR.lt_of_ne (by
    intro he
    rw [← he, zero_pow (by decide : 2 ≠ 0)] at hsmall
    exact ht.not_gt hsmall)
  let d := t / R
  have hd : 0 < d := div_pos ht' hR'
  have hdR : d ≤ R := (div_le_iff₀ hR').mpr (by simpa [sq] using hsmall.le)
  have hRd : R * d = t := mul_div_cancel₀ t hR'.ne'
  have hratio : R / d = R ^ 2 / t := by rw [div_div_eq_mul_div, sq]
  have hlog : 0 ≤ Real.log (R ^ 2 / t) := Real.log_nonneg ((one_le_div ht').mpr hsmall.le)
  have hrect : ENNReal.ofReal R * volume (Icc (-d) d) = ENNReal.ofReal (2 * t) := by
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul hR]
    congr 1
    rw [← hRd]
    ring
  refine (measure_mono (cover I J hd hRd)).trans ((measure_union_le _ _).trans ?_)
  have hsum : 4 * t * (1 + max 0 (Real.log (R ^ 2 / t))) =
      (2 * t + 2 * t) + (2 * t * Real.log (R ^ 2 / t) + 2 * t * Real.log (R ^ 2 / t)) := by
    rw [max_eq_right hlog]
    ring
  rw [hsum, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · refine (measure_union_le _ _).trans ?_
    rw [Measure.prod_prod, Measure.prod_prod, mul_comm _ (volume J), ← hrect]
    exact add_le_add (mul_le_mul_left hI _) (mul_le_mul_left hJ _)
  · refine (measure_union_le _ _).trans ?_
    rw [Measure.measure_preimage_neg, wing_area hd hdR ht, hratio]

/-- Appendix B, product test. The left endpoints `a` and `b` are arbitrary.
The logarithm is natural, with positive part written as `max 0`. The estimate
includes `t = 0` and degenerate intervals. -/
theorem product_area_Icc (a b : ℝ) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    (volume.prod volume)
      {p : ℝ × ℝ | p.1 ∈ Icc a (a + R) ∧ p.2 ∈ Icc b (b + R) ∧ |p.1 * p.2| ≤ t} ≤
      if R * t = 0 then 0 else
        ENNReal.ofReal (4 * t * (1 + max 0 (Real.log (R ^ 2 / t)))) := by
  split
  · rename_i h
    rcases mul_eq_zero.mp h with rfl | rfl
    · have hsub : {p : ℝ × ℝ | p.1 ∈ Icc a (a + 0) ∧ p.2 ∈ Icc b (b + 0) ∧
          |p.1 * p.2| ≤ t} ⊆ Icc a (a + 0) ×ˢ Icc b (b + 0) :=
        fun _ hp => ⟨hp.1, hp.2.1⟩
      exact (measure_mono hsub).trans (by simp)
    · exact (area_zero _ _).le
  apply product_area_le hR ht <;> simp [Real.volume_Icc]

end Planar.Strips
