import Probe.Arms

open MeasureTheory
noncomputable section
namespace Probe

variable {w r f : Density} {t p I J : ℝ}

/-- Discarded currents on either side have the appropriate sign. -/
theorem Rising.truncate (hw : Rising w t I J) {S : Set ℝ} (hs : MeasurableSet S)
    (out : ∀ e, e ∉ S → (e-p) * w e ≥ 0) :
    heat (S.indicator w) - p * mass (S.indicator w) ≤ J - p * I := by
  have h := center_mono (q := p) (hw.reg.cut hs) hw.reg (by
    intro e
    by_cases he : e ∈ S
    · simp [he]
    · simpa [he] using out e he)
  rw [hw.net] at h
  exact h.trans (sub_le_sub_right hw.passive _)

theorem Rising.truncate_left (hw : Rising w t I J) {S : Set ℝ} (hs : MeasurableSet S) :
    heat (S.indicator w) - t * mass (S.indicator w) ≤ J - t * I := by
  apply hw.truncate hs
  intro e _
  rcases le_total e t with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (hw.below e h)
  · exact mul_nonneg (sub_nonneg.mpr h) (hw.above e h)

theorem Rising.truncate_right (hw : Rising w t I J) (htp : t ≤ p) :
    heat ((Set.Icc t p).indicator w) - p * mass ((Set.Icc t p).indicator w)
      ≤ J - p * I := by
  apply hw.truncate measurableSet_Icc
  intro e he
  by_cases h : t ≤ e
  · have he' : p ≤ e := le_of_not_ge (fun hu => he ⟨h, hu⟩)
    exact mul_nonneg (sub_nonneg.mpr he') (hw.above e h)
  · have he' := le_of_not_ge h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (he'.trans htp)) (hw.below e he')

theorem Falling.truncate_left (hr : Falling r p I J) (htp : t ≤ p) :
    J - t * I ≤ heat ((Set.Icc t p).indicator r) - t * mass ((Set.Icc t p).indicator r) := by
  have h := center_mono (q := t) hr.reg (hr.reg.cut (measurableSet_Icc (a := t) (b := p))) (by
    intro e
    by_cases he : e ∈ Set.Icc t p
    · simp [he]
    rw [Set.indicator_of_notMem he, mul_zero]
    by_cases h : t ≤ e
    · have he' : p ≤ e := le_of_not_ge (fun hu => he ⟨h, hu⟩)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (hr.above e he')
    · have he' := le_of_not_ge h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he') (hr.below e (he'.trans htp)))
  rw [hr.net] at h
  exact (sub_le_sub_right hr.passive _).trans h

theorem lower_band {S : Set ℝ} (hf : Regular f) (hs : MeasurableSet S)
    (hf' : ∀ e ∈ S, 0 ≤ f e) (hl : ∀ e ∈ S, t ≤ e) :
    t * mass (S.indicator f) ≤ heat (S.indicator f) := by
  apply sub_nonneg.mp
  rw [← center_eq t (hf.cut hs)]
  apply integral_nonneg
  intro e
  change 0 ≤ (e-t) * S.indicator f e
  by_cases h : e ∈ S
  · rw [Set.indicator_of_mem h]
    exact mul_nonneg (sub_nonneg.mpr (hl e h)) (hf' e h)
  · simp [h]

theorem upper_band (hr : Falling r p I J) (t : ℝ) :
    heat ((Set.Icc t p).indicator r) ≤ p * mass ((Set.Icc t p).indicator r) := by
  apply sub_nonpos.mp
  rw [← center_eq p (hr.reg.cut measurableSet_Icc)]
  apply integral_nonpos
  intro e
  change (e-p) * (Set.Icc t p).indicator r e ≤ 0
  by_cases h : e ∈ Set.Icc t p
  · rw [Set.indicator_of_mem h]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) (hr.below e h.2)
  · simp [h]

/-- The two paths together can supply every particle of positive probe current. -/
theorem capacity (hw : Rising w t I J) (hr : Falling r p I J) (hi : 0 < I) :
    t < p ∧ I ≤ mass ((Set.Icc t p).indicator w) + mass ((Set.Icc t p).indicator r) := by
  have htp : t < p := lt_of_mul_lt_mul_right ((hw.strict hi).trans_le hr.bound) hi.le
  refine ⟨htp, le_of_mul_le_mul_left ?_ (sub_pos.mpr htp)⟩
  have hw' := lower_band (S := Set.Icc t p) hw.reg measurableSet_Icc
     (fun e he => hw.above e he.1) (t := t) (fun _ he => he.1)
  linarith only [hw.truncate_right htp.le, hr.truncate_left htp.le, hw', upper_band hr t]

end Probe
