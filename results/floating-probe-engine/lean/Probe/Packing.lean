import Probe.Band

open MeasureTheory
noncomputable section
namespace Probe

/-- An elastic current with the required zeroth moment, and pointwise
headroom given by cap. -/
def Fits (cap : Density) (I J : ℝ) : Prop :=
  ∃ g : Density, Regular g ∧ mass g = I ∧ heat g ≤ J ∧
    ∀ e, 0 ≤ g e ∧ g e ≤ cap e

variable {cap f g w r : Density} {I J p t : ℝ}

/-- If enough current remains after restriction, scale it down. -/
theorem scale_to_fit (hf : Regular f) (hi : 0 < I)
    (hm : I ≤ mass f) (h : t * mass f ≤ heat f)
    (h' : heat f - t * mass f ≤ J - t * I)
    (hb : ∀ e, 0 ≤ f e ∧ f e ≤ cap e) : Fits cap I J := by
  have hpos : 0 < mass f := hi.trans_le hm
  let k := I / mass f
  have hk : 0 ≤ k := (div_pos hi hpos).le
  have h1 : k ≤ 1 := (div_le_one hpos).mpr hm
  have hm' : k * mass f = I := div_mul_cancel₀ I hpos.ne'
  refine ⟨times k f, hf.times k, (mass_times k f).trans hm', ?_, ?_⟩
  · rw [heat_times]
    have hh := mul_le_of_le_one_left (sub_nonneg.mpr h) h1
    linarith only [hh, h', congrArg (t * ·) hm']
  · intro e
    exact ⟨mul_nonneg hk (hb e).1,
      (mul_le_of_le_one_left (hb e).1 h1).trans (hb e).2⟩

/-- Otherwise fill the deficit with part of the second current. -/
theorem fill_to_fit (hf : Regular f) (hg : Regular g)
    (hm : mass f < I) (hc : I ≤ mass f + mass g)
    (h : heat g ≤ p * mass g) (h' : heat f - p * mass f ≤ J - p * I)
    (hb : ∀ e, 0 ≤ f e ∧ 0 ≤ g e ∧ f e + g e ≤ cap e) : Fits cap I J := by
  have hpos : 0 < mass g := by linarith
  let k := (I - mass f) / mass g
  have hk : 0 ≤ k := (div_pos (sub_pos.mpr hm) hpos).le
  have h1 : k ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hm' : k * mass g = I - mass f := div_mul_cancel₀ _ hpos.ne'
  refine ⟨f + times k g, hf.plus (hg.times k), ?_, ?_, ?_⟩
  · rw [mass_add hf (hg.times k), mass_times, hm']
    ring
  · rw [heat_add hf (hg.times k), heat_times]
    linarith only [mul_le_mul_of_nonneg_left h hk, h', congrArg (p * ·) hm']
  · intro e
    obtain ⟨h₁,h₂,h₃⟩ := hb e
    exact ⟨add_nonneg h₁ (mul_nonneg hk h₂),
      (add_le_add le_rfl (mul_le_of_le_one_left h₂ h1)).trans h₃⟩

theorem half_line (hw : Rising w t I J) (hi : 0 < I)
    (hn : ∀ e, 0 ≤ cap e) (hb : ∀ e, t ≤ e → w e ≤ cap e) :
    Fits cap I J := by
  have h : I ≤ mass ((Set.Ici t).indicator w) := by
    rw [← hw.net]
    refine integral_mono hw.reg.m0 (hw.reg.m0.indicator measurableSet_Ici) ?_
    intro e
    by_cases he : e ∈ Set.Ici t
    · simp [he]
    rw [Set.indicator_of_notMem he]
    exact hw.below e (le_of_not_ge he)
  refine scale_to_fit (hw.reg.cut measurableSet_Ici) hi h
    (lower_band hw.reg measurableSet_Ici (fun e he => hw.above e he)
      (t := t) (fun _ he => he)) (hw.truncate_left measurableSet_Ici) ?_
  intro e
  by_cases he : e ∈ Set.Ici t
  · rw [Set.indicator_of_mem he]
    exact ⟨hw.above e he, hb e he⟩
  · simp [he, hn e]

theorem finite_band (hw : Rising w t I J) (hr : Falling r p I J) (hi : 0 < I)
    (hn : ∀ e, 0 ≤ cap e) (hb : ∀ e, t ≤ e → e ≤ p → w e + r e ≤ cap e) :
    Fits cap I J := by
  obtain ⟨ht,hc⟩ := capacity hw hr hi
  have h : ∀ e, 0 ≤ (Set.Icc t p).indicator w e ∧ 0 ≤ (Set.Icc t p).indicator r e ∧
      (Set.Icc t p).indicator w e + (Set.Icc t p).indicator r e ≤ cap e := by
    intro e
    by_cases he : e ∈ Set.Icc t p
    · simp only [Set.indicator_of_mem he]
      exact ⟨hw.above e he.1, hr.below e he.2, hb e he.1 he.2⟩
    · simp [he, hn e]
  rcases le_or_gt I (mass ((Set.Icc t p).indicator w)) with hm | hm
  · refine scale_to_fit (hw.reg.cut measurableSet_Icc) hi hm
      (lower_band hw.reg measurableSet_Icc (fun e he => hw.above e he.1)
        (t := t) (fun _ he => he.1)) (hw.truncate_left measurableSet_Icc) ?_
    intro e
    exact ⟨(h e).1, (le_add_of_nonneg_right (h e).2.1).trans (h e).2.2⟩
  · exact fill_to_fit (hw.reg.cut measurableSet_Icc) (hr.reg.cut measurableSet_Icc)
      hm hc (upper_band hr t) (hw.truncate_right ht.le) h

end Probe
