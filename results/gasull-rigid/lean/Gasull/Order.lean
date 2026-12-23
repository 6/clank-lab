import Mathlib

/-! First-crossing lemmas and the ordering of two branches along a neutral orbit. -/

open Set Filter Topology

namespace Gasull

theorem eventually_right {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono x (fun y (hy : x < y) => ne_of_gt hy))
  filter_upwards [h1.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with y hy hxy
  have hxy' : 0 < y - x := sub_pos.2 hxy
  rw [slope_def_field] at hy
  have := (div_pos_iff_of_pos_right hxy').1 hy
  linarith

theorem eventually_left {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[<] x, f y < f x := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono x (fun y (hy : y < x) => ne_of_lt hy))
  filter_upwards [h1.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with y hy hxy
  have hxy' : y - x < 0 := sub_neg.2 hxy
  rw [slope_def_field] at hy
  rcases div_pos_iff.1 hy with h2 | h2 <;> linarith [h2.1, h2.2]

/-- The last point before `q` at which `f ≤ 0`. -/
theorem last_nonpos {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hf : ContinuousOn f (Icc p q))
    (hp : f p ≤ 0) (hq : 0 < f q) :
    ∃ s ∈ Ico p q, f s = 0 ∧ ∀ t ∈ Ioc s q, 0 < f t := by
  let S := Icc p q ∩ f ⁻¹' Iic 0
  have hS : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : S.Nonempty := ⟨p, ⟨le_rfl, hpq⟩, hp⟩
  have hbd : BddAbove S := ⟨q, fun x hx => hx.1.2⟩
  have hm : sSup S ∈ S := hS.csSup_mem hne hbd
  have hlt : sSup S < q := by
    refine lt_of_le_of_ne hm.1.2 fun h => ?_
    have := hm.2
    rw [h] at this
    exact absurd hq (not_lt.2 this)
  have hpos : ∀ t ∈ Ioc (sSup S) q, 0 < f t := by
    intro t ht
    by_contra hn
    exact absurd (le_csSup hbd ⟨⟨hm.1.1.trans ht.1.le, ht.2⟩, not_lt.1 hn⟩) (not_le.2 ht.1)
  refine ⟨sSup S, ⟨hm.1.1, hlt⟩, le_antisymm hm.2 ?_, hpos⟩
  have hc : ContinuousWithinAt f (Ioc (sSup S) q) (sSup S) :=
    (hf _ hm.1).mono fun x hx => ⟨hm.1.1.trans hx.1.le, hx.2⟩
  have : (𝓝[Ioc (sSup S) q] (sSup S)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
  exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht => (hpos t ht).le)

/-- The first point after `p` at which `f ≤ 0`. -/
theorem first_nonpos {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hf : ContinuousOn f (Icc p q))
    (hp : 0 < f p) (hq : f q ≤ 0) :
    ∃ s ∈ Ioc p q, f s = 0 ∧ ∀ t ∈ Ico p s, 0 < f t := by
  have hg : ContinuousOn (fun x => f (-x)) (Icc (-q) (-p)) :=
    hf.comp continuous_neg.continuousOn fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨s, hs, h0, h1⟩ := last_nonpos (neg_le_neg hpq) hg (by simpa using hq) (by simpa using hp)
  refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, h0, fun t ht => ?_⟩
  simpa using h1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- If `f` starts nonpositive and is strictly decreasing at each zero, it stays nonpositive. -/
theorem nonpos_of_zero {f : ℝ → ℝ} {p q : ℝ} (hf : ContinuousOn f (Icc p q)) (hp : f p ≤ 0)
    (hd : ∀ t ∈ Ico p q, f t = 0 → ∃ d, HasDerivAt f d t ∧ d < 0) :
    ∀ t ∈ Icc p q, f t ≤ 0 := by
  intro t ht
  by_contra hn
  obtain ⟨s, hs, h0, h1⟩ := last_nonpos ht.1 (hf.mono (Icc_subset_Icc_right ht.2)) hp (not_le.1 hn)
  obtain ⟨d, h2, h3⟩ := hd s ⟨hs.1, hs.2.trans_le ht.2⟩ h0
  have h4 := eventually_right h2.neg (neg_pos.2 h3)
  have h5 : ∀ᶠ y in 𝓝[>] s, y ∈ Ioc s t := Ioc_mem_nhdsGT hs.2
  obtain ⟨y, hy, hy'⟩ := (h4.and h5).exists
  have := h1 y hy'
  simp only [Pi.neg_apply] at hy
  linarith

/-- A function which starts nonnegative and grows whenever it is nonpositive is positive. -/
theorem pos_of_growth {f f' : ℝ → ℝ} {p q c : ℝ} (hf : ContinuousOn f (Icc p q)) (hp : 0 ≤ f p)
    (hd : ∀ t ∈ Ioc p q, HasDerivAt f (f' t) t) (hg : ∀ t ∈ Ioc p q, f t ≤ 0 → c * f t < f' t) :
    ∀ t ∈ Ioc p q, 0 < f t := by
  intro t1 ht1
  by_contra hn
  have hn := not_lt.1 hn
  let Z := fun t => f t * Real.exp (-c * t)
  have hZ : ContinuousOn Z (Icc p t1) :=
    (hf.mono (Icc_subset_Icc_right ht1.2)).mul (by fun_prop)
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨p, le_rfl, ht1.1.le⟩ hZ
  have hZ1 : Z t1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn (Real.exp_pos _).le
  have key : ∃ m ∈ Ioc p t1, (∀ x ∈ Icc p t1, Z m ≤ Z x) ∧ Z m ≤ 0 := by
    rcases eq_or_lt_of_le hm.1 with h | h
    · refine ⟨t1, ⟨ht1.1, le_rfl⟩, fun x hx => ?_, hZ1⟩
      have h3 : 0 ≤ Z m := h ▸ mul_nonneg hp (Real.exp_pos _).le
      exact (hZ1.trans h3).trans (hmin hx)
    · exact ⟨m, ⟨h, hm.2⟩, fun x hx => hmin hx, (hmin ⟨ht1.1.le, le_rfl⟩).trans hZ1⟩
  obtain ⟨m, hm, hmin, hm0⟩ := key
  have hmq : m ∈ Ioc p q := ⟨hm.1, hm.2.trans ht1.2⟩
  have hfm : f m ≤ 0 := by
    by_contra h
    exact absurd hm0 (not_le.2 (mul_pos (not_le.1 h) (Real.exp_pos _)))
  have h1 : HasDerivAt Z ((f' m - c * f m) * Real.exp (-c * m)) m := by
    have h := (hd m hmq).mul (((hasDerivAt_id' m).const_mul (-c)).exp)
    refine h.congr_deriv ?_
    ring
  have h2 := eventually_left h1 (mul_pos (sub_pos.2 (hg m hmq hfm)) (Real.exp_pos _))
  have h3 : ∀ᶠ y in 𝓝[<] m, y ∈ Ico p m := Ico_mem_nhdsLT hm.1
  obtain ⟨y, hy, hy'⟩ := (h2.and h3).exists
  exact absurd (hmin y ⟨hy'.1, hy'.2.le.trans hm.2⟩) (not_le.2 hy)

end Gasull
