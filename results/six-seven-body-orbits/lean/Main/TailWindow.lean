import Main.Outgoing

/-! Continue backward over a fixed short window. The lower barrier on the
radius prevents the left end from being truncated by the deep visit. -/
noncomputable section
namespace SixSeven.Last
open Set

lemma positive_tail {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hb : 0 < f b)
    (h : ∀ t ∈ Icc a b, (∀ y ∈ Icc t b, 0 ≤ f y) → 0 < f t) :
    ∀ t ∈ Icc a b, 0 < f t := by
  intro t ht
  by_contra! hn
  have hc : IsCompact {x | x ∈ Icc a b ∧ f x ≤ 0} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hf continuousOn_const)
      (fun _ hx => hx.1)
  obtain ⟨x,⟨hx,hfx⟩,hx'⟩ := hc.exists_isGreatest ⟨t,ht,hn⟩
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hx.2
    (hf.mono (Icc_subset_Icc_left hx.1)) (show (0 : ℝ) ∈ Icc (f x) (f b) from ⟨hfx,hb.le⟩)
  have : z ≤ x := hx' ⟨⟨hx.1.trans hz.1,hz.2⟩,hz'.le⟩
  have he := this.antisymm hz.1
  subst z
  refine (hfx.not_gt (h x hx ?_))
  intro r hr
  by_contra! hh
  have he := (show r ≤ x from hx' ⟨⟨hx.1.trans hr.1,hr.2⟩,hh.le⟩).antisymm hr.1
  exact hh.ne (he ▸ hz')

lemma window {a b L : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ 0) (hb : 0 < f b)
    (h : ∀ t ∈ Icc a b, b-t ≤ L → (∀ y ∈ Icc t b, 0 ≤ f y) → 0 < f t) :
    a < b-L ∧ ∀ t ∈ Icc (b-L) b, 0 < f t := by
  have hp := positive_tail (hf.mono (Icc_subset_Icc_left (le_max_left a (b-L)))) hb
    (fun t ht => h t ⟨(le_max_left _ _).trans ht.1,ht.2⟩
      (by linarith [(le_max_right _ _).trans ht.1]))
  rcases lt_or_ge a (b-L) with hl | hl
  · rw [max_eq_right hl.le] at hp
    exact ⟨hl,hp⟩
  rw [max_eq_left hl] at hp
  exact (ha.not_gt (hp a ⟨le_rfl,hab⟩)).elim

lemma outgoing {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Icc a b)) (hm : f a ≤ f b) (hn : ∀ x ∈ Icc a b, g x ≠ 0) :
    ∀ x ∈ Icc a b, 0 < g x := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Ioo_subset_Icc_self hx))
  have hp : 0 ≤ g y := he.symm ▸ div_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hab.le)
  intro x hx
  by_contra! h
  obtain ⟨z,hz,hz'⟩ := isPreconnected_Icc.intermediate_value hx (Ioo_subset_Icc_self hy)
    hg (show (0 : ℝ) ∈ Icc (g x) (g y) from ⟨h,hp⟩)
  exact hn z hz hz'

end SixSeven.Last
