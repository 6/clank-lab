import Flight.OuterMotion

/-! # Traversals of a closed band in either time direction -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped ENNReal

variable {a b l r : ℝ} {f : ℝ → ℝ}

lemma band_up (hab : a ≤ b) (h : ContinuousOn f (Icc a b)) (hlr : l < r)
    (ha : f a ≤ l) (hb : r ≤ f b) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ f s = l ∧ f t = r ∧
      ∀ x ∈ Icc s t, f x ∈ Icc l r := by
  obtain ⟨t,⟨ht,ht'⟩,htm⟩ := (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq h (continuousOn_const (c := r))) (fun _ hx => hx.1)).exists_isLeast
    (intermediate_value_Icc hab h ⟨ha.trans hlr.le,hb⟩)
  have hc := h.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨s,⟨hs,hs'⟩,hsm⟩ := (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hc (continuousOn_const (c := l))) (fun _ hx => hx.1)).exists_isGreatest
    (intermediate_value_Icc ht.1 hc ⟨ha,hlr.le.trans ht'.ge⟩)
  have hst : s < t := hs.2.lt_of_ne fun e => hlr.ne (hs'.symm.trans ((congrArg f e).trans ht'))
  refine ⟨s,t,hs.1,hst,ht.2,hs',ht',?_⟩
  intro x hx
  have hax := hs.1.trans hx.1
  constructor
  · by_contra! hn
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx.2 (hc.mono (Icc_subset_Icc_left hax))
      ⟨hn.le,hlr.le.trans ht'.ge⟩
    have hys := hsm ⟨⟨hax.trans hy.1,hy.2⟩,he⟩
    exact hn.ne (by rwa [le_antisymm (hy.1.trans hys) hx.1])
  by_contra! hn
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hax (hc.mono (Icc_subset_Icc_right hx.2))
    ⟨ha.trans hlr.le,hn.le⟩
  have hty := htm ⟨⟨hy.1,hy.2.trans (hx.2.trans ht.2)⟩,he⟩
  exact hn.ne (by rw [le_antisymm hx.2 (hty.trans hy.2),ht'])

lemma band_crossing (hab : a ≤ b) (h : ContinuousOn f (Icc a b)) (hlr : l < r)
    (he : (f a ≤ l ∧ r ≤ f b) ∨ (f b ≤ l ∧ r ≤ f a)) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ |f t-f s| = r-l ∧
      ∀ x ∈ Icc s t, f x ∈ Icc l r := by
  rcases he with he | he
  · obtain ⟨s,t,hs,hst,ht,hs',ht',hh⟩ := band_up hab h hlr he.1 he.2
    exact ⟨s,t,hs,hst,ht,by rw [hs',ht',abs_of_pos (sub_pos.mpr hlr)],hh⟩
  obtain ⟨s,t,hs,hst,ht,hs',ht',hh⟩ := band_up hab h.neg (neg_lt_neg hlr)
    (neg_le_neg he.2) (neg_le_neg he.1)
  simp only [Pi.neg_apply,neg_inj,mem_Icc,neg_le_neg_iff] at hs' ht' hh
  exact ⟨s,t,hs,hst,ht,by rw [hs',ht',abs_sub_comm,abs_of_pos (sub_pos.mpr hlr)],
    fun x hx => ⟨(hh x hx).2,(hh x hx).1⟩⟩

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : ℝ → Config (Fin n)} {R : ℝ}

lemma separation_drop (hab : a ≤ b) (hr : Regular m q u (Icc a b))
    (hu : ∀ t ∈ Icc a b, d.OuterBound hm (u t) R) (hR : 0 ≤ R) :
    |separation d hm (q b) - separation d hm (q a)| ≤ 2*(b-a)*R := by
  have hd (i) := outer_displacement d hm hab hr hu i
  have h (e : Fin n × Fin n) :
      |testDistance d hm e (q b) - testDistance d hm e (q a)| ≤ 2*(b-a)*R := by
    unfold testDistance
    split
    · refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans ((add_le_add (hd _) (hd _)).trans_eq (by ring))
    simp only [sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hab)) hR
  unfold separation
  erw [Finset.inf'_apply,Finset.inf'_apply]
  rw [abs_le]
  constructor
  · erw [le_sub_iff_add_le,Finset.le_inf'_iff]
    intro i hi
    linarith [(abs_le.mp (h i)).1,Finset.inf'_le (f := fun e => testDistance d hm e (q a)) hi]
  erw [sub_le_iff_le_add',← sub_le_iff_le_add,Finset.le_inf'_iff]
  intro i hi
  linarith [(abs_le.mp (h i)).2,Finset.inf'_le (f := fun e => testDistance d hm e (q b)) hi]

end SixSeven.Flight
