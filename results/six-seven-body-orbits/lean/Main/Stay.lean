import Main.ExitSegment

noncomputable section
namespace SixSeven.Last.Segment
open NBody Set
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {w : Triple n} {v c C K : ℝ} {q u : ℝ → Config (Fin n)} {b : Visit n}
    (H : Segment hm w v c C K q u b)
include H

lemma stay :
    let W := max (speedCut v) ‖w.p hm (u b.exit)‖
    let a := b.exit - s n v/(K*W)
    a ∈ Ico b.entry b.exit ∧ ∀ t ∈ Icc a b.exit,
      Good hm w v c (q t) (u t) ∧ w.e hm (q t) (u t) ≤ -(0.3*v^2) := by
  let W := max (speedCut v) ‖w.p hm (u b.exit)‖
  let L := s n v/(K*W)
  let f := fun t => min (w.S hm (q t) - s n v) (-(0.3*v^2)-w.e hm (q t) (u t))
  have hp := H.scale.layer.positive
  have hs := s_pos n hp
  have hw : 0 < W := (cut_pos hp).trans_le (le_max_left _ _)
  have hL : 0 < L := div_pos hs (mul_pos H.coeff hw)
  obtain ⟨x,hx,hd⟩ := H.visit.deep
  rw [H.same.S_eq hm] at hd
  have hf : ContinuousOn f (Icc x b.exit) := by
    have hS : ContinuousOn (fun t => w.S hm (q t)) (Icc b.entry b.exit) :=
      fun t ht => (H.motion.deriv w H.regular ht).continuousAt.continuousWithinAt
    have he : ContinuousOn (fun t => w.e hm (q t) (u t)) (Icc b.entry b.exit) :=
      H.regular.binding_cont w.hij
    apply ContinuousOn.mono (s := Icc b.entry b.exit) _ (Icc_subset_Icc_left hx.1.le)
    unfold f
    fun_prop
  have hf' : f x ≤ 0 := min_le_of_left_le (sub_nonpos.mpr (hd.trans H.scale.narrow))
  have hf'' : 0 < f b.exit := by
    refine lt_min ?_ (by linarith only [H.energy,sq_pos_of_pos hp])
    rw [← H.same.S_eq hm,H.visit.leaves]
    linarith
  have hg (t) (ht : t ∈ Icc b.entry b.exit) (h : 0 ≤ f t) : Good hm w v c (q t) (u t) := by
    obtain ⟨hs',he⟩ := le_min_iff.mp h
    exact good hm H.law H.motion H.positive H.scale (H.regular.free t ht) (sub_nonneg.mp hs')
      (by rw [← H.same.S_eq hm]; exact H.visit.inside t ht)
      (H.same.separated hm (H.visit.separated t ht)) (sub_nonneg.mp he)
  have hb (t) (ht : t ∈ Icc x b.exit) (hl : b.exit-t ≤ L)
      (h : ∀ y ∈ Icc t b.exit, 0 ≤ f y) : 0 < f t := by
    have ht' : t ∈ Icc b.entry b.exit := Icc_subset_Icc_left hx.1.le ht
    have h' := fun y hy => hg y (Icc_subset_Icc_left ht'.1 hy) (h y hy)
    exact lt_min (sub_pos.mpr (H.radius hm ht' hl h'))
      (sub_pos.mpr (H.change hm ht' hl h').2)
  obtain ⟨hl,h⟩ := window hx.2.le hf hf' hf'' hb
  have ha := (hx.1.trans hl).le
  refine ⟨⟨ha,sub_lt_self _ hL⟩,fun t ht => ?_⟩
  exact ⟨hg t (Icc_subset_Icc_left ha ht) (h t ht).le,
    sub_nonneg.mp (le_min_iff.mp (h t ht).le).2⟩

theorem crossing : LastCrossing hm v C K q u b w := by
  have h := H.stay hm
  have hs := s_pos n H.scale.layer.positive
  have hp := cut_pos H.scale.layer.positive
  have hK := H.coeff
  rcases le_or_gt ‖w.p hm (u b.exit)‖ (speedCut v) with hv|hv
  · rw [max_eq_left hv] at h
    left
    refine ⟨hv,?_⟩
    rw [← div_le_iff₀' (by positivity)]
    linarith only [h.1.1]
  rw [max_eq_right hv.le] at h
  let P := ‖w.p hm (u b.exit)‖
  have hP : 0 < P := hp.trans hv
  let a := b.exit - s n v/(K*P)
  have ha : a ∈ Ico b.entry b.exit := h.1
  have hg (t) (ht : t ∈ Icc a b.exit) := (h.2 t ht).1
  have hspeed (t) (ht : t ∈ Icc a b.exit) : P/2 ≤ ‖w.p hm (u t)‖ := by
    have h' := (H.change hm ⟨ha.1.trans ht.1,ht.2⟩ (by
      rw [max_eq_right hv.le]
      change b.exit-t ≤ s n v/(K*P)
      unfold a at ht
      linarith only [ht.1]) (fun y hy => hg y (Icc_subset_Icc_left ht.1 hy))).1
    rw [max_eq_right hv.le] at h'
    unfold P
    linarith only [(abs_le.mp h').2]
  have hd := H.direction hm ha hg (fun t ht => (div_le_div_of_nonneg_right hv.le (by norm_num : (0:ℝ) ≤ 2)).trans (hspeed t ht))
  refine Or.inr ⟨hv,a,ha,?_,fun t ht => ?_⟩
  · change s n v ≤ K*P*(b.exit-a)
    unfold a
    rw [sub_sub_cancel,mul_div_cancel₀ _ (by positivity)]
  have hi := Ioc_subset_Icc_self ht
  have ht' : t ∈ Icc b.entry b.exit := Icc_subset_Icc_left ha.1 hi
  have hl : SixSeven.h n v ≤ b.triple.S hm (q t) := by
    rw [H.same.S_eq hm]
    exact H.scale.narrow.trans (hg t hi).lower
  refine ⟨⟨(hg t hi).close,hd t hi,⟨(hg t hi).lower,(hg t hi).upper⟩,
    H.same.separated hm (H.visit.separated t ht'),?_,
    H.same.outer hm (H.visit.positions t ht'),H.same.outer hm (H.visit.velocities t ht'),
    (h.2 t hi).2,⟨?_,H.visit.momentum t ht' hl w H.same (hg t hi).close⟩⟩,hspeed t hi⟩
  · rw [← H.same.spin_eq hm]
    exact H.visit.spin t ht'
  · exact le_trans (by change 0.3 * speedCut v ≤ ‖w.p hm (u b.exit)‖/2; linarith) (hspeed t hi)

end SixSeven.Last.Segment
