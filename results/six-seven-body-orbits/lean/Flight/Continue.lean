import Flight.Runway
import Flight.PositiveTail

/-! # Continuation from a fast point to the upper radius -/

noncomputable section
namespace SixSeven.Flight
open NBody Set
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} {d : Triple n} {m : Fin n → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config (Fin n)} {H R Q V B a b c r Δ L M T : ℝ} {z : FullPhase (Fin n)}

omit [Setting] in
lemma join_interval {P : ℝ → Prop} (ha : ∀ t ∈ Icc a b, P t)
    (hb : ∀ t ∈ Icc b c, P t) (t) (ht : t ∈ Icc a c) : P t :=
  (le_total t b).elim (fun e => ha t ⟨ht.1,e⟩) (fun e => hb t ⟨e,ht.2⟩)

lemma FastRegion.join (h : FastRegion d hm B V Q R H q u (Icc a b))
    (h' : FastRegion d hm B V Q R H q u (Icc b c))
    (hr : Regular m q u (Icc a c)) : FastRegion d hm B V Q R H q u (Icc a c) :=
  ⟨h.threshold,h.positive,h.high,h.gap,hr,join_interval h.sep h'.sep,
    join_interval h.members h'.members,join_interval h.exterior h'.exterior,
    join_interval h.energy h'.energy⟩

lemma FastRegion.extend (h : FastRegion d hm B V Q R H q u (Icc a c)) (hα : α = 1)
    (hl : Launch d hm B V q u a b) (hbc : b ≤ c)
    (hp : ‖d.p hm (u b)‖ ∈ Icc V (2*V))
    (hb : d.lower hm * (B/V^2) < d.S hm (q b))
    (hs : takeoff d hm B/V^2 ≤ d.S hm (q b)) : Launch d hm B V q u a c := by
  have h₁ : FastRegion d hm B V Q R H q u (Icc a b) := h.mono (Icc_subset_Icc_right hbc)
  have h₂ : FastRegion d hm B V Q R H q u (Icc b c) := h.mono (Icc_subset_Icc_left hl.le)
  have hd := (h₁.leaving hα hl hs).1
  have hc := (hl.band b (right_mem_Icc.mpr hl.le)).closest
  have hx : ∀ x ∈ Icc b c, d.lower hm * (B/V^2) ≤ d.S hm (q x) := by
    have hf := (S_continuous hm h₂.regular d).sub (continuousOn_const (c := d.lower hm * (B/V^2)))
    refine fun x hx => (sub_pos.mp (positive_from_left hbc hf (sub_pos.mpr hb) ?_ x hx)).le
    intro t ht hh
    have he : FastRegion d hm B V Q R H q u (Icc b t) := h₂.mono (Icc_subset_Icc_right ht.2)
    have hr := fun y hy => sub_nonneg.mp (hh y hy)
    have hg := he.persist hα ht.1 hr (.inl rfl) hc hp
    have hy := ((he.arc hα hr hg).forward ht.1 hd.le).1
    have hsize := h₁.size hα (right_mem_Icc.mpr hl.le) (hl.above _ (right_mem_Icc.mpr hl.le))
      (hl.band _ (right_mem_Icc.mpr hl.le))
    have hV := h.positive
    have hB := h.threshold.pos
    have hU := upper_pos hm d
    have hL := d.lower_pos hm
    have hpc : 0 ≤ pairCost d hm := Real.sqrt_nonneg _
    have hj := hs.trans hsize
    rw [takeoff,mul_div_assoc] at hj
    have hy' := (le_of_mul_le_mul_left hj hL).trans hy
    have hu := d.xy_le hm (q t)
    apply sub_pos.mpr
    apply lt_of_mul_lt_mul_left _ hU.le
    refine lt_of_lt_of_le ?_ hu
    refine lt_of_lt_of_le ?_ (hy'.trans (le_add_of_nonneg_left (norm_nonneg _)))
    field_simp
    linarith [show 0 < d.upper hm*d.lower hm*B by positivity]
  exact ⟨hl.le.trans hbc,hl.start,join_interval hl.above hx,
    join_interval hl.band (h₂.persist hα hbc hx (.inl rfl) hc hp)⟩


theorem Runway.complete (h : Runway d hm B V Q R H r Δ) (hα : α = 1)
    (hz : z ∈ Ending m M T) (hex : z ∉ BoundedEnding hm M T)
    (hL : ¬ Reaches m z L) (h₀ : (q 0,u 0) = z) (hr : Regular m q u (Ico 0 L))
    (ha : 0 ≤ a) (hb : b < L)
    (he : ∀ t ∈ Ico 0 L, |totalEnergy m (q t) (u t)| ≤ H)
    (hg : FastRegion d hm B V Q (2*R) H q u (Icc a b)) (hl : Launch d hm B V q u a b)
    (hs : 2*Q ≤ separation d hm (q b)) (hu : d.OuterBound hm (u b) R)
    (hp : ‖d.p hm (u b)‖ ∈ Icc V (2*V))
    (hx : d.lower hm * (B/V^2) < d.S hm (q b))
    (hy : takeoff d hm B/V^2 ≤ d.S hm (q b)) :
    ∃ c ∈ Ico a L, FastRegion d hm B V Q (2*R) H q u (Icc a c) ∧
      Launch d hm B V q u a c ∧ 2*r ≤ d.S hm (q c) := by
  by_cases h₁ : 2*r ≤ d.S hm (q b)
  · exact ⟨b,⟨hl.le,hb⟩,hg,hl,h₁⟩
  have hb₀ := ha.trans hl.le
  have htFn (c) (hc : c ∈ Ico b L) (hd : c-b ≤ Δ) (hf : ∀ t ∈ Icc b c, d.S hm (q t) ≤ 2*r) :
      FastRegion d hm B V Q (2*R) H q u (Icc a c) ∧ Launch d hm B V q u a c := by
    have hi : Icc b c ⊆ Ico 0 L := fun _ ht => ⟨hb₀.trans ht.1,ht.2.trans_lt hc.2⟩
    have h' := hg.join (h.exterior hα hc.1 hd (hr.mono hi) hs hu hf fun _ ht => he _ (hi ht))
      (hr.mono fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hc.2⟩)
    exact ⟨h',h'.extend hα hl hc.1 hp hx hy⟩
  by_cases h₂ : ∃ c ∈ Ico b L, c-b ≤ Δ ∧ 2*r ≤ d.S hm (q c)
  · obtain ⟨c,hc,hd,hc'⟩ := h₂
    obtain ⟨t,ht,heq,hh⟩ := first_upper hc.1 (S_continuous hm
      (hr.mono fun _ hx => ⟨hb₀.trans hx.1,hx.2.trans_lt hc.2⟩) d) (not_le.mp h₁).le hc'
    have htl := ht.2.trans_lt hc.2
    obtain ⟨h',hl'⟩ := htFn t ⟨ht.1,htl⟩ (by linarith [ht.2]) hh
    exact ⟨t,⟨hl'.le,htl⟩,h',hl',heq.ge⟩
  push Not at h₂
  have hc (c) (hc : c ∈ Ico b L) (hd : c-b ≤ Δ) :=
    htFn c hc hd fun t ht =>
      (h₂ t ⟨ht.1,ht.2.trans_lt hc.2⟩ (by linarith [ht.2])).le
  have hΔ : 0 < Δ := by
    have hV := h.positive
    have hB := h.threshold.pos
    have hL' := d.lower_pos hm
    have hr' : 0 < r := lt_of_lt_of_le (by positivity) h.start
    have := travel_pos d hm
    exact lt_of_le_of_lt (by positivity) h.long
  rcases lt_or_ge (b+Δ) L with hd|hd
  · have hmem : b+Δ ∈ Ico b L := ⟨by linarith,hd⟩
    obtain ⟨h',hl'⟩ := hc _ hmem (by linarith)
    have htime := h'.travel hα hl' (hl.start.le.trans (h.start.trans
      (by linarith [d.S_nonneg hm (q b)]))) (h₂ _ hmem (by linarith)).le
    linarith [h.long,hl.le]
  have hfinal (t) (ht : t ∈ Ico b L) := hc t ht (by linarith [ht.2])
  have hmem (t) (ht : t ∈ Ico b L) := right_mem_Icc.mpr (hl.le.trans ht.1)
  have hV := h.positive
  have hB := h.threshold.pos
  have hlp := d.lower_pos hm
  obtain ⟨t,ht,hsmall⟩ := small_on_tail hm hα h.sep_pos d hz hex hL h₀ hr ⟨hb₀,hb⟩
    (fun t ht => (hfinal t ht).1.exterior t (hmem t ht))
    (fun t ht => (hfinal t ht).1.sep t (hmem t ht))
    (fun t ht => (hfinal t ht).1.members t (hmem t ht))
    (show 0 < d.lower hm * (B/V^2) by positivity)
  exact False.elim (hsmall.not_ge ((hfinal t ht).2.above t (hmem t ht)))

end SixSeven.Flight
