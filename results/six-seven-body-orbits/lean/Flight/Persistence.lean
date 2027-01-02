import Flight.FastImpulse

/-! # Continuation across closest-label changes and speed band boundaries

The weak band is used only on a closed subinterval. Its two end
inequalities improve strictly by the impulse bound. Energy excludes
ties before any label switch could occur. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

lemma positive_from_right {a b : ℝ} {f : ℝ → ℝ} (_hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hb : 0 < f b)
    (h : ∀ x ∈ Icc a b, (∀ y ∈ Icc x b, 0 ≤ f y) → 0 < f x) :
    ∀ x ∈ Icc a b, 0 < f x := by
  intro x hx
  obtain ⟨t,ht,he,hd⟩ := tight_entry hx.2 (hf.neg.mono (Icc_subset_Icc_left hx.1)) (neg_lt_zero.mpr hb)
  have hh := h t ⟨hx.1.trans ht.1,ht.2⟩ fun y hy => neg_nonpos.mp (hd y hy)
  rcases he with he|he
  · rwa [← he]
  exact False.elim (hh.ne' (neg_eq_zero.mp he))

lemma positive_from_left {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : 0 < f a)
    (h : ∀ x ∈ Icc a b, (∀ y ∈ Icc a x, 0 ≤ f y) → 0 < f x) :
    ∀ x ∈ Icc a b, 0 < f x := by
  have hf' : ContinuousOn (fun t => f (-t)) (Icc (-b) (-a)) :=
    hf.comp continuous_neg.continuousOn fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h' := positive_from_right (neg_le_neg hab) hf' (by simpa) (by
    intro x hx hh
    exact h (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩ fun y hy => by
      simpa using hh (-y) ⟨by linarith [hy.2],by linarith [hy.1]⟩)
  intro x hx
  simpa using h' (-x) ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : ℝ → Config (Fin n)} {H R Q V B a b : ℝ} {I : Set ℝ}

def margin (V : ℝ) (q u : Config (Fin n)) :=
  min (min (‖q d.k-q d.i‖ - ‖d.x q‖) (‖q d.k-q d.j‖ - ‖d.x q‖))
    (min (‖d.p hm u‖ - V/2) (3*V - ‖d.p hm u‖))

lemma margin_continuous (V : ℝ) (hr : Regular m q u I) :
    ContinuousOn (fun t => margin d hm V (q t) (u t)) I := by
  have hq : ContinuousOn q I := fun t ht => (hr.position t ht).continuousAt.continuousWithinAt
  have hp : ContinuousOn (fun t => d.p hm (u t)) I :=
    fun t ht => (p_deriv d hm hr ht).continuousAt.continuousWithinAt
  unfold margin Triple.x
  fun_prop

lemma band_of_margin {x y : Config (Fin n)} (h : 0 ≤ margin d hm V x y) :
    FastBand d hm V x y := by
  simp only [margin,le_min_iff,sub_nonneg] at h
  exact ⟨h.1,h.2.1,h.2.2⟩

variable {d hm}

lemma FastRegion.improve (h : FastRegion d hm B V Q R H q u I)
    (hα : α = 1) {t : ℝ} (ht : t ∈ I) (hr : d.lower hm * (B/V^2) ≤ d.S hm (q t))
    (hc : d.Closest (q t)) {P : Space} (hp : ‖P‖ ∈ Icc V (2*V))
    (hi : ‖d.p hm (u t)-P‖ < V/2) : 0 < margin d hm V (q t) (u t) := by
  have hd := (abs_lt.mp ((abs_norm_sub_norm_le _ _).trans_lt hi))
  have hV := h.positive
  have hl : V/2 < ‖d.p hm (u t)‖ := by linarith [hp.1]
  have hu : ‖d.p hm (u t)‖ < 3*V := by linarith [hp.2]
  have he := (h.unique hα ht hr ⟨hc,hl.le,hu.le⟩).1
  simp only [margin,lt_min_iff,sub_pos]
  exact ⟨he,hl,hu⟩

theorem FastRegion.persist (h : FastRegion d hm B V Q R H q u (Icc a b))
    (hα : α = 1) (hab : a ≤ b)
    (hr : ∀ t ∈ Icc a b, d.lower hm * (B/V^2) ≤ d.S hm (q t))
    {s : ℝ} (hs : s = a ∨ s = b)
    (hc : d.Closest (q s)) (hp : ‖d.p hm (u s)‖ ∈ Icc V (2*V)) :
    ∀ t ∈ Icc a b, FastBand d hm V (q t) (u t) := by
  have hs' : s ∈ Icc a b := hs.elim (fun e => e.symm ▸ left_mem_Icc.mpr hab)
    (fun e => e.symm ▸ right_mem_Icc.mpr hab)
  have h₀ := h.improve hα hs' (hr s hs') hc hp (by rw [sub_self,norm_zero]; exact half_pos h.positive)
  have hpos : ∀ t ∈ Icc a b, 0 < margin d hm V (q t) (u t) := by
    rcases hs with rfl|rfl
    · refine positive_from_left hab (margin_continuous d hm V h.regular) h₀ ?_
      intro x hx hm'
      have hb := fun y hy => band_of_margin d hm (hm' y hy)
      have he : Icc s x ⊆ Icc s b := Icc_subset_Icc_right hx.2
      exact h.improve hα hx (hr x hx) (hb x (right_mem_Icc.mpr hx.1)).closest hp
        ((h.mono he).impulse hα hx.1 (fun y hy => hr y (he hy)) hb)
    refine positive_from_right hab (margin_continuous d hm V h.regular) h₀ ?_
    intro x hx hm'
    have hb := fun y hy => band_of_margin d hm (hm' y hy)
    have he : Icc x s ⊆ Icc a s := Icc_subset_Icc_left hx.1
    exact h.improve hα hx (hr x hx) (hb x (left_mem_Icc.mpr hx.2)).closest hp
      (by rw [norm_sub_rev]; exact (h.mono he).impulse hα hx.2 (fun y hy => hr y (he hy)) hb)
  exact fun t ht => band_of_margin d hm (hpos t ht).le

end SixSeven.Flight
