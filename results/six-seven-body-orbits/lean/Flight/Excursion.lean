import Flight.Discharge
import Flight.PositiveTail

/-! # A completed excursion from local payments

The payment estimates are needed on truncated arcs only. The endpoint
hypothesis concerns arbitrarily small radii and is used only if there
is no boundary hit before the end of the orbit. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {v l t L R J T M C : ℝ} {q u : ℝ → Config (Fin n)} {z : FullPhase (Fin n)}

lemma within_join {x : ℝ} (h : WithinCaps d hm v R J q u (Icc l t))
    (h' : WithinCaps d hm v R J q u (Icc t x)) : WithinCaps d hm v R J q u (Icc l x) := by
  have join {P : ℝ → Prop} (ha : ∀ y ∈ Icc l t, P y) (hb : ∀ y ∈ Icc t x, P y)
      (y : ℝ) (hy : y ∈ Icc l x) : P y :=
    (le_total y t).elim (fun e => ha y ⟨hy.1,e⟩) fun e => hb y ⟨e,hy.2⟩
  exact ⟨join h.radius h'.radius,join h.sep h'.sep,join h.speed h'.speed,join h.spin h'.spin⟩

lemma boundary_before_end (hα : α = 1) (hv : 1 ≤ v)
    (he : ∀ i, 2*s n v ≤ Real.sqrt (m i) * (qScale n v/2))
    (hz : z ∈ Ending m M T) (hex : z ∉ BoundedEnding hm M T)
    (hL : ¬ Reaches m z L) (h₀ : (q 0,u 0) = z) (hr : Regular m q u (Ico 0 L))
    (ht : t ∈ Ico 0 L) (ha : ¬capHit d hm v R J q u t) (ha' : d.S hm (q t) < 2*s n v)
    (hn : WithinCaps d hm v R J q u (Ico t L) →
      ∃ σ : ℝ, 0 < σ ∧ ∀ x ∈ Ico t L, σ ≤ d.S hm (q x)) :
    ∃ b ∈ Ioo t L, capHit d hm v R J q u b ∨ 2*s n v ≤ d.S hm (q b) := by
  by_contra! h
  have hi : WithinCaps d hm v R J q u (Ico t L) := by
    have hf (x) (hx : x ∈ Ico t L) : ¬capHit d hm v R J q u x ∧ d.S hm (q x) < 2*s n v := by
      rcases hx.1.eq_or_lt with e|e
      · subst x; exact ⟨ha,ha'⟩
      exact h x ⟨e,hx.2⟩
    refine ⟨fun x hx => (hf x hx).2.le,?_,?_,?_⟩
    · intro x hx
      exact ((le_separation d hm).mp (le_of_not_ge fun e => (hf x hx).1 (.inl e))).2
    · intro x hx
      rw [outer_iff]
      exact fun i => le_of_not_ge fun e => (hf x hx).1 (.inr (.inl ⟨i,e⟩))
    exact fun x hx i j => le_of_not_ge fun e => (hf x hx).1 (.inr (.inr ⟨i,j,e⟩))
  obtain ⟨σ,hσ,hmin⟩ := hn hi
  have hp : 0 < qScale n v := Real.rpow_pos_of_pos (zero_lt_one.trans_le hv) _
  obtain ⟨x,hx,hlt⟩ := small_on_tail hm hα hp d hz hex hL h₀ hr ht hi.speed hi.sep
    (fun x hx => half_separated d hm he (hi.radius x hx) le_rfl) hσ
  exact hlt.not_ge (hmin x hx)

lemma excursion (hα : α = 1) (hv : 1 ≤ v) (hR : 0 < R) (hJ : 0 < J)
    (he : ∀ i, 2*s n v ≤ Real.sqrt (m i) * (qScale n v/2))
    (hh : h n v < 2*s n v)
    (hz : z ∈ Ending m M T) (hex : z ∉ BoundedEnding hm M T)
    (hL : ¬ Reaches m z L) (h₀ : (q 0,u 0) = z) (hr : Regular m q u (Ico 0 L))
    (hl : 0 ≤ l) (ht : t < L) (hi : Incoming hm v q u d l t) (ha : Anchor d hm v R J q u t)
    (hn : WithinCaps d hm v (2*R) (2*J) q u (Ico t L) →
      ∃ σ : ℝ, 0 < σ ∧ ∀ x ∈ Ico t L, σ ≤ d.S hm (q x))
    (hback : ∀ x ∈ Ico l t, WithinCaps d hm v (2*R) (2*J) q u (Icc x t) →
      capBudget d hm v R J q u x t)
    (hfwd : ∀ x ∈ Ioo t L, WithinCaps d hm v (2*R) (2*J) q u (Icc l x) →
      capBudget d hm v R J q u t x) :
    ∃ r ∈ Ioo t L, WithinCaps d hm v (2*R) (2*J) q u (Icc l r) ∧ d.S hm (q r) = 2*s n v := by
  have hsafe := anchor_safe d hm (zero_lt_one.trans_le hv) hR hJ ha
  have hs := hi.hits.trans_lt hh
  have ht₀ := hl.trans hi.lt.le
  have reg {a b : ℝ} (ha : 0 ≤ a) (hb : b < L) : Regular m q u (Icc a b) :=
    hr.mono fun _ hx => ⟨ha.trans hx.1,hx.2.trans_lt hb⟩
  have hrad (x) (hx : x ∈ Icc l t) : d.S hm (q x) ≤ 2*s n v := by
    rcases hx.1.eq_or_lt with e|h₁
    · subst x; exact hi.enters.le
    rcases hx.2.eq_or_lt with e|h₂
    · subst x; exact hs.le
    exact (hi.interior x ⟨h₁,h₂⟩).2.le
  have hin := incoming_caps d hm (reg hl ht) hrad hsafe fun x hx hc =>
    (no_cap d hm hα hv hR hJ he hx.2.le (reg (hl.trans hx.1) ht) hc
      (hback x hx hc) (.inr ha)).1
  obtain ⟨b,hb,hb'⟩ := boundary_before_end d hm hα hv he hz hex hL h₀ hr ⟨ht₀,ht⟩ hsafe hs hn
  obtain ⟨r,hr',hc,hs'⟩ := outgoing_caps d hm hb.1 (reg ht₀ hb.2) hsafe hs hb' fun x hx hc =>
    (no_cap d hm hα hv hR hJ he hx.1.le (reg ht₀ (hx.2.trans_lt hb.2)) hc
      (hfwd x ⟨hx.1,hx.2.trans_lt hb.2⟩ (within_join d hm hin hc)) (.inl ha)).2
  exact ⟨r,⟨hr'.1,hr'.2.trans_lt hb.2⟩,within_join d hm hin hc,hs'⟩

lemma visit_of_excursion {r : ℝ} (hl : 0 ≤ l) (hr : r ≤ T)
    (hreg : Regular m q u (Icc l r)) (hi : Incoming hm v q u d l t) (htr : t < r)
    (hc : WithinCaps d hm v R J q u (Icc l r)) (hs : d.S hm (q r) = 2*s n v)
    (hx : d.OuterBound hm (q t) R) (hR : 0 ≤ R) (hv : R ≤ C*v)
    (hp : (1+T)*R ≤ C*v) (hj : J ≤ C*lam n v)
    (hmom : ∀ x ∈ Icc l r, h n v ≤ d.S hm (q x) →
      ∀ w, d.Same w → w.Closest (q x) → ‖w.p hm (u x)‖ ≤ C*v) :
    VisitBounds hm v C q u ⟨l,r,d⟩ := by
  refine ⟨hi.enters,hs,⟨t,⟨hi.lt,htr⟩,hi.hits.le⟩,hc.radius,hc.sep,
    fun x h i j => (hc.spin x h i j).trans hj,?_,?_,hmom⟩
  · change ∀ x ∈ Icc l r, d.OuterBound hm (q x) (C*v)
    intro x h
    rw [outer_iff]
    intro i
    have disp {a b : ℝ} (ha : l ≤ a) (hb : b ≤ r) (hab : a ≤ b) :
        ‖d.collapse hm (q b) i-d.collapse hm (q a) i‖ ≤ T*R := by
      have hsub := Icc_subset_Icc ha hb
      exact (outer_displacement d hm hab (hreg.mono hsub)
        (fun y hy => hc.speed y (hsub hy)) i).trans (mul_le_mul_of_nonneg_right (by linarith) hR)
    have hxt : ‖d.collapse hm (q x) i-d.collapse hm (q t) i‖ ≤ T*R := by
      rcases le_total x t with he|he
      · rw [norm_sub_rev]; exact disp h.1 htr.le he
      exact disp hi.lt.le h.2 he
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hxt ((outer_iff d hm).mp hx i)).trans
      (by linarith only [hp]))
  change ∀ x ∈ Icc l r, d.OuterBound hm (u x) (C*v)
  exact fun x h => (outer_iff d hm).mpr fun i => ((outer_iff d hm).mp (hc.speed x h) i).trans hv

end SixSeven.Flight
