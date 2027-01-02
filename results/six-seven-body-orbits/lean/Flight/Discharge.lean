import Flight.Caps

/-! Excluding the first hit of an outer or spin cap, in either direction.
The integrated majorant can include a visit-specific large-separation
allowance for spin. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped ENNReal

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : ℝ → Config (Fin n)} {a b v R J t : ℝ}

structure Anchor (v R J : ℝ) (q u : ℝ → Config (Fin n)) (t : ℝ) : Prop where
  sep : 2 * qScale n v ≤ separation d hm (q t)
  speed : d.OuterBound hm (u t) R
  spin : ∀ i j, |d.spin hm (q t) (u t) i j| ≤ J

lemma anchor_safe (hv : 0 < v) (hR : 0 < R) (hJ : 0 < J) (h : Anchor d hm v R J q u t) :
    ¬ capHit d hm v (2*R) (2*J) q u t := by
  rintro (hs|⟨i,hi⟩|⟨i,j,hij⟩)
  · have hp : 0 < qScale n v := Real.rpow_pos_of_pos hv _
    linarith only [hp,hs,h.sep]
  · linarith only [hR,hi,(outer_iff d hm).mp h.speed i]
  linarith only [hJ,hij,h.spin i j]

def capBudget (v R J : ℝ) (q u : ℝ → Config (Fin n)) (a b : ℝ) : Prop :=
  ∃ G : ℝ → ℝ≥0∞, (∫⁻ t in Ioc a b, G t) < 1 ∧
    ∀ t ∈ Ioc a b,
      ENNReal.ofReal (accelerationRate m (separation d hm (q t))/R) ≤ G t ∧
      (separation d hm (q t) ∈ Icc (qScale n v) (2*qScale n v) →
        ENNReal.ofReal (2*(2*R)/qScale n v) ≤ G t) ∧
      ∀ i j, |d.spin hm (q t) (u t) i j| ∈ Icc J (2*J) →
        ENNReal.ofReal (spinRate m (d.S hm (q t)) (separation d hm (q t))/J) ≤ G t

theorem no_cap (hα : α = 1) (hv : 1 ≤ v) (hR : 0 < R) (hJ : 0 < J)
    (he : ∀ i, 2*s n v ≤ Real.sqrt (m i) * (qScale n v/2))
    (hab : a ≤ b) (hr : Regular m q u (Icc a b))
    (hc : WithinCaps d hm v (2*R) (2*J) q u (Icc a b)) (hp : capBudget d hm v R J q u a b)
    (ha : Anchor d hm v R J q u a ∨ Anchor d hm v R J q u b) :
    ¬capHit d hm v (2*R) (2*J) q u a ∧ ¬capHit d hm v (2*R) (2*J) q u b := by
  have hv' := zero_lt_one.trans_le hv
  have hq : 0 < qScale n v := Real.rpow_pos_of_pos hv' _
  have hi := isolated_on d hm hv he hc.radius hc.sep
  obtain ⟨G,hg,hG⟩ := hp
  have hf : ¬ ((Anchor d hm v R J q u a ∧ capHit d hm v (2*R) (2*J) q u b) ∨
      (Anchor d hm v R J q u b ∧ capHit d hm v (2*R) (2*J) q u a)) := by
    intro hit
    apply hg.not_ge
    rcases hit with ⟨h,hs|⟨i,hu⟩|⟨i,j,hj⟩⟩|⟨h,hs|⟨i,hu⟩|⟨i,j,hj⟩⟩
    · exact separation_charge d hm hab hr (by positivity) hc.speed hq (.inr ⟨hs,h.sep⟩)
        fun x hx => (hG x hx).2.1
    · refine acceleration_charge d hm hα hab hr hi hR i ?_ (fun x hx => (hG x hx).1)
      linarith only [hu,(outer_iff d hm).mp h.speed i,
        norm_le_norm_sub_add (d.collapse hm (u b) i) (d.collapse hm (u a) i)]
    · exact spin_charge d hm hα hab hr hi hJ i j (.inl ⟨h.spin i j,hj⟩)
        fun x hx => (hG x hx).2.2 i j
    · exact separation_charge d hm hab hr (by positivity) hc.speed hq (.inl ⟨hs,h.sep⟩)
        fun x hx => (hG x hx).2.1
    · refine acceleration_charge d hm hα hab hr hi hR i ?_ (fun x hx => (hG x hx).1)
      rw [norm_sub_rev]
      linarith only [hu,(outer_iff d hm).mp h.speed i,
        norm_le_norm_sub_add (d.collapse hm (u a) i) (d.collapse hm (u b) i)]
    exact spin_charge d hm hα hab hr hi hJ i j (.inr ⟨h.spin i j,hj⟩)
      fun x hx => (hG x hx).2.2 i j
  rcases ha with h|h
  · exact ⟨anchor_safe d hm hv' hR hJ h,fun hh => hf (.inl ⟨h,hh⟩)⟩
  exact ⟨fun hh => hf (.inr ⟨h,hh⟩),anchor_safe d hm hv' hR hJ h⟩

end SixSeven.Flight
