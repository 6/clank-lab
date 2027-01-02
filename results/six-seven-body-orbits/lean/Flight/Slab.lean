import Flight.Continue
import Flight.Duration

/-! # A completed launch pays the full departure rate -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable [Setting] {n : ℕ} {d : Triple n} {m : Fin n → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config (Fin n)} {H R Q V B a b c C T Δ : ℝ}

structure SlabParams (d : Triple n) (hm : ∀ i, 0 < m i) (B V Q R H Δ c C T : ℝ) : Prop where
  runway : Runway d hm B V Q R H (s n V) Δ
  large : 1 ≤ V
  sep : qScale n V ≤ Q
  radius : s n V ≤ Q
  spin : spinCost d hm B ≤ C
  hard : c ≤ hardCoeff d hm
  low : c*speedCut V ≤ V/2
  high : 3 ≤ C
  speed : 2*R ≤ C*V
  pos : R + T*(2*R) ≤ C*V

lemma FastRegion.slabPoint (hg : FastRegion d hm B V Q (2*R) H q u (Icc a b))
    (hα : α = 1) (h : SlabParams d hm B V Q R H Δ c C T)
    (hl : Launch d hm B V q u a b) (ha : d.OuterBound hm (q a) R)
    (ht : b-a ≤ T) (hr : ∀ t ∈ Icc a b, d.S hm (q t) ≤ 2*s n V)
    (hb : s n V ≤ d.S hm (q b)) :
    outgoing hm c C V d (q b,u b) ∧ V/2 ≤ ‖d.p hm (u b)‖ := by
  have hx := right_mem_Icc.mpr hl.le
  have hh := hl.band b hx
  have hV := hg.positive
  have hR := h.runway.speed
  have hp := (hg.leaving hα hl (h.runway.sign.trans hb)).2
  have hs := hg.sep b hx
  refine ⟨⟨hh.closest,hp,hb,hr _ hx,⟨fun i hi => h.sep.trans (hs.1 i hi),
    fun i j hi hj he => h.sep.trans (hs.2 i j hi hj he)⟩,?_,?_,
    (hg.hard hα hx (hl.above _ hx) hh).trans
      (neg_le_neg (mul_le_mul_of_nonneg_right h.hard (sq_nonneg V))),
    h.low.trans hh.low,hh.high.trans (mul_le_mul_of_nonneg_right h.high hV.le)⟩,hh.low⟩
  · intro i j
    refine (hg.slabSpin hα hl hr h.radius i j).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul h.spin (inverse_le_lam n h.large) (by positivity) (by linarith [h.high])
  have hu := hg.exterior b hx
  have hq : d.OuterBound hm (q b) (C*V) := by
    rw [outer_iff]
    intro i
    have hd := (outer_displacement d hm hl.le hg.regular hg.exterior i).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hd
      ((outer_iff d hm).mp ha i)).trans (by linarith only [h.pos]))
  exact ⟨hq.1,hu.1.trans h.speed,fun i hi => ⟨hq.2 i hi,(hu.2 i hi).trans h.speed⟩⟩

theorem FastRegion.slab (hg : FastRegion d hm B V Q (2*R) H q u (Icc a b))
    (hα : α = 1) (h : SlabParams d hm B V Q R H Δ c C T)
    (hl : Launch d hm B V q u a b) (ha : d.OuterBound hm (q a) R)
    (ht : b-a ≤ T) (hb : 2*s n V ≤ d.S hm (q b)) :
    ∃ l r, a ≤ l ∧ r ≤ b ∧ l < r ∧ d.S hm (q l) = s n V ∧ d.S hm (q r) = 2*s n V ∧
      ∀ t ∈ Ioc l r, outgoing hm c C V d (q t,u t) ∧ V/2 ≤ ‖d.p hm (u t)‖ := by
  have hs : 0 < s n V := Real.rpow_pos_of_pos hg.positive _
  have hc := S_continuous hm hg.regular d
  have hx := hl.start.le.trans h.runway.start
  obtain ⟨e,he,he',hu⟩ := first_upper hl.le hc (hx.trans (by linarith : s n V ≤ 2*s n V)) hb
  obtain ⟨l,r,h₁,h₂,h₃,h₄,h₅,h₆⟩ := band_up he.1 (hc.mono (Icc_subset_Icc_right he.2))
    (by linarith : s n V < 2*s n V) hx he'.ge
  refine ⟨l,r,h₁,h₃.trans he.2,h₂,h₄,h₅,fun t h' => ?_⟩
  have hy : t ∈ Icc a b := ⟨h₁.trans h'.1.le,h'.2.trans (h₃.trans he.2)⟩
  exact (hg.mono (Icc_subset_Icc_right hy.2)).slabPoint hα h (hl.truncate hy) ha
    (by linarith [hy.2]) (fun _ h => hu _ (Icc_subset_Icc_right (h'.2.trans h₃) h))
    (h₆ t (Ioc_subset_Icc_self h')).1

end SixSeven.Flight
