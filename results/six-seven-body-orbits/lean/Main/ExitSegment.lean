import Main.ExitGrowth

noncomputable section
namespace SixSeven.Last
open NBody Set
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {w : Triple n} {v c C K : ℝ} {q u : ℝ → Config (Fin n)} {b : Visit n}

structure Segment (w : Triple n) (v c C K : ℝ) (q u : ℝ → Config (Fin n)) (b : Visit n) : Prop where
  law : α = 1
  motion : Kinematics hm
  scale : Scale hm w v c C
  width : Width hm w c K
  positive : 0 < c
  coeff : 0 < K
  regular : Regular m q u (Icc b.entry b.exit)
  visit : VisitBounds hm v C q u b
  same : b.triple.Same w
  energy : w.e hm (q b.exit) (u b.exit) < -0.6*v^2
  var : ∀ t ∈ Icc b.entry b.exit,
    |w.Hstar hm (q t) (u t) / v^2 - w.Hstar hm (q b.exit) (u b.exit) / v^2| ≤ 1/10

namespace Segment
variable (H : Segment hm w v c C K q u b)
include H

lemma change {a : ℝ} (ha : a ∈ Icc b.entry b.exit)
    (ht : b.exit-a ≤ s n v/(K * max (speedCut v) ‖w.p hm (u b.exit)‖))
    (hg : ∀ t ∈ Icc a b.exit, Good hm w v c (q t) (u t)) :
    let W := max (speedCut v) ‖w.p hm (u b.exit)‖
    |‖w.p hm (u b.exit)‖ - ‖w.p hm (u a)‖| ≤ W/2 ∧
    w.e hm (q a) (u a) < -(0.3*v^2) := by
  have hp := drift_small hm H.law H.positive H.coeff H.width H.scale ha.2
    (H.regular.mono (Icc_subset_Icc_left ha.1)) hg (le_max_left _ _) ht
  have h := drift_cost H.scale.one (le_max_left _ _) (w.my hm).μ_pos (le_max_right _ _)
    (norm_nonneg _) (norm_nonneg _) hp
  exact ⟨h.1,energy_strict hm H.scale (hg a ⟨le_rfl,ha.2⟩) (hg b.exit ⟨ha.2,le_rfl⟩)
    H.energy (H.var a ha) h.2⟩

lemma radius {a : ℝ} (ha : a ∈ Icc b.entry b.exit)
    (ht : b.exit-a ≤ s n v/(K * max (speedCut v) ‖w.p hm (u b.exit)‖))
    (hg : ∀ t ∈ Icc a b.exit, Good hm w v c (q t) (u t)) :
    s n v < w.S hm (q a) := by
  let W := max (speedCut v) ‖w.p hm (u b.exit)‖
  have hw : 0 < W := (cut_pos H.scale.layer.positive).trans_le (le_max_left _ _)
  have hK := H.coeff
  have hr := H.regular.mono (Icc_subset_Icc_left ha.1)
  have hder (t) (ht' : t ∈ Icc a b.exit) :
      ‖radial hm w (q t) (u t)/w.S hm (q t)‖ ≤ K*W/2 := by
    rw [Real.norm_eq_abs]
    refine radial_bound hm H.width H.scale (hg t ht') (le_max_left _ _) ?_
    have h := (H.change hm ⟨ha.1.trans ht'.1,ht'.2⟩
      ((sub_le_sub_left ht'.1 _).trans ht) (fun y hy => hg y (Icc_subset_Icc_left ht'.1 hy))).1
    have : ‖w.p hm (u b.exit)‖ ≤ W := le_max_right _ _
    change |_ - _| ≤ W/2 at h
    linarith only [(abs_le.mp h).1,this,hw]
  have h := (convex_Icc a b.exit).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h => (H.motion.deriv w hr h).hasDerivWithinAt) hder
    (left_mem_Icc.mpr ha.2) (right_mem_Icc.mpr ha.2)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha.2),
    ← H.same.S_eq hm,H.visit.leaves] at h
  have h' : K*W/2*(b.exit-a) ≤ s n v/2 := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ K*W/2)).trans_eq ?_
    change K*W/2*(s n v/(K*W)) = _
    field_simp
  linarith only [(abs_le.mp h).2,h',s_pos n H.scale.layer.positive]

lemma direction {a : ℝ} (ha : a ∈ Ico b.entry b.exit)
    (hg : ∀ t ∈ Icc a b.exit, Good hm w v c (q t) (u t))
    (hp : ∀ t ∈ Icc a b.exit, speedCut v/2 ≤ ‖w.p hm (u t)‖) :
    ∀ t ∈ Icc a b.exit, 0 < radial hm w (q t) (u t) := by
  have hr := H.regular.mono (Icc_subset_Icc_left ha.1)
  have hs (t) (ht : t ∈ Icc a b.exit) :=
    (s_pos n H.scale.layer.positive).trans_le (hg t ht).lower
  have hq : ContinuousOn q (Icc a b.exit) :=
    fun t ht => (hr.position t ht).continuousAt.continuousWithinAt
  have hu : ContinuousOn u (Icc a b.exit) :=
    fun t ht => (hr.velocity t ht).continuousAt.continuousWithinAt
  have hR : ContinuousOn (fun t => radial hm w (q t) (u t)) (Icc a b.exit) := by
    unfold radial Triple.px Triple.x Triple.p Triple.y Triple.g PairMass.center
    fun_prop
  have hS : ContinuousOn (fun t => w.S hm (q t)) (Icc a b.exit) :=
    fun t ht => (H.motion.deriv w hr ht).continuousAt.continuousWithinAt
  have hm' : w.S hm (q a) ≤ w.S hm (q b.exit) := by
    rw [← H.same.S_eq hm (q b.exit),H.visit.leaves]
    exact (hg a ⟨le_rfl,ha.2.le⟩).upper
  have hn (t) (ht : t ∈ Icc a b.exit) : radial hm w (q t) (u t) / w.S hm (q t) ≠ 0 := by
    refine div_ne_zero (radial_fast hm H.scale (hg t ht) ?_ (hp t ht)) (hs t ht).ne'
    rw [← H.same.spin_eq hm]
    exact H.visit.spin t (Icc_subset_Icc_left ha.1 ht)
  intro t ht
  exact (div_pos_iff_of_pos_right (hs t ht)).mp
    (outgoing ha.2 (fun _ h => H.motion.deriv w hr h)
      (hR.div hS (fun _ h => (hs _ h).ne')) hm' hn t ht)

end Segment
end SixSeven.Last
