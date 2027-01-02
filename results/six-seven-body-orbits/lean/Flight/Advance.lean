import Flight.Work

/-! # Continuation on every compact regular prefix

Clamp each inverse square at the provisional floor. These functions
are continuous even after a hypothetical first failure and agree with
the true integrands up to and including that failure. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Network MeasureTheory
open scoped Classical
variable [Setting] {n : ℕ} {m : Fin n → ℝ} {d : Triple n} {hm : ∀ i, 0 < m i}
  {p : Scene d hm} {a : Plan} {b : ℝ}

abbrev Test (d : Triple n) :=
  Bool ⊕ ({ij : Node d × Node d // link ij.1 ij.2} × Bool)

def floorRadius (p : Scene d hm) (a : Plan) (i j : Node d) :=
  p.net.start.J i j / (2*(turnFactor*a.R))

def truncated (p : Scene d hm) (a : Plan) (i j : Node d) (t : ℝ) :=
  1/(max (floorRadius p a i j) ‖diff p.net.x i j t‖)^2

def slack (p : Scene d hm) (a : Plan) : Test d → ℝ → ℝ
  | .inl true, t => -a.E - d.e hm (p.q t) (p.u t)
  | .inl false, t => a.B - ‖d.y hm (p.u t) - p.U t‖
  | .inr (ij,true), t => ‖diff p.net.x ij.val.1 ij.val.2 t‖ - floorRadius p a ij.val.1 ij.val.2
  | .inr (ij,false), t => 2*a.P/p.net.start.J ij.val.1 ij.val.2 -
      ∫ r in (0:ℝ)..t, truncated p a ij.val.1 ij.val.2 r

namespace Valid
variable (h : Valid p a)
include h

lemma factor : 0 < 2*(turnFactor*a.R) :=
  mul_pos two_pos (mul_pos turn_pos (zero_lt_one.trans_le h.margin.large))

lemma continuous (hr : Regular m p.q p.u (Icc 0 b)) (hb : 0 ≤ b) (k : Test d) :
    ContinuousOn (slack p a k) (Icc 0 b) := by
  rcases k with (_|_)|⟨⟨⟨i,j⟩,hl⟩,e⟩
  · have hy : ContinuousOn (fun t => d.y hm (p.u t)) (Icc 0 b) :=
      fun t ht => ((node_deriv d hm (hr.velocity t ht) (.inr true)).fun_sub
        (node_deriv d hm (hr.velocity t ht) (.inr false))).continuousAt.continuousWithinAt
    have hu : ContinuousOn p.U (Icc 0 b) :=
      fun t ht => (p.escape.vel t ht.1).continuousAt.continuousWithinAt
    exact continuousOn_const.sub (hy.sub hu).norm
  · exact continuousOn_const.sub (binding_continuous hm hr d.hij)
  have hx := ((p.motion hr).dx i j).norm
  cases e
  · have hp : 0 < floorRadius p a i j := div_pos (h.pos hl) h.factor
    have hc : ContinuousOn (truncated p a i j) (Icc 0 b) :=
      continuousOn_const.div ((continuousOn_const.sup hx).pow 2) fun t _ =>
        (sq_pos_of_pos (hp.trans_le (le_max_left _ _))).ne'
    have hi := hc.integrableOn_Icc (μ := volume)
    rw [←uIcc_of_le hb] at hi
    have hp' := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le hb] at hp'
    exact continuousOn_const.sub hp'
  exact hx.sub continuousOn_const

omit h in
lemma integral {i j : Node d} (hb : 0 ≤ b)
    (hf : ∀ t ∈ Icc 0 b, floorRadius p a i j ≤ ‖diff p.net.x i j t‖) :
    (∫ t in (0:ℝ)..b, truncated p a i j t) =
    ∫ t in (0:ℝ)..b, 1/‖diff p.net.x i j t‖^2 := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hb]
  intro t ht
  simp [truncated,max_eq_right (hf t ht)]

lemma from_slack (hb : b ∈ Icc 0 a.T) (hr : Regular m p.q p.u (Icc 0 b))
    (hs : ∀ t ∈ Icc 0 b, ∀ k, 0 ≤ slack p a k t) : Prefix p a b := by
  refine ⟨h,hb,hr,fun t ht => ⟨sub_nonneg.mp (hs t ht (.inl true)),
    sub_nonneg.mp (hs t ht (.inl false)),fun i j hl => ?_⟩⟩
  let e : {ij : Node d × Node d // link ij.1 ij.2} := ⟨(i,j),hl⟩
  have hf (r) (hu : r ∈ Icc 0 b) : floorRadius p a i j ≤ ‖diff p.net.x i j r‖ :=
    sub_nonneg.mp (hs r hu (.inr (e,true)))
  refine ⟨(div_le_iff₀' h.factor).mp (hf t ht),?_⟩
  rw [←integral (a := a) ht.1 (fun r hu => hf r ⟨hu.1,hu.2.trans ht.2⟩)]
  exact sub_nonneg.mp (hs t ht (.inr (e,false)))

lemma initial (k : Test d) : 0 < slack p a k 0 := by
  rcases k with (_|_)|⟨⟨⟨i,j⟩,hl⟩,e⟩
  · simpa [slack,p.second] using h.track
  · simp only [slack]; linarith only [h.binding,h.energy]
  change link i j at hl
  have hj := h.pos hl
  cases e
  · simp [slack,div_pos (mul_pos two_pos h.price) hj]
  have hv : ‖p.net.start.V i j‖ ≤ a.R := by
    have hu (l) : ‖p.net.u 0 l‖ ≤ a.C + p.shift :=
      (norm_add_le _ _).trans (add_le_add (h.speed l) (p.tail_at h.alpha 0 le_rfl l))
    exact (norm_sub_le _ _).trans ((add_le_add (hu i) (hu j)).trans
      (by linarith only [h.raw,h.cap]))
  have he : p.net.start.J i j ≤ ‖p.net.start.L i j‖ * a.R :=
    (area_le _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  apply sub_pos.mpr
  apply (div_lt_iff₀ h.factor).mpr
  change p.net.start.J i j < ‖p.net.start.L i j‖ * _
  nlinarith only [he,hj,mul_le_mul_of_nonneg_left h.margin.turn
    (mul_nonneg (norm_nonneg (p.net.start.L i j)) (zero_le_one.trans h.margin.large))]

end Valid

lemma Prefix.advance (h : Prefix p a b) (k : Test d) : 0 < slack p a k b := by
  rcases k with (_|_)|⟨⟨⟨i,j⟩,hl⟩,e⟩
  · exact sub_pos.mpr h.improves_track
  · exact sub_pos.mpr h.improves_binding
  change link i j at hl
  have he := h.improved_edge i j hl
  have hj := h.pos hl
  cases e
  · apply sub_pos.mpr
    change (∫ t in (0:ℝ)..b, truncated p a i j t) < 2*a.P / p.net.start.J i j
    rw [Valid.integral h.time.1 fun t ht => (div_le_iff₀' h.factor).mpr
      ((h.bounds t ht).2.2 _ _ hl).floor]
    exact he.budget.trans_lt (div_lt_div_of_pos_right (by linarith only [h.price]) hj)
  apply sub_pos.mpr
  apply (div_lt_iff₀' h.factor).mpr
  change p.net.start.J i j < _ * ‖diff p.net.x i j b‖
  nlinarith only [he.floor,hj]

lemma Valid.extend (h : Valid p a) (hb : b ∈ Icc 0 a.T)
    (hr : Regular m p.q p.u (Icc 0 b)) : Prefix p a b := by
  apply h.from_slack hb hr
  intro t ht k
  by_contra! hn
  have hr' := hr.mono (Icc_subset_Icc le_rfl ht.2)
  obtain ⟨u,hu,⟨j,hj⟩,-,hs⟩ := first_threshold ht.1 (slack p a)
    (h.continuous hr' ht.1) ⟨k,hn.le⟩
  have hp : 0 < u := hu.1.lt_of_ne fun e => (h.initial j).not_ge (e.symm ▸ hj)
  exact hj.not_gt ((h.from_slack ⟨hu.1,hu.2.trans (ht.2.trans hb.2)⟩
    (hr'.mono (Icc_subset_Icc le_rfl hu.2)) (hs hp)).advance j)

end SixSeven.Flight
