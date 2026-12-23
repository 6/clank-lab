import Gasull.Neutral

/-! The integral of `C P / u^3` is positive at multiplier one. -/

open Set Real Filter Topology

namespace Gasull

theorem cosh_add_div (z A : ℝ) : cosh (z + A)/cosh A = cosh z + sinh z*tanh A := by
  have := (cosh_pos A).ne'
  rw [cosh_add, tanh_eq_sinh_div_cosh]; field_simp

theorem bracket_pos {S R d σ D B V x : ℝ} (hS : 0 < S) (hR : 0 < R) (hd : 0 < d) (hσ : 0 < σ)
    (hσ2 : σ < 2) (hD : 0 < D) (hB : 0 < B) (hV : 0 < V) (hx : x = V - B) :
    0 < (S + d*R/2)*(sinh x + sinh B) + (σ*S/2)*(cosh x - cosh B) + (D*R/2)*sinh B := by
  have h1 : 0 < sinh x + sinh B - (cosh x - cosh B) := by
    have e : sinh x + sinh B - (cosh x - cosh B) = exp B - exp (-x) := by
      rw [sinh_eq, sinh_eq, cosh_eq, cosh_eq]; ring
    rw [e, sub_pos, exp_lt_exp]; linarith
  have h2 : 0 < sinh x + sinh B + (cosh x - cosh B) := by
    have e : sinh x + sinh B + (cosh x - cosh B) = exp x - exp (-B) := by
      rw [sinh_eq, sinh_eq, cosh_eq, cosh_eq]; ring
    rw [e, sub_pos, exp_lt_exp]; linarith
  have h3 : 0 < sinh B := sinh_pos_iff.2 hB
  have h4 : 0 < S*(1 - σ/2)*(sinh x + sinh B) := by
    have : 0 < 1 - σ/2 := by linarith
    have : 0 < sinh x + sinh B := by linarith
    positivity
  have h5 : 0 < S*(σ/2)*(sinh x + sinh B + (cosh x - cosh B)) := by positivity
  have h6 : 0 < d*R/2*(sinh x + sinh B) := by
    have : 0 < sinh x + sinh B := by linarith
    positivity
  have h7 : 0 < (D*R/2)*sinh B := by positivity
  nlinarith

namespace Neutral
variable {a b k l r : ℝ} {u P : ℝ → ℝ} (N : Neutral a b k l r u P)
include N

/-- The paired integrand in terms of the hyperbolic variables. -/
theorem integrand_eq (t : ℝ) :
    quad a l t*(P t/u t^3 + opp P t/opp u t^3)
      = speed a l u t*(2*exp (2*clock u P t)*(cosh (skew P t + 3*asym u t)/cosh (asym u t))) := by
  have hu := N.O.upos t
  have hv := N.O.vpos t
  have hw := N.O.wpos t
  have hP := N.Ppos t
  have hQ := N.Qpos t
  obtain ⟨X, hX⟩ : ∃ X, X = exp (skew P t) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = exp (asym u t) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = exp (2*clock u P t) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ exp_pos _
  have Y0 : 0 < Y := hY ▸ exp_pos _
  have eP : P t = mid u t*E*X := by
    have : log (P t) = log (mid u t) + 2*clock u P t + skew P t := by unfold clock skew; ring
    rw [← exp_log hP, this, exp_add, exp_add, exp_log hw, hE, hX]
  have eQ : opp P t = mid u t*E*X⁻¹ := by
    have : log (opp P t) = log (mid u t) + 2*clock u P t + -skew P t := by
      unfold clock skew; ring
    rw [← exp_log hQ, this, exp_add, exp_add, exp_log hw, hE, hX, exp_neg]
  have eY : opp u t = u t*Y^2 := by
    have : log (opp u t) = log (u t) + ((2:ℕ):ℝ)*asym u t := by unfold asym; push_cast; ring
    rw [← exp_log hv, this, exp_add, exp_log hu, hY, exp_nat_mul]
  have e1 : cosh (skew P t + 3*asym u t) = (X*Y^3 + X⁻¹*(Y^3)⁻¹)/2 := by
    rw [cosh_eq, neg_add, exp_add, exp_add, hX, hY, ← exp_nat_mul, ← exp_neg, ← exp_neg]
    push_cast; ring_nf
  have e2 : cosh (asym u t) = (Y + Y⁻¹)/2 := by rw [cosh_eq, hY, ← exp_neg]
  rw [e1, e2, ← hE, eP, eQ]
  unfold speed mid
  rw [eY]
  field_simp
  ring

/-- The paired curvature integral over a half turn is positive. -/
theorem half_pos : 0 < ∫ t in (0:ℝ)..π, quad a l t*(P t/u t^3 + opp P t/opp u t^3) := by
  obtain ⟨T, m, κ, ts, t1, t2, c1, c2, h10, h20, h1T, h2T, hy, H⟩ := N.exists_pair
  have hT : 0 < T := H.hm.trans H.hmT
  let G := fun t => quad a l t*(P t/u t^3 + opp P t/opp u t^3)
  have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (N.O.du t).continuousAt
  have cv : Continuous (opp u) := continuous_iff_continuousAt.2 fun t => (N.O.dv t).continuousAt
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (N.dP t).continuousAt
  have cQ : Continuous (opp P) := continuous_iff_continuousAt.2 fun t => (N.dQ t).continuousAt
  have cq : Continuous (quad a l) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_quad a l t).continuousAt
  have cA : Continuous (asym u) := continuous_iff_continuousAt.2 fun t => (N.O.dasym t).continuousAt
  have cs : Continuous (skew P) := continuous_iff_continuousAt.2 fun t => (N.dskew t).continuousAt
  have cG : Continuous G := cq.mul ((cP.div (cu.pow 3) fun t => pow_ne_zero _ (N.O.upos t).ne').add
    (cQ.div (cv.pow 3) fun t => pow_ne_zero _ (N.O.vpos t).ne'))
  let J := fun t => ∫ s in (0:ℝ)..t, G s
  have dJ : ∀ t, HasDerivAt J (G t) t := fun t => (cG.integral_hasStrictDerivAt 0 t).hasDerivAt
  have cJ : Continuous J := continuous_iff_continuousAt.2 fun t => (dJ t).continuousAt
  let s1 := fun y => skew P (t1 y)
  let s2 := fun y => skew P (t2 y)
  let A1 := fun y => asym u (t1 y)
  let A2 := fun y => asym u (t2 y)
  have hsp : ∀ {t}, quad a l t ≠ 0 → speed a l u t ≠ 0 := fun {t} h => by
    have := N.O.upos t; have := N.O.vpos t; have := N.O.wpos t
    unfold speed; positivity
  have ds1 : ∀ y ∈ Ioo 0 T, HasDerivAt s1 (2*tanh (A1 y)) y := fun y h =>
    comp_branch (N.dskew _) (hy y h).2.2.2.2.1 (hsp (hy y h).2.2.1)
  have ds2 : ∀ y ∈ Ioo 0 T, HasDerivAt s2 (2*tanh (A2 y)) y := fun y h =>
    comp_branch (N.dskew _) (hy y h).2.2.2.2.2 (hsp (hy y h).2.2.2.1)
  have cs1 : Continuous s1 := cs.comp c1
  have cs2 : Continuous s2 := cs.comp c2
  have cA1 : Continuous A1 := cA.comp c1
  have cA2 : Continuous A2 := cA.comp c2
  have hpm : ∀ y ∈ Ioo 0 T, tanh (A1 y) < tanh (A2 y) := fun y h =>
    tanh_strictMono' (by linarith [H.U_pos y h])
  have hpp : ∀ y ∈ Ioo 0 T, 0 < tanh (A1 y) + tanh (A2 y) := fun y h => by
    have h1 := tanh_strictMono' (show -A1 y < A2 y by linarith [H.V_pos y h])
    rw [tanh_neg] at h1; linarith
  have hA0 : ∀ y ∈ Ioo 0 T, 0 < s2 y - s1 y := by
    have hm : StrictMonoOn (fun y => s2 y - s1 y) (Icc 0 T) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (cs2.sub cs1).continuousOn fun y h => ?_
      rw [interior_Icc] at h
      have h' : deriv (fun y => s2 y - s1 y) y = _ := ((ds2 y h).sub (ds1 y h)).deriv
      rw [h']; linarith [hpm y h]
    intro y h
    have := hm ⟨le_rfl, hT.le⟩ (Ioo_subset_Icc_self h) h.1
    simpa [s1, s2, h10, h20] using this
  have hB0 : ∀ y ∈ Ioo 0 T, s1 y + s2 y < 0 := by
    have hm : StrictMonoOn (fun y => s1 y + s2 y) (Icc 0 T) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (cs1.add cs2).continuousOn fun y h => ?_
      rw [interior_Icc] at h
      have h' : deriv (fun y => s1 y + s2 y) y = _ := ((ds1 y h).add (ds2 y h)).deriv
      rw [h']; linarith [hpp y h]
    intro y h
    have := hm (Ioo_subset_Icc_self h) ⟨hT.le, le_rfl⟩ h.2
    have e := N.skew_add_pi 0
    rw [zero_add] at e
    simp only [s1, s2, h1T, h2T, e] at this ⊢
    linarith
  let Θ := fun y => J (t2 y) - J (t1 y)
    + 2*exp (2*(y + κ))*(sinh ((s2 y - s1 y)/2 + (A2 y - A1 y))*sinh (-(s1 y + s2 y)/2))
  have dΘ : ∀ y ∈ Ioo 0 T, ∃ d, HasDerivAt Θ d y ∧ 0 < d := by
    intro y h
    obtain ⟨e1, e2, q1, q2, d1, d2⟩ := hy y h
    have j1 : HasDerivAt (fun y => J (t1 y)) _ y :=
      comp_branch ((dJ _).congr_deriv (N.integrand_eq (t1 y))) d1 (hsp q1)
    have j2 : HasDerivAt (fun y => J (t2 y)) _ y :=
      comp_branch ((dJ _).congr_deriv (N.integrand_eq (t2 y))) d2 (hsp q2)
    have dE : HasDerivAt (fun y => 2*exp (2*(y + κ))) (2*(exp (2*(y + κ))*2)) y := by
      have := ((((hasDerivAt_id' y).add_const κ).const_mul 2).exp).const_mul 2
      exact this.congr_deriv (by ring)
    have dS := ((((ds2 y h).sub (ds1 y h)).div_const 2).add
      ((H.dA2 y h).sub (H.dA1 y h))).sinh
    have dB := ((((ds1 y h).add (ds2 y h)).neg).div_const 2).sinh
    refine ⟨_, (j2.sub j1).add (dE.mul (dS.mul dB)), ?_⟩
    have hb := bracket_pos (S := sinh ((s2 y - s1 y)/2 + (A2 y - A1 y)))
      (R := cosh ((s2 y - s1 y)/2 + (A2 y - A1 y))) (d := tanh (A2 y) - tanh (A1 y))
      (σ := tanh (A1 y) + tanh (A2 y))
      (D := sl (A2 y) (coef a b k l u (t2 y)) - sl (A1 y) (coef a b k l u (t1 y)))
      (B := -(s1 y + s2 y)/2) (V := A1 y + A2 y) (x := A1 y + A2 y + (s1 y + s2 y)/2)
      (sinh_pos_iff.2 (by linarith [hA0 y h, H.U_pos y h])) (cosh_pos _)
      (sub_pos.2 (hpm y h)) (hpp y h) (by linarith [tanh_lt_one (A1 y), tanh_lt_one (A2 y)])
      (sub_pos.2 (H.D_pos y h)) (by linarith [hB0 y h]) (H.V_pos y h) (by ring)
    have k2 : ∀ x w, x + w + A2 y = s2 y + 3*A2 y → cosh (s2 y + 3*A2 y)/cosh (A2 y)
        = (cosh x*cosh w + sinh x*sinh w) + (sinh x*cosh w + cosh x*sinh w)*tanh (A2 y) :=
      fun x w e => by rw [← e, cosh_add_div, cosh_add, sinh_add]
    have k1 : ∀ x w, x - w + A1 y = s1 y + 3*A1 y → cosh (s1 y + 3*A1 y)/cosh (A1 y)
        = (cosh x*cosh w - sinh x*sinh w) + (sinh x*cosh w - cosh x*sinh w)*tanh (A1 y) :=
      fun x w e => by rw [← e, cosh_add_div, cosh_sub, sinh_sub]
    have k2 := k2 (A1 y + A2 y + (s1 y + s2 y)/2) ((s2 y - s1 y)/2 + (A2 y - A1 y)) (by ring)
    have k1 := k1 (A1 y + A2 y + (s1 y + s2 y)/2) ((s2 y - s1 y)/2 + (A2 y - A1 y)) (by ring)
    have hexp := exp_pos (2*(y + κ))
    simp only [s1, s2, A1, A2] at hb k1 k2 ⊢
    rw [e1, e2, k1, k2]
    have := mul_pos (mul_pos four_pos hexp) hb
    refine this.trans_eq ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  have hΘ : StrictMonoOn Θ (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun y h => ?_
    · have := cJ.comp c1; have := cJ.comp c2
      exact Continuous.continuousOn (by fun_prop)
    · rw [interior_Icc] at h
      obtain ⟨d, h1, h2⟩ := dΘ y h
      rwa [h1.deriv]
  have hfin := hΘ ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
  have e := N.skew_add_pi 0
  rw [zero_add] at e
  have e0 : Θ 0 = 0 := by simp [Θ, s1, s2, A1, A2, h10, h20]
  have eT : Θ T = J π := by simp [Θ, s1, s2, h1T, h2T, e, J]
  rw [e0, eT] at hfin
  exact hfin

/-- Second variation at multiplier one. -/
theorem curvature : 0 < ∫ t in (0:ℝ)..2*π, quad a l t*P t/u t^3 := by
  have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (N.O.du t).continuousAt
  have cv : Continuous (opp u) := continuous_iff_continuousAt.2 fun t => (N.O.dv t).continuousAt
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (N.dP t).continuousAt
  have cQ : Continuous (opp P) := continuous_iff_continuousAt.2 fun t => (N.dQ t).continuousAt
  have cq : Continuous (quad a l) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_quad a l t).continuousAt
  have c1 : Continuous fun t => quad a l t*P t/u t^3 :=
    (cq.mul cP).div (cu.pow 3) fun t => pow_ne_zero _ (N.O.upos t).ne'
  have c2 : Continuous fun t => quad a l t*opp P t/opp u t^3 :=
    (cq.mul cQ).div (cv.pow 3) fun t => pow_ne_zero _ (N.O.vpos t).ne'
  have h := N.half_pos
  have e1 : ∫ t in (0:ℝ)..π, quad a l t*(P t/u t^3 + opp P t/opp u t^3)
      = (∫ t in (0:ℝ)..π, quad a l t*P t/u t^3)
        + ∫ t in (0:ℝ)..π, quad a l t*opp P t/opp u t^3 := by
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    congr 1; ext t; ring
  have e2 : ∫ t in (0:ℝ)..π, quad a l t*opp P t/opp u t^3
      = ∫ t in π..2*π, quad a l t*P t/u t^3 := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := π)
      (fun t => quad a l t*P t/u t^3) π
    rw [zero_add, show π + π = 2*π by ring] at this
    rw [← this]
    simp only [quad_add_pi, opp]
  rw [e1, e2, intervalIntegral.integral_add_adjacent_intervals (c1.intervalIntegrable _ _)
    (c1.intervalIntegrable _ _)] at h
  exact h

end Neutral

end Gasull
