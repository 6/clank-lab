import Gasull.Upper
import Gasull.Clock

/-! With `a < 0` and `b, l ≥ 0`, a periodic orbit repels: its multiplier exceeds one. -/

open Set Filter Topology Real intervalIntegral

namespace Gasull

/-- Rate of the first clock. -/
noncomputable def ll1 (b k l : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  pp1 b k l u t*(1 + (sin t/arc1 u t)^2) + l*(sin t/arc1 u t)^2
/-- Rate of the second clock. -/
noncomputable def ll2 (b k l : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  pp2 b k l u t*(1 + (sin t/arc2 u t)^2) - l*(sin t/arc2 u t)^2

theorem quad_arc1 (a l t : ℝ) : quad a l (π - t) = (l - a)*sin t^2 + sin t*cos t := by
  simp only [quad, sin_pi_sub, cos_pi_sub]; ring
theorem quad_arc2 (a l t : ℝ) : quad a l (π + t) = (l - a)*sin t^2 - sin t*cos t := by
  rw [add_comm, quad_add_pi]; rfl

namespace Orbit
variable {a b k l r : ℝ} {u : ℝ → ℝ} (O : Orbit a b k l r u)
include O

theorem R1 (t : ℝ) : 0 < rr1 b u t := O.rho1_pos t
theorem R2 (t : ℝ) : 0 < rr2 b u t := O.rho2_pos t

theorem dq1 (t : ℝ) : HasDerivAt (fun t => sin t/arc1 u t)
    ((cos t*arc1 u t - sin t*(-fld a b k l (π - t) (arc1 u t)))/arc1 u t^2) t :=
  (hasDerivAt_sin t).div (O.darc1 t) (O.pos1 t).ne'
theorem dq2 (t : ℝ) : HasDerivAt (fun t => sin t/arc2 u t)
    ((cos t*arc2 u t - sin t*(fld a b k l (π + t) (arc2 u t)))/arc2 u t^2) t :=
  (hasDerivAt_sin t).div (O.darc2 t) (O.pos2 t).ne'

theorem dR1 (t : ℝ) : HasDerivAt (rr1 b u)
    ((1 + (sin t/arc1 u t)^2)*(a*rr1 b u t + k*sin t + l*sin t^2/arc1 u t)
      - rr1 b u t*sin t*cos t/(arc1 u t)^2) t := drho_arc1 (O.pos1 t).ne' (O.darc1 t)
theorem dR2 (t : ℝ) : HasDerivAt (rr2 b u)
    ((1 + (sin t/arc2 u t)^2)*(-a*rr2 b u t + k*sin t - l*sin t^2/arc2 u t)
      - rr2 b u t*sin t*cos t/(arc2 u t)^2) t := drho_arc2 (O.pos2 t).ne' (O.darc2 t)

theorem dpp1 {t : ℝ} (hs : sin t ≠ 0) : HasDerivAt (pp1 b k l u)
    (ll1 b k l u t*(cos t/sin t - a - pp1 b k l u t)) t := by
  have d := ((hasDerivAt_sin t).mul (((O.dq1 t).const_mul l).const_add k)).div (O.dR1 t) (O.R1 t).ne'
  refine d.congr_deriv ?_
  have hR := O.R1 t; have hy := O.pos1 t
  have e : rr1 b u t = arc1 u t + b*sin t - sin t^2/arc1 u t := rfl
  have hf : -fld a b k l (π - t) (arc1 u t) = a*rr1 b u t - b*cos t + k*sin t
    + l*sin t^2/arc1 u t + sin t*cos t/arc1 u t := by rw [fld_arc1]; rfl
  simp only [Pi.mul_apply]
  rw [hf, ll1, pp1]; clear hf d
  generalize rr1 b u t = R at *
  generalize arc1 u t = y at *
  have hb : b = (R*y - y^2 + sin t^2)/(sin t*y) := by rw [e]; field_simp; ring
  clear e; rw [hb]; field_simp; ring

theorem dpp2 {t : ℝ} (hs : sin t ≠ 0) : HasDerivAt (pp2 b k l u)
    (ll2 b k l u t*(cos t/sin t + a - pp2 b k l u t)) t := by
  have d := ((hasDerivAt_sin t).mul (((O.dq2 t).const_mul l).const_sub k)).div (O.dR2 t) (O.R2 t).ne'
  refine d.congr_deriv ?_
  have hR := O.R2 t; have hy := O.pos2 t
  have e : rr2 b u t = arc2 u t - b*sin t - sin t^2/arc2 u t := rfl
  have hf : fld a b k l (π + t) (arc2 u t) = -a*rr2 b u t + b*cos t + k*sin t
    - l*sin t^2/arc2 u t + sin t*cos t/arc2 u t := by rw [fld_arc2]; rfl
  simp only [Pi.mul_apply]
  rw [hf, ll2, pp2]; clear hf d
  generalize rr2 b u t = R at *
  generalize arc2 u t = y at *
  have hb : b = (y^2 - R*y - sin t^2)/(sin t*y) := by rw [e]; field_simp; ring
  clear e; rw [hb]; field_simp; ring

theorem cont1 : Continuous (pp1 b k l u) ∧ Continuous (ll1 b k l u) := by
  have h1 : Continuous (fun t => sin t/arc1 u t) :=
    continuous_iff_continuousAt.2 fun t => (O.dq1 t).continuousAt
  have h2 : Continuous (rr1 b u) := continuous_iff_continuousAt.2 fun t => (O.dR1 t).continuousAt
  have h3 : Continuous (pp1 b k l u) :=
    (continuous_sin.mul (continuous_const.add (continuous_const.mul h1))).div h2 fun t => (O.R1 t).ne'
  exact ⟨h3, (h3.mul (continuous_const.add (h1.pow 2))).add (continuous_const.mul (h1.pow 2))⟩

theorem cont2 : Continuous (pp2 b k l u) ∧ Continuous (ll2 b k l u) := by
  have h1 : Continuous (fun t => sin t/arc2 u t) :=
    continuous_iff_continuousAt.2 fun t => (O.dq2 t).continuousAt
  have h2 : Continuous (rr2 b u) := continuous_iff_continuousAt.2 fun t => (O.dR2 t).continuousAt
  have h3 : Continuous (pp2 b k l u) :=
    (continuous_sin.mul (continuous_const.sub (continuous_const.mul h1))).div h2 fun t => (O.R2 t).ne'
  exact ⟨h3, (h3.mul (continuous_const.add (h1.pow 2))).sub (continuous_const.mul (h1.pow 2))⟩

/-- The rate of the first clock is larger wherever its growth is not smaller. -/
theorem ll_lt (hb0 : 0 ≤ b) (hk : 0 < k) (hl : 0 ≤ l) (hbl : b ≠ 0 ∨ l ≠ 0) (hlk : l*r < k)
    {t : ℝ} (hs : 0 < sin t) (h : pp2 b k l u t ≤ pp1 b k l u t) :
    ll2 b k l u t < ll1 b k l u t := by
  have y1 := O.pos1 t; have y2 := O.pos2 t; have hr := O.hr
  have hR1 := O.R1 t; have hR2 := O.R2 t
  have q1 : 0 < sin t/arc1 u t := by positivity
  have q2 : 0 < sin t/arc2 u t := by positivity
  have q2r : sin t/arc2 u t < r := by
    have := O.low2 t; rw [div_lt_iff₀ hr] at this; rw [div_lt_iff₀ y2]; linarith
  have k2 : 0 < k - l*(sin t/arc2 u t) := by nlinarith
  have P1 : 0 < pp1 b k l u t := by unfold pp1; positivity
  have P2 : 0 < pp2 b k l u t := by unfold pp2; positivity
  have e1 : pp1 b k l u t*(1 + b*(sin t/arc1 u t) - (sin t/arc1 u t)^2)
      = (sin t/arc1 u t)*(k + l*(sin t/arc1 u t)) := by
    have e : 1 + b*(sin t/arc1 u t) - (sin t/arc1 u t)^2 = rr1 b u t/arc1 u t := by
      unfold rr1; field_simp
    rw [e]; unfold pp1; field_simp
  have e2 : pp2 b k l u t*(1 - b*(sin t/arc2 u t) - (sin t/arc2 u t)^2)
      = (sin t/arc2 u t)*(k - l*(sin t/arc2 u t)) := by
    have e : 1 - b*(sin t/arc2 u t) - (sin t/arc2 u t)^2 = rr2 b u t/arc2 u t := by
      unfold rr2; field_simp
    rw [e]; unfold pp2; field_simp
  unfold ll1 ll2
  generalize sin t/arc1 u t = x at *
  generalize sin t/arc2 u t = y at *
  generalize pp1 b k l u t = p at *
  generalize pp2 b k l u t = q at *
  rcases lt_or_ge x y with hxy | hxy
  · have h1 : 0 ≤ b*(p*x + q*y) := by positivity
    have h2 := mul_pos hk (sub_pos.2 hxy)
    nlinarith
  · have h1 : y^2 ≤ x^2 := by gcongr
    have h2 : q*(1 + y^2) ≤ p*(1 + x^2) := by gcongr
    rcases hl.eq_or_lt with h0 | h0
    · subst h0
      have hb1 : 0 < b := lt_of_le_of_ne hb0 fun h => by simp [← h] at hbl
      rcases hxy.eq_or_lt with h3 | h3
      · subst h3
        exfalso
        have h4 : p*(1 + b*y - y^2) = q*(1 - b*y - y^2) := by linarith
        have h5 : 0 < 1 - b*y - y^2 := by
          have : 0 < y*(k - 0*y) := by positivity
          rw [← e2] at this; exact pos_of_mul_pos_right this P2.le
        nlinarith [mul_pos P1 (mul_pos hb1 q2), mul_le_mul_of_nonneg_right h h5.le]
      · have : y^2 < x^2 := by gcongr
        nlinarith
    · have : 0 < l*x^2 := by positivity
      have : 0 ≤ l*y^2 := by positivity
      linarith

theorem ll1_pos (hk : 0 < k) (hl : 0 ≤ l) {t : ℝ} (hs : 0 < sin t) : 0 < ll1 b k l u t := by
  have y1 := O.pos1 t; have hR1 := O.R1 t
  unfold ll1 pp1; positivity

theorem ll2_pos (hl : 0 ≤ l) (hlk : l*r < k) {t : ℝ} (hs : 0 < sin t) :
    0 < ll2 b k l u t := by
  have y2 := O.pos2 t; have hr := O.hr; have hR2 := O.R2 t
  have q2 : 0 < sin t/arc2 u t := by positivity
  have e : 1 - b*(sin t/arc2 u t) - (sin t/arc2 u t)^2 = rr2 b u t/arc2 u t := by
    unfold rr2; field_simp
  have e2 : ll2 b k l u t = (sin t/arc2 u t)*((k - l*(sin t/arc2 u t))*(1 + (sin t/arc2 u t)^2)
      - l*(sin t/arc2 u t)*(rr2 b u t/arc2 u t))/(rr2 b u t/arc2 u t) := by
    unfold ll2 pp2; field_simp
  rw [e2, ← e, O.hb]
  have h5 : 0 < 1 - (1/r - r)*(sin t/arc2 u t) - (sin t/arc2 u t)^2 := by
    rw [← O.hb, e]; positivity
  generalize sin t/arc2 u t = y at *
  refine div_pos (mul_pos q2 ?_) h5
  have h6 : (k - l*y)*(1 + y^2) - l*y*(1 - (1/r - r)*y - y^2)
      = (k - l*r)*(1 + y^2) + l*(r - y)^2/r := by field_simp; ring
  rw [h6]
  have := sub_pos.2 hlk
  positivity

/-- The logarithm of the multiplier is positive. -/
theorem expand (hb0 : 0 ≤ b) (hk : 0 < k) (hl : 0 ≤ l) (hbl : b ≠ 0 ∨ l ≠ 0) (hlk : l*r < k) :
    0 < ∫ t in (0:ℝ)..2*π, (-a + quad a l t/u t^2) := by
  have hr := O.hr
  have ha : a < 0 := by
    by_contra h
    obtain ⟨-, h1, h2⟩ := O.symm_of_nonneg hb0 hk hl (not_lt.1 h)
    rcases hbl with h | h <;> contradiction
  have hlt := clock_compare (p1 := pp1 b k l u) (p2 := pp2 b k l u) (g1 := ll1 b k l u)
    (g2 := ll2 b k l u) ha.le O.cont1.1.continuousOn O.cont2.1.continuousOn O.cont1.2 O.cont2.2
    (by simp [pp1]) (by simp [pp2]) (by simp [pp1]) (by simp [pp2])
    (fun t ht => O.ll1_pos hk hl (sin_pos_of_mem_Ioo ht))
    (fun t ht => O.ll2_pos hl hlk (sin_pos_of_mem_Ioo ht))
    (fun t ht => O.dpp1 (sin_pos_of_mem_Ioo ht).ne')
    (fun t ht => O.dpp2 (sin_pos_of_mem_Ioo ht).ne')
    (by
      have hd := ((((O.dq1 0).const_mul l).const_add k).div (O.dR1 0) (O.R1 0).ne').sub
        ((((O.dq2 0).const_mul l).const_sub k).div (O.dR2 0) (O.R2 0).ne')
      have hy : 0 < arc2 u 0 := O.pos2 0
      have e1 : rr1 b u 0 = arc2 u 0 := by simp [rr1, O.ends.1]
      have e2 : rr2 b u 0 = arc2 u 0 := by simp [rr2]
      have h0 := eventually_right hd (by
        simp only [O.ends.1, e1, e2, sin_zero, cos_zero]
        have h1 : 0 < l - a*k*arc2 u 0 := by
          linarith [mul_pos (mul_pos (neg_pos.2 ha) hk) hy]
        calc 0 < 2*(l - a*k*arc2 u 0)/arc2 u 0^2 := by positivity
          _ = _ := by field_simp; ring)
      filter_upwards [h0, Ioo_mem_nhdsGT pi_pos] with t h1 ht
      have hs := sin_pos_of_mem_Ioo ht
      refine O.ll_lt hb0 hk hl hbl hlk hs ?_
      have h1 : (k + l*(sin 0/arc1 u 0))/rr1 b u 0 - (k - l*(sin 0/arc2 u 0))/rr2 b u 0
        < (k + l*(sin t/arc1 u t))/rr1 b u t - (k - l*(sin t/arc2 u t))/rr2 b u t := h1
      simp only [e1, e2, sin_zero, zero_div, mul_zero, add_zero, sub_zero, sub_self] at h1
      have h2 := mul_pos hs h1
      unfold pp1 pp2
      rw [mul_div_assoc, mul_div_assoc]
      linarith)
    (fun t ht h => O.ll_lt hb0 hk hl hbl hlk (sin_pos_of_mem_Ioo ht) h)
  -- split the turn into the two arcs
  have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (O.du t).continuousAt
  have cq : Continuous (quad a l) := by unfold quad; fun_prop
  have cI : Continuous (fun t => -a + quad a l t/u t^2) :=
    continuous_const.add (cq.div (cu.pow 2) fun t => (pow_pos (O.upos t) 2).ne')
  have s1 : ∫ t in (0:ℝ)..π, (-a + quad a l t/u t^2)
      = ∫ t in (0:ℝ)..π, (-a + quad a l (π - t)/arc1 u t^2) := by
    have := integral_comp_sub_left (a := 0) (b := π) (fun t => -a + quad a l t/u t^2) π
    simp only [sub_self, sub_zero] at this
    exact this.symm
  have s2 : ∫ t in π..2*π, (-a + quad a l t/u t^2)
      = ∫ t in (0:ℝ)..π, (-a + quad a l (π + t)/arc2 u t^2) := by
    have := integral_comp_add_left (a := 0) (b := π) (fun t => -a + quad a l t/u t^2) π
    rw [add_zero, ← two_mul] at this
    exact this.symm
  have cI1 : Continuous (fun t => -a + quad a l (π - t)/arc1 u t^2) :=
    cI.comp (continuous_const.sub continuous_id)
  have cI2 : Continuous (fun t => -a + quad a l (π + t)/arc2 u t^2) :=
    cI.comp (continuous_const.add continuous_id)
  have L : ∀ t, HasDerivAt (fun t => log (rr2 b u t) - log (rr1 b u t))
      ((-a + quad a l (π - t)/arc1 u t^2) + (-a + quad a l (π + t)/arc2 u t^2)
        - (ll1 b k l u t - ll2 b k l u t)) t := fun t => by
    refine (((O.dR2 t).log (O.R2 t).ne').sub ((O.dR1 t).log (O.R1 t).ne')).congr_deriv ?_
    have := O.R1 t; have := O.R2 t; have := O.pos1 t; have := O.pos2 t
    rw [quad_arc1, quad_arc2, ll1, ll2, pp1, pp2]
    field_simp; ring
  have ft := integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (fun t _ => L t)
    (((cI1.add cI2).sub (O.cont1.2.sub O.cont2.2)).intervalIntegrable _ _)
  have e0 : log (rr2 b u π) - log (rr1 b u π) - (log (rr2 b u 0) - log (rr1 b u 0)) = 0 := by
    simp [rr1, rr2, O.ends.1, O.ends.2]
  have j12 : IntervalIntegrable (fun t => (-a + quad a l (π - t)/arc1 u t^2)
      + (-a + quad a l (π + t)/arc2 u t^2)) MeasureTheory.volume 0 π :=
    (cI1.add cI2).intervalIntegrable _ _
  have j34 : IntervalIntegrable (fun t => ll1 b k l u t - ll2 b k l u t) MeasureTheory.volume 0 π :=
    (O.cont1.2.sub O.cont2.2).intervalIntegrable _ _
  rw [e0, integral_sub j12 j34,
    integral_add (cI1.intervalIntegrable _ _) (cI2.intervalIntegrable _ _),
    integral_sub (O.cont1.2.intervalIntegrable _ _) (O.cont2.2.intervalIntegrable _ _)] at ft
  rw [← integral_add_adjacent_intervals (cI.intervalIntegrable 0 π) (cI.intervalIntegrable π (2*π)),
    s1, s2]
  linarith

end Orbit

end Gasull
