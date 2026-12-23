import Gasull.Ordering

/-! Normal form in reciprocal radius, and its identities along one orbit. -/

open Set Filter Topology Real

namespace Gasull

/-- `u + b sin t - sin² t / u`, positive between the two barriers. -/
noncomputable def rho (b t u : ℝ) : ℝ := u + b*sin t - sin t^2/u

/-- Reciprocal-radius equation of the normal form. -/
noncomputable def fld (a b k l t u : ℝ) : ℝ :=
  -a*rho b t u - b*cos t - k*sin t + (sin t*cos t - l*sin t^2)/u

/-- Quadratic part on the unit circle. -/
noncomputable def quad (a l t : ℝ) : ℝ := (l - a)*sin t^2 - sin t*cos t

/-- Linear part on the unit circle. -/
noncomputable def lin (a b k t : ℝ) : ℝ := b*cos t + (k + a*b)*sin t

theorem fld_eq {a b k l t u : ℝ} (hu : u ≠ 0) :
    fld a b k l t u = -a*u - lin a b k t - quad a l t/u := by
  unfold fld rho lin quad; field_simp; ring

theorem quad_add_pi (a l t : ℝ) : quad a l (t + π) = quad a l t := by
  simp [quad, sin_add_pi, cos_add_pi]

theorem lin_add_pi (a b k t : ℝ) : lin a b k (t + π) = -lin a b k t := by
  simp [lin, sin_add_pi, cos_add_pi]; ring

theorem hasDerivAt_lin (a b k t : ℝ) :
    HasDerivAt (lin a b k) (-b*sin t + (k + a*b)*cos t) t := by
  have h := ((hasDerivAt_cos t).const_mul b).add ((hasDerivAt_sin t).const_mul (k + a*b))
  exact h.congr_deriv (by ring)

theorem hasDerivAt_quad (a l t : ℝ) :
    HasDerivAt (quad a l) (2*(l - a)*sin t*cos t - (cos t^2 - sin t^2)) t := by
  have h := (((hasDerivAt_sin t).pow 2).const_mul (l - a)).sub
    ((hasDerivAt_sin t).mul (hasDerivAt_cos t))
  exact h.congr_deriv (by push_cast; ring)

/-- A `2π`-periodic solution lying above both barriers. -/
structure Orbit (a b k l r : ℝ) (u : ℝ → ℝ) : Prop where
  hr : 0 < r
  hb : b = 1/r - r
  du : ∀ t, HasDerivAt u (fld a b k l t (u t)) t
  per : ∀ t, u (t + 2*π) = u t
  h1 : ∀ t, r*sin t < u t
  h2 : ∀ t, -sin t/r < u t

/-- The solution at the opposite angle. -/
noncomputable def opp (u : ℝ → ℝ) (t : ℝ) : ℝ := u (t + π)

/-- Half the logarithm of the ratio of opposite values. -/
noncomputable def asym (u : ℝ → ℝ) (t : ℝ) : ℝ := (log (opp u t) - log (u t))/2

/-- Mean of opposite values. -/
noncomputable def mid (u : ℝ → ℝ) (t : ℝ) : ℝ := (u t + opp u t)/2

namespace Orbit
variable {a b k l r : ℝ} {u : ℝ → ℝ} (O : Orbit a b k l r u)
include O

theorem upos (t : ℝ) : 0 < u t := by
  rcases le_total 0 (sin t) with h | h
  · exact (mul_nonneg O.hr.le h).trans_lt (O.h1 t)
  · exact (div_nonneg (neg_nonneg.2 h) O.hr.le).trans_lt (O.h2 t)

theorem vpos (t : ℝ) : 0 < opp u t := O.upos _
theorem wpos (t : ℝ) : 0 < mid u t := by
  have := O.upos t; have := O.vpos t; unfold mid; positivity

theorem opp_opp (t : ℝ) : opp u (t + π) = u t := by
  rw [opp, show t + π + π = t + 2*π by ring, O.per]

theorem hv1 (t : ℝ) : sin t/r < opp u t := by
  have := O.h2 (t + π); rwa [sin_add_pi, neg_neg] at this

theorem hv2 (t : ℝ) : -(r*sin t) < opp u t := by
  have := O.h1 (t + π); rwa [sin_add_pi, mul_neg] at this

theorem du' (t : ℝ) : HasDerivAt u (-a*u t - lin a b k t - quad a l t/u t) t := by
  rw [← fld_eq (O.upos t).ne']; exact O.du t

theorem dv (t : ℝ) :
    HasDerivAt (opp u) (-a*opp u t + lin a b k t - quad a l t/opp u t) t := by
  have h := (O.du' (t + π)).comp_add_const t π
  refine h.congr_deriv ?_
  rw [lin_add_pi, quad_add_pi]; simp only [opp]; ring

theorem uv_gt (t : ℝ) : sin t^2 < u t*opp u t := by
  have hr := O.hr
  rcases le_total 0 (sin t) with h | h
  · have h1 := O.h1 t
    have h2 := O.hv1 t
    calc sin t^2 = (r*sin t)*(sin t/r) := by field_simp
      _ ≤ (r*sin t)*opp u t := mul_le_mul_of_nonneg_left h2.le (mul_nonneg hr.le h)
      _ < u t*opp u t := mul_lt_mul_of_pos_right h1 (O.vpos t)
  · have h1 := O.h2 t
    have h2 := O.hv2 t
    calc sin t^2 = (-sin t/r)*(-(r*sin t)) := by field_simp
      _ ≤ (-sin t/r)*opp u t :=
        mul_le_mul_of_nonneg_left h2.le (div_nonneg (neg_nonneg.2 h) hr.le)
      _ < u t*opp u t := mul_lt_mul_of_pos_right h1 (O.vpos t)

theorem tanh_asym (t : ℝ) : tanh (asym u t) = (opp u t - u t)/(opp u t + u t) := by
  have hu := O.upos t
  have hv := O.vpos t
  have e : ∀ {x y : ℝ}, 0 < x → 0 < y → exp ((log y - log x)/2)^2 = y/x := fun {x y} hx hy => by
    rw [← exp_nat_mul,
      show ((2:ℕ):ℝ)*((log y - log x)/2) = log y - log x by push_cast; ring,
      exp_sub, exp_log hy, exp_log hx]
  have h1 := e hu hv
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg, asym]
  set E := exp ((log (opp u t) - log (u t))/2) with hE
  have hE0 : 0 < E := exp_pos _
  have h2 : (E - E⁻¹)/2/((E + E⁻¹)/2) = (E^2 - 1)/(E^2 + 1) := by field_simp
  rw [h2, h1]; field_simp

theorem one_sub_sq (t : ℝ) : 1 - tanh (asym u t)^2 = u t*opp u t/mid u t^2 := by
  have hu := O.upos t
  have hv := O.vpos t
  rw [O.tanh_asym, mid]; field_simp; ring

theorem dasym (t : ℝ) : HasDerivAt (asym u)
    (lin a b k t*mid u t/(u t*opp u t)
      + quad a l t*(opp u t - u t)*mid u t/(u t*opp u t)^2) t := by
  have hu := O.upos t
  have hv := O.vpos t
  have h := (((O.dv t).log hv.ne').sub ((O.du' t).log hu.ne')).div_const 2
  refine h.congr_deriv ?_
  unfold mid; field_simp; ring

theorem dmid (t : ℝ) : HasDerivAt (mid u)
    (mid u t*(-a - quad a l t/(u t*opp u t))) t := by
  have hu := O.upos t
  have hv := O.vpos t
  have h := ((O.du' t).add (O.dv t)).div_const 2
  refine h.congr_deriv ?_
  unfold mid; field_simp; ring

theorem asym_add_pi (t : ℝ) : asym u (t + π) = -asym u t := by
  rw [asym, asym, O.opp_opp, show u (t + π) = opp u t from rfl]; ring

theorem mid_add_pi (t : ℝ) : mid u (t + π) = mid u t := by
  rw [mid, mid, O.opp_opp, show u (t + π) = opp u t from rfl]; ring

end Orbit

/-- The new time runs at this speed. -/
noncomputable def speed (a l : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  quad a l t*mid u t^2/(u t*opp u t)^2

/-- The coefficient `g = M W / C`. -/
noncomputable def coef (a b k l : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := lin a b k t*mid u t/quad a l t

/-- The curvature coefficient `K`. -/
noncomputable def cur (a b k l t : ℝ) : ℝ :=
  ((-b*sin t + (k + a*b)*cos t)/lin a b k t
    - (2*(l - a)*sin t*cos t - (cos t^2 - sin t^2))/quad a l t - a)*quad a l t/lin a b k t^2

namespace Orbit
variable {a b k l r : ℝ} {u : ℝ → ℝ} (O : Orbit a b k l r u)
include O

theorem dasym_eq {t : ℝ} (hC : quad a l t ≠ 0) :
    HasDerivAt (asym u) (speed a l u t*sl (asym u t) (coef a b k l u t)) t := by
  have hu := O.upos t
  have hv := O.vpos t
  refine (O.dasym t).congr_deriv ?_
  rw [sl, O.one_sub_sq, O.tanh_asym, speed, coef, mid]
  field_simp
  ring

theorem dcoef {t : ℝ} (hC : quad a l t ≠ 0) (hM : lin a b k t ≠ 0) :
    HasDerivAt (coef a b k l u) (speed a l u t*(coef a b k l u t
      *ld (asym u t) (coef a b k l u t) (cur a b k l t))) t := by
  have hu := O.upos t
  have hv := O.vpos t
  have hw := O.wpos t
  have h := ((hasDerivAt_lin a b k t).mul (O.dmid t)).div (hasDerivAt_quad a l t) hC
  refine h.congr_deriv ?_
  have e : tanh (asym u t)^2 = 1 - u t*opp u t/mid u t^2 := by linarith [O.one_sub_sq t]
  rw [ld, e, speed, coef, cur]
  simp only [Pi.mul_apply]
  generalize -b*sin t + (k + a*b)*cos t = M' at *
  generalize 2*(l - a)*sin t*cos t - (cos t^2 - sin t^2) = C' at *
  generalize quad a l t = C at *
  generalize lin a b k t = M at *
  generalize mid u t = W at *
  field_simp
  ring

end Orbit

end Gasull
