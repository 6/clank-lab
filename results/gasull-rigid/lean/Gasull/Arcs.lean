import Gasull.Normal

/-! The two half turns read outwards from angle `π`, and the bound on `a k`. -/

open Set Filter Topology Real

namespace Gasull

/-- A function which starts at zero and decreases at each zero is negative afterwards. -/
theorem neg_of_zero {f : ℝ → ℝ} {p q : ℝ} (hf : ContinuousOn f (Icc p q)) (hp : f p ≤ 0)
    (hd : ∀ t ∈ Icc p q, f t = 0 → ∃ d, HasDerivAt f d t ∧ d < 0) :
    ∀ t ∈ Ioc p q, f t < 0 := by
  intro t ht
  have h1 := nonpos_of_zero hf hp fun s hs => hd s ⟨hs.1, hs.2.le⟩
  refine lt_of_le_of_ne (h1 t ⟨ht.1.le, ht.2⟩) fun h => ?_
  obtain ⟨d, h2, h3⟩ := hd t ⟨ht.1.le, ht.2⟩ h
  have h4 := eventually_left h2.neg (neg_pos.2 h3)
  have h5 : ∀ᶠ y in 𝓝[<] t, y ∈ Ico p t := Ico_mem_nhdsLT ht.1
  obtain ⟨y, hy, hy'⟩ := (h4.and h5).exists
  have := h1 y ⟨hy'.1, hy'.2.le.trans ht.2⟩
  simp only [Pi.neg_apply] at hy
  linarith

/-- The half turn before `π`, read backwards. -/
noncomputable def arc1 (u : ℝ → ℝ) (t : ℝ) : ℝ := u (π - t)
/-- The half turn after `π`. -/
noncomputable def arc2 (u : ℝ → ℝ) (t : ℝ) : ℝ := u (π + t)

theorem rho_arc1 (b t x : ℝ) : rho b (π - t) x = x + b*sin t - sin t^2/x := by
  simp [rho, sin_pi_sub]
theorem rho_arc2 (b t x : ℝ) : rho b (π + t) x = x - b*sin t - sin t^2/x := by
  simp [rho, add_comm π t, sin_add_pi]; ring

theorem fld_arc1 (a b k l t x : ℝ) : -fld a b k l (π - t) x =
    a*(x + b*sin t - sin t^2/x) - b*cos t + k*sin t + l*sin t^2/x + sin t*cos t/x := by
  simp only [fld, rho_arc1, sin_pi_sub, cos_pi_sub]; ring
theorem fld_arc2 (a b k l t x : ℝ) : fld a b k l (π + t) x =
    -a*(x - b*sin t - sin t^2/x) + b*cos t + k*sin t - l*sin t^2/x + sin t*cos t/x := by
  simp only [fld, rho_arc2]; simp only [add_comm π t, sin_add_pi, cos_add_pi]; ring

/-- Derivative of `ρ` along the second arc. -/
theorem drho_arc2 {a b k l t : ℝ} {y : ℝ → ℝ} (h0 : y t ≠ 0)
    (h : HasDerivAt y (fld a b k l (π + t) (y t)) t) :
    HasDerivAt (fun t => y t - b*sin t - sin t^2/y t)
      ((1 + (sin t/y t)^2)*(-a*(y t - b*sin t - sin t^2/y t) + k*sin t - l*sin t^2/y t)
        - (y t - b*sin t - sin t^2/y t)*sin t*cos t/(y t)^2) t := by
  have h1 := (h.sub ((hasDerivAt_sin t).const_mul b)).sub (((hasDerivAt_sin t).pow 2).div h h0)
  refine h1.congr_deriv ?_
  rw [fld_arc2]; simp only [Pi.pow_apply]; push_cast; field_simp; ring

/-- Derivative of `ρ` along the first arc. -/
theorem drho_arc1 {a b k l t : ℝ} {y : ℝ → ℝ} (h0 : y t ≠ 0)
    (h : HasDerivAt y (-fld a b k l (π - t) (y t)) t) :
    HasDerivAt (fun t => y t + b*sin t - sin t^2/y t)
      ((1 + (sin t/y t)^2)*(a*(y t + b*sin t - sin t^2/y t) + k*sin t + l*sin t^2/y t)
        - (y t + b*sin t - sin t^2/y t)*sin t*cos t/(y t)^2) t := by
  have h1 := (h.add ((hasDerivAt_sin t).const_mul b)).sub (((hasDerivAt_sin t).pow 2).div h h0)
  refine h1.congr_deriv ?_
  rw [fld_arc1]; simp only [Pi.pow_apply]; push_cast; field_simp; ring

namespace Orbit
variable {a b k l r : ℝ} {u : ℝ → ℝ} (O : Orbit a b k l r u)
include O

theorem darc1 (t : ℝ) : HasDerivAt (arc1 u) (-fld a b k l (π - t) (arc1 u t)) t := by
  have h := (O.du (π - t)).comp t ((hasDerivAt_id t).const_sub π)
  exact h.congr_deriv (by simp [arc1])

theorem darc2 (t : ℝ) : HasDerivAt (arc2 u) (fld a b k l (π + t) (arc2 u t)) t :=
  (O.du (π + t)).comp_const_add π t

theorem pos1 (t : ℝ) : 0 < arc1 u t := O.upos _
theorem pos2 (t : ℝ) : 0 < arc2 u t := O.upos _
theorem low1 (t : ℝ) : r*sin t < arc1 u t := by
  have := O.h1 (π - t); rwa [sin_pi_sub] at this
theorem low2 (t : ℝ) : sin t/r < arc2 u t := by
  have := O.h2 (π + t); rwa [add_comm, sin_add_pi, neg_neg, add_comm] at this
theorem low2' (t : ℝ) : -(r*sin t) < arc2 u t := by
  have := O.h1 (π + t); rwa [add_comm, sin_add_pi, mul_neg, add_comm] at this
theorem low1' (t : ℝ) : -(sin t/r) < arc1 u t := by
  have := O.h2 (π - t); rwa [sin_pi_sub, neg_div] at this
theorem ends : arc1 u 0 = arc2 u 0 ∧ arc1 u π = arc2 u π := by
  refine ⟨by simp [arc1, arc2], ?_⟩
  have := O.per 0
  rw [arc1, arc2, sub_self, ← this]; congr 1; ring

theorem rho2_pos (t : ℝ) : 0 < arc2 u t - b*sin t - sin t^2/arc2 u t := by
  have h1 := O.low2 t; have h2 := O.low2' t; have h := O.pos2 t; have hr := O.hr
  have e : arc2 u t - b*sin t - sin t^2/arc2 u t
      = (arc2 u t - sin t/r)*(arc2 u t + r*sin t)/arc2 u t := by
    rw [O.hb]; field_simp; ring
  rw [e]; exact div_pos (mul_pos (by linarith) (by linarith)) h

theorem rho1_pos (t : ℝ) : 0 < arc1 u t + b*sin t - sin t^2/arc1 u t := by
  have h1 := O.low1 t; have h2 := O.low1' t; have h := O.pos1 t; have hr := O.hr
  have e : arc1 u t + b*sin t - sin t^2/arc1 u t
      = (arc1 u t - r*sin t)*(arc1 u t + sin t/r)/arc1 u t := by
    rw [O.hb]; field_simp; ring
  rw [e]; exact div_pos (mul_pos (by linarith) (by linarith)) h

/-- The bound on `a k`. -/
theorem ak_bound (hb0 : 0 < b) (hk : 0 < k) (hl : l ≤ 0) : -b < a*k := by
  by_contra hn
  have hx : b ≤ -a*k := by linarith [not_lt.1 hn]
  have ha : 0 < -a := by
    by_contra h; nlinarith [not_lt.1 h]
  -- `ρ` on the second arc beats `-k cos t` on the last quarter
  have hrho : ∀ t ∈ Icc (π/2) π, -(k*cos t) < arc2 u t - b*sin t - sin t^2/arc2 u t := by
    let g := fun t => arc2 u t - b*sin t - sin t^2/arc2 u t + k*cos t
    have hg : ∀ t, HasDerivAt g _ t := fun t =>
      (drho_arc2 (O.pos2 t).ne' (O.darc2 t)).add ((hasDerivAt_cos t).const_mul k)
    have hmono : MonotoneOn g (Icc (π/2) π) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (hg t).continuousAt.continuousWithinAt)
        (fun t _ => (hg t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hg t).deriv]
      have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, pi_pos]) ht.2.le
      have hc : cos t ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le ht.1.le (by linarith [ht.2, pi_pos])
      have h0 := O.rho2_pos t
      have hy := O.pos2 t
      set R := arc2 u t - b*sin t - sin t^2/arc2 u t
      have e1 : 0 ≤ -a*R := (mul_pos ha h0).le
      have e2 : 0 ≤ -l*sin t^2/arc2 u t := div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hy.le
      have e3 : 0 ≤ R*sin t*(-cos t)/arc2 u t^2 := by
        have := neg_nonneg.2 hc; positivity
      have e4 : 0 ≤ (sin t/arc2 u t)^2*(-a*R + k*sin t - l*sin t^2/arc2 u t) := by
        refine mul_nonneg (sq_nonneg _) ?_
        have : 0 ≤ k*sin t := by positivity
        have e : -l*sin t^2/arc2 u t = -(l*sin t^2/arc2 u t) := by ring
        linarith
      have e5 : R*sin t*(-cos t)/arc2 u t^2 = -(R*sin t*cos t/arc2 u t^2) := by ring
      have e6 : -l*sin t^2/arc2 u t = -(l*sin t^2/arc2 u t) := by ring
      linarith
    intro t ht
    have h1 := hmono ⟨le_rfl, by linarith [pi_pos]⟩ ht ht.1
    have h2 := O.rho2_pos (π/2)
    simp only [g, cos_pi_div_two] at h1
    linarith
  have key : ∀ t ∈ Ioc 0 π, arc1 u t - arc2 u t < 0 := by
    refine neg_of_zero (f := fun t => arc1 u t - arc2 u t)
      (fun t _ => ((O.darc1 t).sub (O.darc2 t)).continuousAt.continuousWithinAt)
      (by simp [O.ends.1]) fun t ht h0 => ⟨_, (O.darc1 t).sub (O.darc2 t), ?_⟩
    have h0 : arc1 u t = arc2 u t := sub_eq_zero.1 h0
    have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    have hy := O.pos2 t
    have hR := O.rho2_pos t
    have h1 := O.low2 t
    have h2 := O.low1 t
    rw [h0] at h2
    have hr := O.hr
    have hw : sin t^2/arc2 u t < arc2 u t := by
      rw [div_lt_iff₀ hy]
      calc sin t^2 = (r*sin t)*(sin t/r) := by field_simp
        _ ≤ (r*sin t)*arc2 u t := mul_le_mul_of_nonneg_left h1.le (by positivity)
        _ < arc2 u t*arc2 u t := mul_lt_mul_of_pos_right h2 hy
    rw [h0, fld_arc1, fld_arc2]
    have hq : 0 ≤ sin t^2/arc2 u t := by positivity
    have e2 : l*sin t^2/arc2 u t = l*(sin t^2/arc2 u t) := by ring
    have e3 : l*(sin t^2/arc2 u t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl hq
    have e4 : 0 < -a*(arc2 u t - sin t^2/arc2 u t) := mul_pos ha (by linarith)
    rcases le_total 0 (cos t) with hc | hc
    · have := mul_nonneg hb0.le hc
      nlinarith
    · have ht' : t ∈ Icc (π/2) π := by
        refine ⟨?_, ht.2⟩
        by_contra h
        have := cos_pos_of_mem_Ioo (x := t) ⟨by linarith [ht.1, pi_pos], not_le.1 h⟩
        linarith
      have h5 := mul_lt_mul_of_pos_left (hrho t ht') ha
      have h6 : b*(-cos t) ≤ -a*k*(-cos t) := mul_le_mul_of_nonneg_right hx (by linarith)
      have h7 : 0 ≤ -a*(b*sin t) := by positivity
      nlinarith
  have := key π ⟨pi_pos, le_rfl⟩
  rw [O.ends.2] at this
  simp at this

end Orbit

end Gasull
