import Gasull.Sol

/-! Residues of opposite sign: at most one periodic solution. -/

open Set Filter Topology Real intervalIntegral

namespace Gasull

/-- `exp` of the logarithmic coordinate at a fixed angle, `S = sin t`. -/
noncomputable def ly (r S u : ℝ) : ℝ := exp ((r^2*log (u - r*S) + log (u + S/r))/(1 + r^2))

/-- Its rate, apart from `-a`. -/
noncomputable def ph (b k l S u : ℝ) : ℝ := S*(k + l*(S/u))/(u + b*S - S^2/u)

theorem rho_fac {r S u b : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hu : 0 < u) :
    u + b*S - S^2/u = (u - r*S)*(u + S/r)/u := by rw [hb]; field_simp; ring

theorem hasDerivAt_ly {b r S u : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hu : 0 < u)
    (h1 : 0 < u - r*S) (h2 : 0 < u + S/r) :
    HasDerivAt (ly r S) (ly r S u/(u + b*S - S^2/u)) u := by
  have d := (((((hasDerivAt_id u).sub_const (r*S)).log h1.ne').const_mul (r^2)).add
    (((hasDerivAt_id u).add_const (S/r)).log h2.ne')).div_const (1 + r^2) |>.exp
  have d' : HasDerivAt (ly r S) (ly r S u*((r^2*(1/(u - r*S)) + 1/(u + S/r))/(1 + r^2))) u := d
  refine d'.congr_deriv ?_
  rw [rho_fac hr hb hu, div_eq_mul_one_div (ly r S u)]
  congr 1
  obtain ⟨A, hA⟩ : ∃ A, A = u - r*S := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = u + S/r := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  rw [← hB] at h2 ⊢
  field_simp
  rw [hA, hB]; field_simp; ring

theorem ly_le {b r S u : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (h1 : 0 < u - r*S)
    (h2 : 0 < u + S/r) : ly r S u ≤ u + b*S := by
  have e : u + b*S = (r^2*(u - r*S) + (u + S/r))/(1 + r^2) := by rw [hb]; field_simp; ring
  have hm : 0 < u + b*S := by rw [e]; positivity
  have l1 := log_le_sub_one_of_pos (div_pos h1 hm)
  have l2 := log_le_sub_one_of_pos (div_pos h2 hm)
  rw [log_div h1.ne' hm.ne'] at l1
  rw [log_div h2.ne' hm.ne'] at l2
  rw [ly, ← le_log_iff_exp_le hm, div_le_iff₀ (by positivity)]
  have l3 := mul_le_mul_of_nonneg_left l1 (sq_nonneg r)
  have e2 : r^2*((u - r*S)/(u + b*S) - 1) + ((u + S/r)/(u + b*S) - 1) = 0 := by
    have gen : ∀ m X Y : ℝ, 0 < m →
        r^2*(X/m - 1) + (Y/m - 1) = ((r^2*X + Y) - (1 + r^2)*m)/m := fun m X Y hm => by
      field_simp; ring
    have e' : r^2*(u - r*S) + (u + S/r) = (1 + r^2)*(u + b*S) := by rw [e]; field_simp
    rw [gen _ _ _ hm, e', sub_self, zero_div]
  nlinarith

theorem rho_le_ly {b r S u : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hu : 0 < u)
    (h1 : 0 < u - r*S) (h2 : 0 < u + S/r) : u + b*S - S^2/u ≤ ly r S u := by
  have l1 := log_le_sub_one_of_pos (div_pos h1 hu)
  have l2 := log_le_sub_one_of_pos (div_pos h2 hu)
  rw [log_div h1.ne' hu.ne'] at l1
  rw [log_div h2.ne' hu.ne'] at l2
  have hp : 0 < (u - r*S)*(u + S/r)/u := by positivity
  rw [rho_fac hr hb hu, ly, ← log_le_iff_le_exp hp, log_div (by positivity) hu.ne',
    log_mul h1.ne' h2.ne', le_div_iff₀ (by positivity)]
  have l3 := mul_le_mul_of_nonneg_left l2 (sq_nonneg r)
  have e2 : ((u - r*S)/u - 1) + r^2*((u + S/r)/u - 1) = 0 := by field_simp; ring
  nlinarith

/-- The one-signed factor. -/
theorem lin_pos {b k l r S u : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hA : 0 ≤ k*r + l)
    (hB : k/r ≤ l) (hn : k ≠ 0 ∨ l ≠ 0) (hu : 0 < u) (h1 : 0 < u - r*S) (h2 : 0 < u + S/r) :
    0 < l + (k + l*b)*(S/u) := by
  have e : l + (k + l*b)*(S/u) = ((k*r + l)*(u + S/r)/r + r^2*(l - k/r)*((u - r*S)/r))/(u*(r + 1/r)) := by
    rw [hb]; field_simp; ring
  rw [e]
  have hB' : 0 ≤ l - k/r := sub_nonneg.2 hB
  refine div_pos ?_ (by positivity)
  rcases hA.eq_or_lt with h | h
  · rcases hB'.eq_or_lt with h' | h'
    · exfalso
      have e1 : l = -(k*r) := by linarith
      have e2 : k*(r + 1/r) = 0 := by
        have : l = k/r := by linarith
        rw [this] at e1; field_simp at e1 ⊢; linarith
      have hk : k = 0 := (mul_eq_zero.1 e2).resolve_right (by positivity)
      rw [hk] at e1; simp [hk, e1] at hn
    · rw [show k*r + l = 0 from h.symm]; have : 0 < r^2*(l - k/r)*((u - r*S)/r) := by positivity
      rw [zero_mul, zero_div, zero_add]; exact this
  · have : 0 < (k*r + l)*(u + S/r)/r := by positivity
    have : 0 ≤ r^2*(l - k/r)*((u - r*S)/r) := by positivity
    linarith

theorem hasDerivAt_prod {b k l r S u : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hu : 0 < u)
    (h1 : 0 < u - r*S) (h2 : 0 < u + S/r) :
    HasDerivAt (fun u => ly r S u*ph b k l S u)
      (-(ly r S u*(S^2*(l + (k + l*b)*(S/u))/(u*(u + b*S - S^2/u)^2)))) u := by
  have hR : 0 < u + b*S - S^2/u := by rw [rho_fac hr hb hu]; positivity
  have d1 : HasDerivAt (fun u : ℝ => u + b*S - S^2/u) (1 + S^2/u^2) u := by
    have := ((hasDerivAt_id u).add_const (b*S)).sub ((hasDerivAt_const u (S^2)).div (hasDerivAt_id u) hu.ne')
    refine this.congr_deriv ?_; simp; ring
  have d2 : HasDerivAt (fun u : ℝ => S*(k + l*(S/u))) (S*(l*(-S/u^2))) u := by
    have := ((((hasDerivAt_const u S).div (hasDerivAt_id u) hu.ne').const_mul l).const_add k).const_mul S
    refine this.congr_deriv ?_; simp
  have d3 : HasDerivAt (ph b k l S) ((S*(l*(-S/u^2))*(u + b*S - S^2/u)
      - S*(k + l*(S/u))*(1 + S^2/u^2))/(u + b*S - S^2/u)^2) u := d2.div d1 hR.ne'
  refine ((hasDerivAt_ly hr hb hu h1 h2).mul d3).congr_deriv ?_
  unfold ph
  have hR' : u^2 + b*S*u - S^2 ≠ 0 := by
    have : u^2 + b*S*u - S^2 = u*(u + b*S - S^2/u) := by field_simp
    rw [this]; positivity
  have e : u + b*S - S^2/u = (u^2 + b*S*u - S^2)/u := by field_simp
  rw [e]; field_simp; ring

/-- The product exceeds its limit at infinity. -/
theorem prod_gt {b k l r S u : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hA : 0 ≤ k*r + l)
    (hB : k/r ≤ l) (hn : k ≠ 0 ∨ l ≠ 0) (hS : S ≠ 0) (hu : 0 < u) (h1 : 0 < u - r*S)
    (h2 : 0 < u + S/r) : k*S < ly r S u*ph b k l S u := by
  have hR : 0 < u + b*S - S^2/u := by rw [rho_fac hr hb hu]; positivity
  have hl : 0 < l := by
    have := lin_pos (S := 0) hr hb hA hB hn hu (by simpa using hu) (by simpa using hu)
    simpa using this
  have hS2 : 0 < S^2 := by positivity
  rcases le_total 0 (ph b k l S u) with h | h
  · have i1 := mul_le_mul_of_nonneg_right (rho_le_ly hr hb hu h1 h2) h
    have e : (u + b*S - S^2/u)*ph b k l S u = k*S + l*S^2/u := by
      unfold ph
      rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hR.ne', mul_one]; field_simp
    have : 0 < l*S^2/u := by positivity
    linarith
  · have i1 := mul_le_mul_of_nonpos_right (ly_le hr hb h1 h2) h
    have i2 := lin_pos hr hb hA hB hn hu h1 h2
    have e : (u + b*S)*ph b k l S u
        = k*S + S^2*(l + (k + l*b)*(S/u))/(u + b*S - S^2/u) := by
      obtain ⟨R, hRd⟩ : ∃ R, R = u + b*S - S^2/u := ⟨_, rfl⟩
      have hb2 : b = (R + S^2/u - u)/S := by rw [hRd]; field_simp; ring
      unfold ph
      rw [← hRd] at hR ⊢
      clear hRd i1 i2 h
      rw [hb2]; field_simp; ring
    have : 0 < S^2*(l + (k + l*b)*(S/u))/(u + b*S - S^2/u) := by positivity
    linarith

theorem prod_anti {b k l r S u v : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hA : 0 ≤ k*r + l)
    (hB : k/r ≤ l) (hn : k ≠ 0 ∨ l ≠ 0) (hS : S ≠ 0) (hu : 0 < u) (h1 : 0 < u - r*S)
    (h2 : 0 < u + S/r) (huv : u < v) :
    ly r S v*ph b k l S v < ly r S u*ph b k l S u ∧ ly r S u < ly r S v := by
  have pos : ∀ x ∈ Icc u v, 0 < x ∧ 0 < x - r*S ∧ 0 < x + S/r := fun x hx =>
    ⟨hu.trans_le hx.1, by linarith [hx.1], by linarith [hx.1]⟩
  constructor
  · refine strictAntiOn_of_deriv_neg (f := fun u => ly r S u*ph b k l S u) (convex_Icc u v)
      (fun x hx => ?_) (fun x hx => ?_) ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv
    · obtain ⟨a1, a2, a3⟩ := pos x hx
      exact (hasDerivAt_prod hr hb a1 a2 a3).continuousAt.continuousWithinAt
    · obtain ⟨a1, a2, a3⟩ := pos x (interior_subset hx)
      rw [(hasDerivAt_prod hr hb a1 a2 a3).deriv]
      have hR : 0 < x + b*S - S^2/x := by rw [rho_fac hr hb a1]; positivity
      have i2 := lin_pos hr hb hA hB hn a1 a2 a3
      have hS2 : 0 < S^2 := by positivity
      have : 0 < ly r S x := exp_pos _
      exact neg_neg_of_pos (by positivity)
  · refine strictMonoOn_of_deriv_pos (f := ly r S) (convex_Icc u v)
      (fun x hx => ?_) (fun x hx => ?_) ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv
    · obtain ⟨a1, a2, a3⟩ := pos x hx
      exact (hasDerivAt_ly hr hb a1 a2 a3).continuousAt.continuousWithinAt
    · obtain ⟨a1, a2, a3⟩ := pos x (interior_subset hx)
      rw [(hasDerivAt_ly hr hb a1 a2 a3).deriv]
      have hR : 0 < x + b*S - S^2/x := by rw [rho_fac hr hb a1]; positivity
      have : 0 < ly r S x := exp_pos _
      positivity

theorem Orbit.dly {a b k l r : ℝ} {u : ℝ → ℝ} (O : Orbit a b k l r u) (t : ℝ) :
    HasDerivAt (fun t => ly r (sin t) (u t))
      (-a*ly r (sin t) (u t) - ly r (sin t) (u t)*ph b k l (sin t) (u t)) t := by
  have hu := O.upos t; have hr := O.hr
  have h1 : 0 < u t - r*sin t := by linarith [O.h1 t]
  have h2 : 0 < u t + sin t/r := by have := O.h2 t; rw [neg_div] at this; linarith
  have d := ((((((O.du t).sub ((hasDerivAt_sin t).const_mul r)).log h1.ne').const_mul (r^2)).add
    (((O.du t).add ((hasDerivAt_sin t).div_const r)).log h2.ne'))).div_const (1 + r^2) |>.exp
  have d' : HasDerivAt (fun t => ly r (sin t) (u t)) (ly r (sin t) (u t)*
      ((r^2*((fld a b k l t (u t) - r*cos t)/(u t - r*sin t))
        + (fld a b k l t (u t) + cos t/r)/(u t + sin t/r))/(1 + r^2))) t := d
  refine d'.congr_deriv ?_
  clear d d'
  rw [show -a*ly r (sin t) (u t) - ly r (sin t) (u t)*ph b k l (sin t) (u t)
    = ly r (sin t) (u t)*(-a - ph b k l (sin t) (u t)) by ring]
  congr 1
  have e : rho b t (u t) = (u t - r*sin t)*(u t + sin t/r)/u t := by
    unfold rho; exact rho_fac hr O.hb hu
  have e' : u t + b*sin t - sin t^2/u t = (u t - r*sin t)*(u t + sin t/r)/u t :=
    rho_fac hr O.hb hu
  rw [fld, e, ph, e', O.hb]
  generalize u t = y at *
  obtain ⟨A, hA⟩ : ∃ A, A = y - r*sin t := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = y + sin t/r := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  rw [← hB] at h2 ⊢
  field_simp
  rw [hA, hB]
  field_simp
  ring

/-- A periodic function cannot be strictly increasing on both half turns. -/
theorem not_incr {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t) (h0 : F (2*π) = F 0)
    (hp : ∀ t, sin t ≠ 0 → 0 < F' t) : False := by
  have cF : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have i1 : F 0 < F π := strictMonoOn_of_deriv_pos (convex_Icc 0 π) cF.continuousOn
    (fun x hx => by
      rw [interior_Icc] at hx; rw [(hF x).deriv]; exact hp x (sin_pos_of_mem_Ioo hx).ne')
    ⟨le_rfl, pi_pos.le⟩ ⟨pi_pos.le, le_rfl⟩ pi_pos
  have hπ := pi_pos
  have i2 : F π < F (2*π) := strictMonoOn_of_deriv_pos (convex_Icc π (2*π)) cF.continuousOn
    (fun x hx => by
      rw [interior_Icc] at hx; rw [(hF x).deriv]; refine hp x fun h => ?_
      have : 0 < sin (x - π) := sin_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [sin_sub_pi, h] at this; simp at this)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  linarith

/-- Residues of opposite sign: at most one periodic solution. -/
theorem opposite {a b k l r : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hA : 0 ≤ k*r + l)
    (hB : k/r ≤ l) (hn : k ≠ 0 ∨ l ≠ 0) {u w : ℝ → ℝ} (hu : Sol a (lin a b k) (quad a l) u)
    (hw : Sol a (lin a b k) (quad a l) w) : u = w := by
  wlog hlt : u 0 < w 0 generalizing u w
  · rcases lt_trichotomy (u 0) (w 0) with h | h | h
    · exact this hu hw h
    · exact hu.eq_of_start (cont_quad a l) hw h
    · exact (this hw hu h).symm
  exfalso
  have O := hu.orbit hr hb
  have O' := hw.orbit hr hb
  have side : ∀ {v : ℝ → ℝ}, Orbit a b k l r v → ∀ t, 0 < v t - r*sin t ∧ 0 < v t + sin t/r :=
    fun o t => ⟨by linarith [o.h1 t], by have := o.h2 t; rw [neg_div] at this; linarith⟩
  have ha : a < 0 := by
    by_contra h
    have h := not_lt.1 h
    refine not_incr (F := fun t => -(ly r (sin t) (u t) - k*cos t))
      (fun t => ((O.dly t).sub ((hasDerivAt_cos t).const_mul k)).neg) (by simp [hu.ends])
      fun t ht => ?_
    have i1 := prod_gt hr hb hA hB hn ht (O.upos t) (side O t).1 (side O t).2
    have i2 : 0 < ly r (sin t) (u t) := exp_pos _
    nlinarith [mul_nonneg h i2.le]
  have ord : ∀ t, u t < w t := fun t => by
    have pu : Function.Periodic u (2*π) := hu.per
    have pw : Function.Periodic w (2*π) := hw.per
    obtain ⟨y, hy, e⟩ := (pw.sub pu).exists_mem_Ico₀ two_pi_pos' t
    have := hu.arc.sub (cont_quad a l) hw.arc y ⟨hy.1, hy.2.le⟩
    have e : w t - u t = w y - u y := e
    have := mul_pos (sub_pos.2 hlt) (exp_pos (∫ x in (0:ℝ)..y, (-a + quad a l x/(u x*w x))))
    linarith
  refine not_incr (F := fun t => ly r (sin t) (w t) - ly r (sin t) (u t))
    (fun t => (O'.dly t).sub (O.dly t)) (by simp [hu.ends, hw.ends]) fun t ht => ?_
  obtain ⟨i1, i2⟩ := prod_anti hr hb hA hB hn ht (O.upos t) (side O t).1 (side O t).2 (ord t)
  nlinarith [mul_pos (neg_pos.2 ha) (sub_pos.2 i2)]

end Gasull
