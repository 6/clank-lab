import Gasull.Static

/-! With `b, l ≥ 0` a periodic orbit forces `a < 0`, unless `b = l = 0`. -/

open Set Filter Topology Real

namespace Gasull

/-- A Gronwall argument with both ends fixed. -/
theorem zero_of_ends {D D' h : ℝ → ℝ} {p q C : ℝ} (hpq : p ≤ q) (hD : ContinuousOn D (Icc p q))
    (h0 : D p = 0) (h1 : D q = 0) (hd : ∀ t ∈ Ioo p q, HasDerivAt D (D' t) t)
    (hh : ∀ t ∈ Ioo p q, 0 ≤ h t) 
    (hg : ∀ t ∈ Ioo p q, h t - C*max (D t) 0 ≤ D' t) : ∀ t ∈ Icc p q, D t = 0 := by
  have pos : ∀ t ∈ Icc p q, 0 ≤ D t := by
    intro t ht
    by_contra hn
    obtain ⟨s, hs, hs0, hs1⟩ := last_nonpos (f := fun x => -D x) ht.1
      (hD.mono (Icc_subset_Icc_right ht.2)).neg (by simp [h0]) (by linarith [not_le.1 hn])
    have m : MonotoneOn D (Icc s t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hD.mono (Icc_subset_Icc hs.1 ht.2)) (fun x hx => ?_) fun x hx => ?_
      all_goals
        rw [interior_Icc] at hx
        have hx' : x ∈ Ioo p q := ⟨hs.1.trans_lt hx.1, hx.2.trans_le ht.2⟩
      · exact (hd x hx').differentiableAt.differentiableWithinAt
      · rw [(hd x hx').deriv]
        have e := hs1 x ⟨hx.1, hx.2.le⟩
        have e2 := hg x hx'
        rw [max_eq_right (by linarith)] at e2
        linarith [hh x hx']
    have := m ⟨le_rfl, hs.2.le⟩ ⟨hs.2.le, le_rfl⟩ hs.2.le
    have := hs1 t ⟨hs.2, le_rfl⟩
    linarith
  let Z := fun t => D t*exp (C*t)
  have m : MonotoneOn Z (Icc p q) := by
    have hZ : ∀ t ∈ Ioo p q, HasDerivAt Z ((D' t + C*D t)*exp (C*t)) t := fun t ht => by
      refine ((hd t ht).mul (((hasDerivAt_id' t).const_mul C).exp)).congr_deriv ?_
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hD.mul (by fun_prop))
      (fun x hx => ?_) fun x hx => ?_
    all_goals rw [interior_Icc] at hx
    · exact (hZ x hx).differentiableAt.differentiableWithinAt
    · rw [(hZ x hx).deriv]
      have e2 := hg x hx
      rw [max_eq_left (pos x (Ioo_subset_Icc_self hx))] at e2
      exact mul_nonneg (by linarith [hh x hx]) (exp_pos _).le
  intro t ht
  have h2 := m ht ⟨hpq, le_rfl⟩ ht.2
  simp only [Z, h1, zero_mul] at h2
  have := nonpos_of_mul_nonpos_left h2 (exp_pos _)
  exact le_antisymm this (pos t ht)

/-- Logarithmic coordinate on the first arc. -/
noncomputable def lc1 (r : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (r^2*log (arc1 u t - r*sin t) + log (arc1 u t + sin t/r))/(1 + r^2)
/-- Logarithmic coordinate on the second arc. -/
noncomputable def lc2 (r : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (log (arc2 u t - sin t/r) + r^2*log (arc2 u t + r*sin t))/(1 + r^2)
/-- `ρ` on the first arc. -/
noncomputable def rr1 (b : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := arc1 u t + b*sin t - sin t^2/arc1 u t
/-- `ρ` on the second arc. -/
noncomputable def rr2 (b : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := arc2 u t - b*sin t - sin t^2/arc2 u t
/-- Growth on the first arc. -/
noncomputable def pp1 (b k l : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  sin t*(k + l*(sin t/arc1 u t))/rr1 b u t
/-- Growth on the second arc. -/
noncomputable def pp2 (b k l : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  sin t*(k - l*(sin t/arc2 u t))/rr2 b u t

namespace Orbit
variable {a b k l r : ℝ} {u : ℝ → ℝ} (O : Orbit a b k l r u)
include O

theorem rr1_eq (t : ℝ) : rr1 b u t = (arc1 u t - r*sin t)*(arc1 u t + sin t/r)/arc1 u t := by
  have h := O.pos1 t; have hr := O.hr
  rw [rr1, O.hb]; field_simp; ring
theorem rr2_eq (t : ℝ) : rr2 b u t = (arc2 u t - sin t/r)*(arc2 u t + r*sin t)/arc2 u t := by
  have h := O.pos2 t; have hr := O.hr
  rw [rr2, O.hb]; field_simp; ring

theorem dlc1 (t : ℝ) : HasDerivAt (lc1 r u) (a + pp1 b k l u t) t := by
  have h := O.pos1 t; have hr := O.hr
  have h1 : 0 < arc1 u t - r*sin t := by linarith [O.low1 t]
  have h2 : 0 < arc1 u t + sin t/r := by linarith [O.low1' t]
  have d := ((((((O.darc1 t).sub ((hasDerivAt_sin t).const_mul r)).log h1.ne').const_mul (r^2)).add
    (((O.darc1 t).add ((hasDerivAt_sin t).div_const r)).log h2.ne'))).div_const (1 + r^2)
  have d' : HasDerivAt (lc1 r u) ((r^2*((-fld a b k l (π - t) (arc1 u t) - r*cos t)
      /(arc1 u t - r*sin t)) + (-fld a b k l (π - t) (arc1 u t) + cos t/r)
      /(arc1 u t + sin t/r))/(1 + r^2)) t := d
  refine d'.congr_deriv ?_
  clear d d'
  have e := O.rr1_eq t
  have e' : a*(arc1 u t + b*sin t - sin t^2/arc1 u t) = a*rr1 b u t := rfl
  rw [fld_arc1, e', pp1, e, O.hb]
  generalize arc1 u t = y at *
  obtain ⟨A, hA⟩ : ∃ A, A = y - r*sin t := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = y + sin t/r := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  rw [← hB] at h2 ⊢
  field_simp
  rw [hA, hB]
  field_simp
  ring

theorem dlc2 (t : ℝ) : HasDerivAt (lc2 r u) (-a + pp2 b k l u t) t := by
  have h := O.pos2 t; have hr := O.hr
  have h1 : 0 < arc2 u t - sin t/r := by linarith [O.low2 t]
  have h2 : 0 < arc2 u t + r*sin t := by linarith [O.low2' t]
  have d := ((((O.darc2 t).sub ((hasDerivAt_sin t).div_const r)).log h1.ne').add
    ((((O.darc2 t).add ((hasDerivAt_sin t).const_mul r)).log h2.ne').const_mul (r^2))).div_const
      (1 + r^2)
  have d' : HasDerivAt (lc2 r u) (((fld a b k l (π + t) (arc2 u t) - cos t/r)
      /(arc2 u t - sin t/r) + r^2*((fld a b k l (π + t) (arc2 u t) + r*cos t)
      /(arc2 u t + r*sin t)))/(1 + r^2)) t := d
  refine d'.congr_deriv ?_
  clear d d'
  have e := O.rr2_eq t
  have e' : -a*(arc2 u t - b*sin t - sin t^2/arc2 u t) = -a*rr2 b u t := rfl
  rw [fld_arc2, e', pp2, e, O.hb]
  generalize arc2 u t = y at *
  obtain ⟨A, hA⟩ : ∃ A, A = y - sin t/r := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = y + r*sin t := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  rw [← hB] at h2 ⊢
  field_simp
  rw [hA, hB]
  field_simp
  ring

theorem lc_ends : lc1 r u 0 = lc2 r u 0 ∧ lc1 r u π = lc2 r u π := by
  have h := O.ends
  constructor
  · simp only [lc1, lc2, sin_zero, h.1]; simp; ring
  · simp only [lc1, lc2, sin_pi, h.2]; simp; ring

/-- The first coordinate dominates when its `ρ` is larger. -/
theorem lc_sub (hb0 : 0 ≤ b) {t : ℝ} (hs : 0 < sin t) (h : rr2 b u t ≤ rr1 b u t) :
    r^2/(1 + r^2)*(log (rr1 b u t) - log (rr2 b u t)) ≤ lc1 r u t - lc2 r u t := by
  have hr := O.hr
  have y1 := O.pos1 t; have y2 := O.pos2 t
  have l1 := O.low1 t; have l2 := O.low2 t; have l2' := O.low2' t; have l1' := O.low1' t
  have R1 : 0 < rr1 b u t := O.rho1_pos t
  have R2 : 0 < rr2 b u t := O.rho2_pos t
  have hb0' : 0 ≤ 1/r - r := by rw [← O.hb]; exact hb0
  have hr1 : r ≤ 1 := by
    by_contra hn
    have h1 := not_le.1 hn
    have := (div_lt_one hr).2 h1
    linarith
  set S := sin t with hS
  set x := arc1 u t with hx
  set v := arc2 u t with hv
  have e1 : x/S + (1/r - r) - 1/(x/S) = rr1 b u t/S := by
    rw [rr1, ← O.hb, ← hx, ← hS]; field_simp
  have e2 : v/S - (1/r - r) - 1/(v/S) = rr2 b u t/S := by
    rw [rr2, ← O.hb, ← hv, ← hS]; field_simp
  set w := root (rr2 b u t/S - (1/r - r)) with hw
  have w0 : 0 < w := root_pos _
  have ew : w + (1/r - r) - 1/w = rr2 b u t/S := by
    have := root_eq (rr2 b u t/S - (1/r - r)); rw [← hw] at this; linarith
  have a1 := lg'_le_lg hr hb0' w0 (div_pos y2 hs) (by rw [ew]; positivity) (by rw [ew, e2])
  have hwx : w ≤ x/S := by
    have : x/S = root (rr1 b u t/S - (1/r - r)) :=
      root_unique (div_pos y1 hs) (by rw [← e1]; ring)
    rw [this]; refine root_strictMono.monotone ?_
    have := div_le_div_of_nonneg_right h hs.le
    linarith
  have a2 := lg_sub_ge hr hr1 (gt_of_rho hr w0 (by rw [ew]; positivity)) hwx
  rw [e1, ew, log_div R1.ne' hs.ne', log_div R2.ne' hs.ne'] at a2
  have g1 : lg r (x/S) = lc1 r u t - log S := by
    have i1 : x/S - r = (x - r*S)/S := by field_simp
    have i2 : x/S + 1/r = (x + S/r)/S := by field_simp
    rw [lg, lc1, i1, i2, log_div (by linarith) hs.ne', log_div (by linarith) hs.ne']
    field_simp; ring
  have g2 : lg' r (v/S) = lc2 r u t - log S := by
    have i1 : v/S - 1/r = (v - S/r)/S := by field_simp
    have i2 : v/S + r = (v + r*S)/S := by field_simp
    rw [lg', lc2, ← hv, ← hS, i1, i2, log_div (by linarith) hs.ne', log_div (by linarith) hs.ne']
    field_simp; ring
  rw [g1] at a2; rw [g2] at a1
  linarith

/-- With `b, l ≥ 0`, a nonnegative `a` forces the symmetric case. -/
theorem symm_of_nonneg (hb0 : 0 ≤ b) (hk : 0 < k) (hl : 0 ≤ l) (ha : 0 ≤ a) :
    a = 0 ∧ b = 0 ∧ l = 0 := by
  have hr := O.hr
  have cR2 : Continuous (rr2 b u) := by
    have : ∀ t, ContinuousAt (rr2 b u) t := fun t =>
      (drho_arc2 (O.pos2 t).ne' (O.darc2 t)).continuousAt
    exact continuous_iff_continuousAt.2 this
  obtain ⟨tm, -, hm⟩ := isCompact_Icc.exists_isMinOn (⟨0, le_rfl, pi_pos.le⟩ : (Icc 0 π).Nonempty)
    cR2.continuousOn
  have m0 : 0 < rr2 b u tm := O.rho2_pos tm
  set m := rr2 b u tm with hmdef
  set P := r^2/(1 + r^2) with hP
  have P0 : 0 < P := by positivity
  let E := fun t => 2*a + sin t*(l*(sin t/arc1 u t/rr1 b u t + sin t/arc2 u t/rr2 b u t))
  let C := k/(P*m)
  have hE : ∀ t ∈ Ioo 0 π, 0 ≤ E t := fun t ht => by
    have hs := sin_pos_of_mem_Ioo ht
    have := O.pos1 t; have := O.pos2 t
    have R1 : 0 < rr1 b u t := O.rho1_pos t
    have R2 : 0 < rr2 b u t := O.rho2_pos t
    positivity
  have hd : ∀ t, HasDerivAt (fun t => lc1 r u t - lc2 r u t)
      (a + pp1 b k l u t - (-a + pp2 b k l u t)) t := fun t => (O.dlc1 t).sub (O.dlc2 t)
  have key := zero_of_ends (D := fun t => lc1 r u t - lc2 r u t) (C := C) (h := E) pi_pos.le
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (sub_eq_zero.2 O.lc_ends.1) (sub_eq_zero.2 O.lc_ends.2) (fun t _ => hd t) hE
    (fun t ht => by
      have hs := sin_pos_of_mem_Ioo ht
      have y1 := O.pos1 t; have y2 := O.pos2 t
      have R1 : 0 < rr1 b u t := O.rho1_pos t
      have R2 : 0 < rr2 b u t := O.rho2_pos t
      have e : a + pp1 b k l u t - (-a + pp2 b k l u t)
          = E t + sin t*k*(1/rr1 b u t - 1/rr2 b u t) := by
        simp only [E, pp1, pp2]; ring
      rw [e]
      rcases le_total (rr1 b u t) (rr2 b u t) with h | h
      · have h1 := one_div_le_one_div_of_le R1 h
        have h2 : 0 ≤ C*max (lc1 r u t - lc2 r u t) 0 := by positivity
        have h3 : 0 ≤ sin t*k*(1/rr1 b u t - 1/rr2 b u t) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      · have h1 := O.lc_sub hb0 hs h
        have hm' : m ≤ rr2 b u t := hm ⟨ht.1.le, ht.2.le⟩
        have h2 := one_sub_inv_le_log_of_pos (div_pos R1 R2)
        rw [log_div R1.ne' R2.ne'] at h2
        have h3 : 0 ≤ log (rr1 b u t) - log (rr2 b u t) := by
          linarith [log_le_log R2 h]
        have h4 : 1/rr2 b u t - 1/rr1 b u t
            ≤ (log (rr1 b u t) - log (rr2 b u t))/m := by
          calc 1/rr2 b u t - 1/rr1 b u t = (1 - (rr1 b u t/rr2 b u t)⁻¹)/rr2 b u t := by
                field_simp
            _ ≤ (log (rr1 b u t) - log (rr2 b u t))/rr2 b u t := by gcongr
            _ ≤ _ := by gcongr
        have h5 : (log (rr1 b u t) - log (rr2 b u t))/m
            ≤ (lc1 r u t - lc2 r u t)/(P*m) := by
          rw [div_le_div_iff₀ m0 (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right h1 m0.le]
        have h6 : 0 ≤ lc1 r u t - lc2 r u t := (mul_nonneg P0.le h3).trans h1
        rw [max_eq_left h6]
        have h7 : sin t*k*(1/rr2 b u t - 1/rr1 b u t) ≤ C*(lc1 r u t - lc2 r u t) := by
          have h8 : 0 ≤ (lc1 r u t - lc2 r u t)/(P*m) := by positivity
          calc sin t*k*(1/rr2 b u t - 1/rr1 b u t) ≤ sin t*k*((lc1 r u t - lc2 r u t)/(P*m)) := by
                gcongr; exact h4.trans h5
            _ ≤ 1*k*((lc1 r u t - lc2 r u t)/(P*m)) := by gcongr; exact sin_le_one t
            _ = _ := by simp only [C]; ring
        linarith)
  have hder : ∀ t ∈ Ioo 0 π, a + pp1 b k l u t - (-a + pp2 b k l u t) = 0 := fun t ht => by
    refine (hd t).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using key x (Ioo_subset_Icc_self hx)
  -- at equal coordinates the first `ρ` is not larger
  have hle : ∀ t ∈ Ioo 0 π, rr1 b u t ≤ rr2 b u t := fun t ht => by
    by_contra hn
    have hn := not_le.1 hn
    have hs := sin_pos_of_mem_Ioo ht
    have R2 : 0 < rr2 b u t := O.rho2_pos t
    have h1 := O.lc_sub hb0 hs hn.le
    have h0 : lc1 r u t - lc2 r u t = 0 := key t (Ioo_subset_Icc_self ht)
    have h2 := log_lt_log R2 hn
    have h3 := mul_pos P0 (sub_pos.2 h2)
    linarith
  have hsum : ∀ t ∈ Ioo 0 π, E t = 0 ∧ rr1 b u t = rr2 b u t := fun t ht => by
    have hs := sin_pos_of_mem_Ioo ht
    have R1 : 0 < rr1 b u t := O.rho1_pos t
    have R2 : 0 < rr2 b u t := O.rho2_pos t
    have h1 := one_div_le_one_div_of_le R1 (hle t ht)
    have h2 : E t + sin t*k*(1/rr1 b u t - 1/rr2 b u t) = 0 := by
      rw [← hder t ht]; simp only [E, pp1, pp2]; ring
    have h3 : 0 ≤ sin t*k*(1/rr1 b u t - 1/rr2 b u t) := mul_nonneg (by positivity) (by linarith)
    have h4 : sin t*k*(1/rr1 b u t - 1/rr2 b u t) = 0 := by linarith [hE t ht]
    refine ⟨by linarith, ?_⟩
    have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    have h6 : 1/rr1 b u t = 1/rr2 b u t := by linarith
    field_simp at h6; linarith
  have hmid : π/2 ∈ Ioo 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have y1 := O.pos1 (π/2); have y2 := O.pos2 (π/2)
  have R1 : 0 < rr1 b u (π/2) := O.rho1_pos _
  have R2 : 0 < rr2 b u (π/2) := O.rho2_pos _
  have hE0 := (hsum _ hmid).1
  simp only [E, sin_pi_div_two, one_mul] at hE0
  have hq : 0 < 1/arc1 u (π/2)/rr1 b u (π/2) + 1/arc2 u (π/2)/rr2 b u (π/2) := by positivity
  have hl0 : l = 0 := by
    have : 0 ≤ l*(1/arc1 u (π/2)/rr1 b u (π/2) + 1/arc2 u (π/2)/rr2 b u (π/2)) := by positivity
    exact (mul_eq_zero.1 (by linarith : l*(1/arc1 u (π/2)/rr1 b u (π/2)
      + 1/arc2 u (π/2)/rr2 b u (π/2)) = 0)).resolve_right hq.ne'
  have ha0 : a = 0 := by rw [hl0] at hE0; linarith
  refine ⟨ha0, ?_, hl0⟩
  have dR : HasDerivAt (fun t => rr1 b u t - rr2 b u t) _ (π/2) :=
    (drho_arc1 y1.ne' (O.darc1 _)).sub (drho_arc2 y2.ne' (O.darc2 _))
  have dR0 : HasDerivAt (fun t => rr1 b u t - rr2 b u t) 0 (π/2) := by
    refine (hasDerivAt_const (π/2) (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with x hx using sub_eq_zero.2 (hsum x hx).2
  have h1 := dR.unique dR0
  have h2 := (hsum _ hmid).2
  simp only [ha0, hl0, sin_pi_div_two, cos_pi_div_two, rr1, rr2] at h1 h2
  have h3 : (1/arc1 u (π/2))^2 = (1/arc2 u (π/2))^2 := by
    have : k*((1/arc1 u (π/2))^2 - (1/arc2 u (π/2))^2) = 0 := by linear_combination h1
    linarith [(mul_eq_zero.1 this).resolve_left hk.ne']
  have h4 := (sq_eq_sq₀ (by positivity) (by positivity)).1 h3
  have h5 : arc1 u (π/2) = arc2 u (π/2) := by field_simp at h4; linarith
  rw [h5] at h2; linarith

end Orbit

end Gasull
