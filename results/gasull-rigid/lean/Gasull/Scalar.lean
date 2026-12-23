import Gasull.Bound

/-! The bound for every cubic rigid system in reciprocal radius. -/

open Set Filter Topology Real Metric intervalIntegral

namespace Gasull

theorem lin_shift (a b k : ℝ) : (fun t => lin a b k (t + π)) = lin a (-b) (-k) := by
  funext t; simp [lin, sin_add_pi, cos_add_pi]; ring
theorem quad_shift (a l : ℝ) : (fun t => quad a l (t + π)) = quad a l := by
  funext t; exact quad_add_pi a l t
theorem lin_rev (a b k : ℝ) : (fun t => -lin a b k (-t)) = lin (-a) (-b) k := by
  funext t; simp [lin]; ring
theorem quad_rev (a l : ℝ) : (fun t => -quad a l (-t)) = quad (-a) (-l) := by
  funext t; simp [quad]; ring

theorem nf_rev {a b k l : ℝ} (h : Good (-a) (lin (-a) (-b) k) (quad (-a) (-l))) :
    Good a (lin a b k) (quad a l) := by
  apply Good.of_rev; rwa [lin_rev, quad_rev]
theorem nf_shift {a b k l : ℝ} (h : Good a (lin a (-b) (-k)) (quad a l)) :
    Good a (lin a b k) (quad a l) := by
  apply Good.of_shift π; rwa [lin_shift, quad_shift]

/-- Both residues positive and `b ≥ 0`. -/
theorem nf_pos {a b k l r : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hb0 : 0 ≤ b) (hk : 0 < k)
    (hA : 0 < k*r + l) (hB : l < k/r) (h0 : b ≠ 0 ∨ 0 ≤ l) : Good a (lin a b k) (quad a l) := by
  rcases le_or_gt 0 l with hl | hl
  · by_cases hn : b ≠ 0 ∨ l ≠ 0
    · refine good_of_unique fun u w hu hw => unique_of_expand (cont_lin a b k) (cont_quad a l)
        (lin_per a b k) (quad_per a l) (fun v hv => ?_) hu hw
      exact (hv.orbit hr hb).expand hb0 hk hl hn (by rwa [lt_div_iff₀ hr] at hB)
    · -- the reversible case
      push Not at hn
      obtain ⟨rfl, rfl⟩ := hn
      by_cases ha : a = 0
      · subst ha
        exact good_of_odd (cont_lin _ _ _) (cont_quad _ _) (lin_per _ _ _) (quad_per _ _)
          (fun t => by simp [lin]) (fun t => by simp [quad])
      · refine good_of_unique fun u w hu hw => absurd ?_ ha
        rcases le_total 0 a with h | h
        · exact ((hu.orbit hr hb).symm_of_nonneg le_rfl hk le_rfl h).1
        · have hu' := hu.rev
          rw [lin_rev, quad_rev, neg_zero] at hu'
          have := ((hu'.orbit hr hb).symm_of_nonneg le_rfl hk le_rfl (by linarith)).1
          linarith
  · have hb1 : 0 < b := lt_of_le_of_ne hb0 fun e =>
      h0.elim (fun h => h e.symm) (fun h => not_lt.2 h hl)
    exact good_of_three (cont_quad a l) fun u v w hu hv hw h1 h2 =>
      no_three hr hb hb1 hk hl hA hu hv hw h1 h2

/-- Both residues positive. -/
theorem nf_pos' {a b k l r : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hA : 0 < k*r + l)
    (hB : l < k/r) : Good a (lin a b k) (quad a l) := by
  have hk : 0 < k := by
    have : 0 < k*(r + 1/r) := by
      have e : k*(r + 1/r) = k*r + k/r := by ring
      rw [e]; linarith
    exact pos_of_mul_pos_left this (by positivity)
  have hr' : 0 < 1/r := by positivity
  have hb' : -b = 1/(1/r) - 1/r := by rw [hb]; field_simp; ring
  have hA' : 0 < k*(1/r) + -l := by rw [mul_one_div]; linarith
  have hB' : -l < k/(1/r) := by rw [div_div_eq_mul_div, div_one]; linarith
  rcases lt_trichotomy b 0 with h | h | h
  · exact nf_rev (nf_pos hr' hb' (by linarith) hk hA' hB' (.inl (by linarith)))
  · rcases le_total 0 l with hl | hl
    · exact nf_pos hr hb h.ge hk hA hB (.inr hl)
    · exact nf_rev (nf_pos hr' hb' (by linarith) hk hA' hB' (.inr (by linarith)))
  · exact nf_pos hr hb h.le hk hA hB (.inl h.ne')

/-- No linear term beyond `b cos t`, no diagonal quadratic term. -/
theorem nf_zero {a b r : ℝ} (hr : 0 < r) (hb : b = 1/r - r) : Good a (lin a b 0) (quad a 0) := by
  by_cases ha : a = 0
  · subst ha
    apply Good.of_shift (π/2)
    refine good_of_odd ((cont_lin _ _ _).comp (by fun_prop)) ((cont_quad _ _).comp (by fun_prop))
      (fun t => ?_) (fun t => ?_) (fun t => ?_) fun t => ?_
    · rw [show t + 2*π + π/2 = t + π/2 + 2*π by ring, lin_per]
    · rw [show t + 2*π + π/2 = t + π/2 + 2*π by ring, quad_per]
    · simp [lin, cos_add_pi_div_two, sin_add_pi_div_two]
    · simp [quad, cos_add_pi_div_two, sin_add_pi_div_two]
  · refine good_of_unique fun u w hu _ => ?_
    exfalso
    have O := hu.orbit hr hb
    have p : ∀ t, 0 < ly r (sin t) (u t) := fun t => exp_pos _
    have z : ∀ t, ph b 0 0 (sin t) (u t) = 0 := fun t => by simp [ph]
    rcases lt_or_gt_of_ne ha with h | h
    · exact not_incr O.dly (by simp [hu.ends]) fun t _ => by
        rw [z]; nlinarith [mul_pos (neg_pos.2 h) (p t)]
    · exact not_incr (fun t => (O.dly t).neg) (by simp [hu.ends]) fun t _ => by
        rw [z]; nlinarith [mul_pos h (p t)]

/-- The normal form, all parameters. -/
theorem nf_good (a b k l : ℝ) : Good a (lin a b k) (quad a l) := by
  obtain ⟨r, hr, hb⟩ : ∃ r, 0 < r ∧ b = 1/r - r := ⟨root (-b), root_pos _, by
    have := root_eq (-b); linarith⟩
  have hr' : 0 < 1/r := by positivity
  have hb' : -b = 1/(1/r) - 1/r := by rw [hb]; field_simp; ring
  by_cases hn : k ≠ 0 ∨ l ≠ 0
  · have rev : ∀ {k l : ℝ}, k ≠ 0 ∨ l ≠ 0 → k*r + l ≤ 0 → l ≤ k/r →
        Good a (lin a b k) (quad a l) := fun {k l} hn h1 h2 => by
      apply nf_rev
      refine good_of_unique fun u w hu hw => opposite hr' hb' ?_ ?_ (hn.imp_right neg_ne_zero.2) hu hw
      · rw [mul_one_div]; linarith
      · rw [div_div_eq_mul_div, div_one]; linarith
    rcases lt_or_ge 0 (k*r + l) with h1 | h1 <;> rcases lt_or_ge l (k/r) with h2 | h2
    · exact nf_pos' hr hb h1 h2
    · exact good_of_unique fun u w hu hw => opposite hr hb h1.le h2 hn hu hw
    · exact rev hn h1 h2.le
    · rcases h1.eq_or_lt with h3 | h3
      · exact good_of_unique fun u w hu hw => opposite hr hb h3.ge h2 hn hu hw
      · rcases h2.eq_or_lt with h4 | h4
        · exact rev hn h1 h4.ge
        · refine nf_shift (nf_pos' hr' hb' ?_ ?_)
          · rw [mul_one_div, neg_div]; linarith
          · rw [div_div_eq_mul_div, div_one]; linarith
  · push Not at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact nf_zero hr hb

/-- Mean of opposite values when the linear part is odd under a half turn. -/
theorem half_int {a : ℝ} {M C u : ℝ → ℝ} (cC : Continuous C) (h : Sol a M C u)
    (hM : ∀ t, M (t + π) = -M t) (hC : ∀ t, C (t + π) = C t) :
    ∫ t in (0:ℝ)..2*π, (-a - C t/(u t*u (t + π))) = 0 := by
  have h2 := two_pi_pos'
  have cu' : Continuous fun t => u (t + π) := h.cont.comp (by fun_prop)
  have cg : Continuous fun t => -a - C t/(u t*u (t + π)) :=
    continuous_const.sub (cC.div (h.cont.mul cu') fun t => (mul_pos (h.pos _) (h.pos _)).ne')
  have := exp_sol (z := fun t => u t + u (t + π)) (T := 2*π) cg (fun t _ => by
    refine ((h.du t).add ((h.du (t + π)).comp_add_const t π)).hasDerivWithinAt.congr_deriv ?_
    have p1 := h.pos t; have p2 := h.pos (t + π)
    rw [hM, hC]; field_simp; ring) (2*π) ⟨h2.le, le_rfl⟩
  have e : u (2*π + π) = u (0 + π) := by rw [show 2*π + π = 0 + π + 2*π by ring, h.per]
  simp only [e, h.ends] at this
  have p : 0 < u 0 + u (0 + π) := add_pos (h.pos _) (h.pos _)
  have e2 := mul_left_cancel₀ p.ne' ((mul_one _).trans this)
  exact exp_eq_one_iff _ |>.1 e2.symm

/-- Quadratic part of one sign, not zero. -/
theorem good_semi {a d : ℝ} {M : ℝ → ℝ} (hM : ∀ t, M (t + π) = -M t) (hd : d ≠ 0) :
    Good a M (fun t => d*cos t^2) := by
  have h2 := two_pi_pos'
  have cC : Continuous fun t => d*cos t^2 := by fun_prop
  refine good_of_unique fun u w hu hw => ?_
  by_contra hne
  have h0 : w 0 - u 0 ≠ 0 := fun h => hne (hu.eq_of_start cC hw (by linarith))
  have cu' : Continuous fun t => u (t + π) := hu.cont.comp (by fun_prop)
  have e1 := half_int cC hu hM fun t => by simp [cos_add_pi]
  have e2 : ∫ t in (0:ℝ)..2*π, (-a + d*cos t^2/(u t*w t)) = 0 := by
    have := hu.arc.sub cC hw.arc (2*π) ⟨h2.le, le_rfl⟩
    rw [hu.ends, hw.ends] at this
    have e2 := mul_left_cancel₀ h0 ((mul_one _).trans this)
    exact exp_eq_one_iff _ |>.1 e2.symm
  have pos : ∀ v : ℝ → ℝ, Continuous v → (∀ t, 0 < v t) →
      0 < ∫ t in (0:ℝ)..2*π, cos t^2/(u t*v t) := by
    intro v cv pv
    have c : Continuous fun t => cos t^2/(u t*v t) :=
      (by fun_prop : Continuous fun t => cos t^2).div (hu.cont.mul cv)
        fun t => (mul_pos (hu.pos _) (pv _)).ne'
    refine integral_pos h2 c.continuousOn (fun t _ => ?_) ⟨0, ⟨le_rfl, h2.le⟩, ?_⟩
    · exact div_nonneg (sq_nonneg _) (mul_pos (hu.pos _) (pv _)).le
    · have := hu.pos 0; have := pv 0; rw [cos_zero]; positivity
  have p1 := pos _ cu' fun t => hu.pos _
  have p2 := pos _ hw.cont hw.pos
  have i1 : IntervalIntegrable (fun t => cos t^2/(u t*u (t + π))) MeasureTheory.volume 0 (2*π) :=
    ((by fun_prop : Continuous fun t => cos t^2).div (hu.cont.mul cu')
      fun t => (mul_pos (hu.pos _) (hu.pos _)).ne').intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => cos t^2/(u t*w t)) MeasureTheory.volume 0 (2*π) :=
    ((by fun_prop : Continuous fun t => cos t^2).div (hu.cont.mul hw.cont)
      fun t => (mul_pos (hu.pos _) (hw.pos _)).ne').intervalIntegrable _ _
  have f1 : ∫ t in (0:ℝ)..2*π, (-a - d*cos t^2/(u t*u (t + π)))
      = (2*π)*(-a) - d*∫ t in (0:ℝ)..2*π, cos t^2/(u t*u (t + π)) := by
    rw [← integral_const_mul, ← sub_zero (2*π), ← smul_eq_mul (2*π - 0), ← integral_const,
      sub_zero, ← integral_sub (by simp) (i1.const_mul d)]
    exact integral_congr fun t _ => by ring
  have f2 : ∫ t in (0:ℝ)..2*π, (-a + d*cos t^2/(u t*w t))
      = (2*π)*(-a) + d*∫ t in (0:ℝ)..2*π, cos t^2/(u t*w t) := by
    rw [← integral_const_mul, ← sub_zero (2*π), ← smul_eq_mul (2*π - 0), ← integral_const,
      sub_zero, ← integral_add (by simp) (i2.const_mul d)]
    exact integral_congr fun t _ => by ring
  rw [f1] at e1; rw [f2] at e2
  have : d*((∫ t in (0:ℝ)..2*π, cos t^2/(u t*u (t + π)))
    + ∫ t in (0:ℝ)..2*π, cos t^2/(u t*w t)) = 0 := by linarith
  exact (mul_ne_zero hd (add_pos p1 p2).ne') this

/-- No quadratic part. -/
theorem good_linear {a : ℝ} {M : ℝ → ℝ} (hM : ∀ t, M (t + π) = -M t) :
    Good a M (fun _ => 0) := by
  by_cases ha : a = 0
  · subst ha
    refine .inr ⟨rfl, fun u hu ε hε => ⟨fun t => u t + ε/2, ⟨fun t => by have := hu.pos t; positivity, fun t => ?_,
      fun t => by simp only [hu.per]⟩, fun e => ?_, fun t => ?_⟩⟩
    · refine ((hu.du t).add_const (ε/2)).congr_deriv ?_; simp
    · have := congrFun e 0; linarith
    · simp only [add_sub_cancel_left]; rw [abs_of_pos (by linarith)]; linarith
  · refine good_of_unique fun u w hu _ => absurd ?_ ha
    have := half_int continuous_const hu hM fun _ => rfl
    simpa [pi_ne_zero] using this

/-- Linear part of the general system on the unit circle. -/
noncomputable def linR (b c t : ℝ) : ℝ := b*cos t + c*sin t
/-- Quadratic part of the general system on the unit circle. -/
noncomputable def quadR (d e t : ℝ) : ℝ := d*cos t^2 + e*(cos t*sin t)

theorem linR_pi (b c t : ℝ) : linR b c (t + π) = -linR b c t := by
  simp [linR, sin_add_pi, cos_add_pi]; ring

/-- The scalar equation of every system in the family. -/
theorem scalar_good (a b c d e : ℝ) : Good a (linR b c) (quadR d e) := by
  by_cases he : e = 0
  · subst he
    by_cases hd : d = 0
    · subst hd
      have : quadR 0 0 = fun _ => 0 := by funext t; simp [quadR]
      rw [this]; exact good_linear (linR_pi b c)
    · have : quadR d 0 = fun t => d*cos t^2 := by funext t; simp [quadR]
      rw [this]; exact good_semi (linR_pi b c) hd
  · -- rotate a zero direction of the quadratic part to angle zero
    obtain ⟨x, y, h1, h2, h3⟩ : ∃ x y : ℝ, x^2 + y^2 = 1 ∧ d*x^2 + e*(x*y) = 0 ∧
        -2*d*x*y + e*(x^2 - y^2) = -|e| := by
      rcases lt_or_gt_of_ne he with h | h
      · have hs : 0 < e^2 + d^2 := by positivity
        have hq := sq_sqrt hs.le
        have hq0 := sqrt_pos.2 hs
        refine ⟨e/√(e^2 + d^2), -d/√(e^2 + d^2), ?_, ?_, ?_⟩
        · field_simp; rw [hq]
        · field_simp; ring
        · rw [abs_of_neg h]; field_simp; rw [hq]; ring
      · exact ⟨0, 1, by norm_num, by ring, by rw [abs_of_pos h]; ring⟩
    obtain ⟨θ, hx, hy⟩ : ∃ θ, cos θ = x ∧ sin θ = y := by
      have hz : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, sqrt_eq_one]; linarith
      have hz0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
        intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
      exact ⟨Complex.arg ⟨x, y⟩, by rw [Complex.cos_arg hz0, hz, div_one],
        by rw [Complex.sin_arg, hz, div_one]⟩
    have hE : 0 < |e| := abs_pos.2 he
    have hs := sq_sqrt hE.le
    have hs0 := sqrt_pos.2 hE
    apply Good.of_shift θ
    apply Good.of_scale (c := (√|e|)⁻¹) (inv_pos.2 hs0)
    set b' := (√|e|)⁻¹*(b*x + c*y)
    set c' := (√|e|)⁻¹*(c*x - b*y)
    set D := (d*y^2 - e*(x*y))/|e|
    have e1 : (fun t => (√|e|)⁻¹*linR b c (t + θ)) = lin a b' (c' - a*b') := by
      funext t; simp only [linR, lin, sin_add, cos_add, hx, hy, b', c']; ring
    have e2 : (fun t => (√|e|)⁻¹^2*quadR d e (t + θ)) = quad a (D + a) := by
      funext t
      have h4 : quadR d e (t + θ) = |e| * quad a (D + a) t := by
        simp only [quadR, quad, sin_add, cos_add, hx, hy, D]
        field_simp
        linear_combination (cos t^2)*h2 + (sin t*cos t)*h3
      rw [h4, inv_pow, hs]; field_simp
    rw [e1, e2]
    exact nf_good _ _ _ _

/-- Quadratic part without zeros. -/
theorem good_definite {a : ℝ} {M C : ℝ → ℝ} (cC : Continuous C) (hM : ∀ t, M (t + π) = -M t)
    (hC : ∀ t, C (t + π) = C t) {σ : ℝ} (hσ : ∀ t, 0 < σ*C t) : Good a M C := by
  have h2 := two_pi_pos'
  refine good_of_unique fun u w hu hw => ?_
  by_contra hne
  have h0 : w 0 - u 0 ≠ 0 := fun h => hne (hu.eq_of_start cC hw (by linarith))
  have cu' : Continuous fun t => u (t + π) := hu.cont.comp (by fun_prop)
  have e1 := half_int cC hu hM hC
  have e2 : ∫ t in (0:ℝ)..2*π, (-a + C t/(u t*w t)) = 0 := by
    have := hu.arc.sub cC hw.arc (2*π) ⟨h2.le, le_rfl⟩
    rw [hu.ends, hw.ends] at this
    have e2 := mul_left_cancel₀ h0 ((mul_one _).trans this)
    exact exp_eq_one_iff _ |>.1 e2.symm
  have c1 : Continuous fun t => -a - C t/(u t*u (t + π)) :=
    continuous_const.sub (cC.div (hu.cont.mul cu') fun t => (mul_pos (hu.pos _) (hu.pos _)).ne')
  have c2 : Continuous fun t => -a + C t/(u t*w t) :=
    continuous_const.add (cC.div (hu.cont.mul hw.cont) fun t => (mul_pos (hu.pos _) (hw.pos _)).ne')
  have pos : 0 < ∫ t in (0:ℝ)..2*π, σ*((-a + C t/(u t*w t)) - (-a - C t/(u t*u (t + π)))) := by
    refine intervalIntegral_pos_of_pos_on ((continuous_const.mul (c2.sub c1)).intervalIntegrable _ _)
      (fun t _ => ?_) h2
    have p1 := hu.pos t; have p2 := hw.pos t; have p3 := hu.pos (t + π)
    have e : σ*((-a + C t/(u t*w t)) - (-a - C t/(u t*u (t + π))))
        = σ*C t*(1/(u t*w t) + 1/(u t*u (t + π))) := by ring
    rw [e]; exact mul_pos (hσ t) (by positivity)
  rw [integral_const_mul, integral_sub (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _),
    e1, e2] at pos
  simp at pos

/-- Quadratic part of the system with all three quadratic coefficients. -/
noncomputable def quadG (d e f t : ℝ) : ℝ := d*cos t^2 + e*(cos t*sin t) + f*sin t^2

/-- The scalar equation of every rigid system with `F` of degree at most two. -/
theorem scalar_general (a b c d e f : ℝ) : Good a (linR b c) (quadG d e f) := by
  have cC : Continuous (quadG d e f) := by unfold quadG; fun_prop
  by_cases hz : ∃ θ, quadG d e f θ = 0
  · obtain ⟨θ, hθ⟩ := hz
    -- after a shift the quadratic part vanishes at angle `π/2`
    apply Good.of_shift (θ - π/2)
    have hs := sin_sq_add_cos_sq θ
    have h1 : (fun t => linR b c (t + (θ - π/2)))
        = linR (b*sin θ - c*cos θ) (b*cos θ + c*sin θ) := by
      funext t
      simp only [linR, sin_add, cos_add, sin_sub, cos_sub, sin_pi_div_two, cos_pi_div_two]; ring
    have h2 : (fun t => quadG d e f (t + (θ - π/2)))
        = quadR (d*sin θ^2 - e*(cos θ*sin θ) + f*cos θ^2)
          (2*d*(sin θ*cos θ) + e*(sin θ^2 - cos θ^2) - 2*f*(sin θ*cos θ)) := by
      funext t
      simp only [quadG, quadR, sin_add, cos_add, sin_sub, cos_sub, sin_pi_div_two,
        cos_pi_div_two] at hθ ⊢
      linear_combination (sin t^2)*hθ
    rw [h1, h2]; exact scalar_good _ _ _ _ _
  · push Not at hz
    have hpi : ∀ t, quadG d e f (t + π) = quadG d e f t := fun t => by
      simp [quadG, sin_add_pi, cos_add_pi]
    rcases lt_or_gt_of_ne (hz 0) with h | h
    · refine good_definite cC (linR_pi b c) hpi (σ := -1) fun t => ?_
      by_contra hn
      obtain ⟨θ, -, h1⟩ := intermediate_value_uIcc (a := 0) (b := t) cC.continuousOn
        (show (0:ℝ) ∈ _ from Set.mem_uIcc.2 (.inl ⟨h.le, by linarith⟩))
      exact hz θ h1
    · refine good_definite cC (linR_pi b c) hpi (σ := 1) fun t => ?_
      by_contra hn
      obtain ⟨θ, -, h1⟩ := intermediate_value_uIcc (a := 0) (b := t) cC.continuousOn
        (show (0:ℝ) ∈ _ from Set.mem_uIcc.2 (.inr ⟨by linarith, h.le⟩))
      exact hz θ h1

end Gasull
