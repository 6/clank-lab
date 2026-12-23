import Gasull.Normal

/-! Positive solutions of `u' = -a u - M - C/u`: ordering, periodic extension, barriers. -/

open Set Filter Topology Real intervalIntegral

namespace Gasull

/-- A positive `2π`-periodic solution. -/
structure Sol (a : ℝ) (M C u : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < u t
  du : ∀ t, HasDerivAt u (-a*u t - M t - C t/u t) t
  per : ∀ t, u (t + 2*π) = u t

/-- A positive solution on one turn, extended continuously. -/
structure Arc (a : ℝ) (M C u : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < u t
  cont : Continuous u
  du : ∀ t ∈ Icc 0 (2*π), HasDerivWithinAt u (-a*u t - M t - C t/u t) (Icc 0 (2*π)) t

theorem Sol.cont {a : ℝ} {M C u : ℝ → ℝ} (h : Sol a M C u) : Continuous u :=
  continuous_iff_continuousAt.2 fun t => (h.du t).continuousAt

theorem Sol.arc {a : ℝ} {M C u : ℝ → ℝ} (h : Sol a M C u) : Arc a M C u :=
  ⟨h.pos, h.cont, fun t _ => (h.du t).hasDerivWithinAt⟩

theorem Sol.ends {a : ℝ} {M C u : ℝ → ℝ} (h : Sol a M C u) : u (2*π) = u 0 := by
  simpa using h.per 0

theorem two_pi_pos' : (0:ℝ) < 2*π := by positivity

/-- Solutions of a linear equation on one turn. -/
theorem exp_sol {z g : ℝ → ℝ} {T : ℝ} (cg : Continuous g)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (g t*z t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, z t = z 0*exp (∫ x in (0:ℝ)..t, g x) := by
  have D : ∀ t, HasDerivAt (fun t => ∫ x in (0:ℝ)..t, g x) (g t) t := fun t =>
    (cg.integral_hasStrictDerivAt 0 t).hasDerivAt
  let Z := fun t => z t*exp (-∫ x in (0:ℝ)..t, g x)
  have hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z 0 (Icc 0 T) t := fun t ht => by
    refine ((hz t ht).mul ((D t).neg.exp.hasDerivWithinAt)).congr_deriv ?_
    ring
  have h := constant_of_has_deriv_right_zero (f := Z) (fun t ht => (hZ t ht).continuousWithinAt)
    fun t ht => ((hZ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
  intro t ht
  have h1 := h t ht
  simp only [Z, integral_same, exp_neg, exp_zero, inv_one, mul_one] at h1
  have := exp_pos (∫ x in (0:ℝ)..t, g x)
  rw [← h1]; field_simp

/-- Difference of two solutions. -/
theorem Arc.sub {a : ℝ} {M C u v : ℝ → ℝ} (cC : Continuous C) (hu : Arc a M C u)
    (hv : Arc a M C v) : ∀ t ∈ Icc 0 (2*π),
    v t - u t = (v 0 - u 0)*exp (∫ x in (0:ℝ)..t, (-a + C x/(u x*v x))) := by
  refine exp_sol (z := fun t => v t - u t) ?_ fun t ht => ?_
  · exact continuous_const.add (cC.div (hu.cont.mul hv.cont) fun t =>
      (mul_pos (hu.pos t) (hv.pos t)).ne')
  · refine ((hv.du t ht).sub (hu.du t ht)).congr_deriv ?_
    have := hu.pos t; have := hv.pos t
    field_simp; ring

/-- Two periodic solutions with the same start agree. -/
theorem Sol.eq_of_start {a : ℝ} {M C u v : ℝ → ℝ} (cC : Continuous C) (hu : Sol a M C u)
    (hv : Sol a M C v) (h : u 0 = v 0) : u = v := by
  have h1 : ∀ t ∈ Icc 0 (2*π), u t = v t := fun t ht => by
    have := hu.arc.sub cC hv.arc t ht
    rw [h, sub_self, zero_mul] at this; linarith
  funext t
  have pu : Function.Periodic u (2*π) := hu.per
  have pv : Function.Periodic v (2*π) := hv.per
  obtain ⟨y, hy, e⟩ := (pu.sub pv).exists_mem_Ico₀ two_pi_pos' t
  have := h1 y ⟨hy.1, hy.2.le⟩
  simp only [Pi.sub_apply] at e
  linarith

/-- A solution which closes up after one turn extends to a periodic solution. -/
theorem Arc.extend {a : ℝ} {M C u : ℝ → ℝ} (hu : Arc a M C u) (h : u (2*π) = u 0)
    (pM : ∀ t, M (t + 2*π) = M t) (pC : ∀ t, C (t + 2*π) = C t) :
    ∃ v, Sol a M C v ∧ ∀ t ∈ Icc 0 (2*π), v t = u t := by
  have h2 := two_pi_pos'
  let v := fun t => u (toIcoMod h2 0 t)
  have pv : Function.Periodic v (2*π) := fun t => by simp only [v, toIcoMod_add_right]
  have pG : ∀ x : ℝ → ℝ, Function.Periodic x (2*π) →
      Function.Periodic (fun t => -a*x t - M t - C t/x t) (2*π) := fun x hx t => by
    simp only [pM, pC, hx t]
  have e0 : ∀ t ∈ Ico 0 (2*π), v t = u t := fun t ht => by
    simp only [v]; rw [(toIcoMod_eq_self h2).2 (by simpa using ht)]
  have e1 : ∀ t ∈ Icc 0 (2*π), v t = u t := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with h3 | h3
    · rw [h3, h, ← e0 0 ⟨le_rfl, h2⟩]; simpa using pv 0
    · exact e0 t ⟨ht.1, h3⟩
  -- derivative at points of the first turn, both ends included
  have dR : ∀ t ∈ Ico 0 (2*π), HasDerivWithinAt v (-a*v t - M t - C t/v t) (Ici t) t := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    rw [e1 t ht']
    exact ((hu.du t ht').congr e1 (e1 t ht')).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have dL : ∀ t ∈ Ioc 0 (2*π), HasDerivWithinAt v (-a*v t - M t - C t/v t) (Iic t) t := by
    intro t ht
    have ht' := Ioc_subset_Icc_self ht
    rw [e1 t ht']
    exact ((hu.du t ht').congr e1 (e1 t ht')).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht)
  have dL0 : HasDerivWithinAt v (-a*v 0 - M 0 - C 0/v 0) (Iic 0) 0 := by
    have h3 := dL (2*π) ⟨h2, le_rfl⟩
    have h4 := pG v pv 0
    simp only [zero_add] at h4
    rw [h4] at h3
    have h5 : HasDerivWithinAt (fun t => v (t + 2*π)) (-a*v 0 - M 0 - C 0/v 0) (Iic 0) 0 := by
      have h6 := HasDerivWithinAt.scomp (0:ℝ) (h := fun t : ℝ => t + 2*π) (h' := 1)
        (s := Iic 0) (t' := Iic (2*π)) (by simpa using h3)
        ((hasDerivAt_id' (0:ℝ)).add_const (2*π)).hasDerivWithinAt
        (fun x hx => by simp only [mem_Iic] at hx ⊢; linarith)
      simpa [Function.comp_def] using h6
    exact h5.congr (fun x _ => (pv x).symm) (pv 0).symm
  have d : ∀ t ∈ Ico 0 (2*π), HasDerivAt v (-a*v t - M t - C t/v t) t := by
    intro t ht
    have hl : HasDerivWithinAt v (-a*v t - M t - C t/v t) (Iic t) t := by
      rcases eq_or_lt_of_le ht.1 with h3 | h3
      · rw [← h3]; exact dL0
      · exact dL t ⟨h3, ht.2.le⟩
    have := hl.union (dR t ht)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  refine ⟨v, ⟨fun t => hu.pos _, fun t => ?_, pv⟩, e1⟩
  have h3 := d _ (by simpa using toIcoMod_mem_Ico h2 0 t)
  set n := toIcoDiv h2 0 t
  have h4 : toIcoMod h2 0 t = t - n*(2*π) := by
    rw [toIcoMod]; simp [n]
  rw [h4] at h3
  have h5 := h3.comp_sub_const t (n*(2*π))
  have h6 : ∀ x, v (x - n*(2*π)) = v x := fun x => pv.sub_int_mul_eq n
  have h7 := (pG v pv).sub_int_mul_eq (x := t) n
  simp only [h6] at h5
  simp only [h6] at h7
  rwa [h7] at h5

/-- Positivity between two positive ends for a linear equation with one-signed forcing. -/
theorem pos_between {w c f : ℝ → ℝ} {p q : ℝ} (cc : Continuous c)
    (hw : ∀ t, HasDerivAt w (c t*w t + f t) t)
    (hf : (∀ t ∈ Icc p q, 0 ≤ f t) ∨ ∀ t ∈ Icc p q, f t ≤ 0) (hp : 0 < w p) (hq : 0 < w q) :
    ∀ t ∈ Icc p q, 0 < w t := by
  let E := fun t => exp (-∫ x in (0:ℝ)..t, c x)
  have hE : ∀ t, 0 < E t := fun t => exp_pos _
  have D : ∀ t, HasDerivAt (fun t => w t*E t) (f t*E t) t := fun t => by
    have h := (hw t).mul ((cc.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp)
    refine h.congr_deriv ?_
    simp only [E, Pi.neg_apply]; ring
  have cD : ContinuousOn (fun t => w t*E t) (Icc p q) := fun t _ =>
    (D t).continuousAt.continuousWithinAt
  have dD : DifferentiableOn ℝ (fun t => w t*E t) (interior (Icc p q)) := fun t _ =>
    (D t).differentiableAt.differentiableWithinAt
  intro t ht
  have hpq := ht.1.trans ht.2
  refine pos_of_mul_pos_left ?_ (hE t).le
  rcases hf with hf | hf
  · have := monotoneOn_of_deriv_nonneg (convex_Icc _ _) cD dD fun x hx => by
      rw [(D x).deriv]; exact mul_nonneg (hf x (interior_subset hx)) (hE x).le
    exact (mul_pos hp (hE p)).trans_le (this ⟨le_rfl, hpq⟩ ht ht.1)
  · have := antitoneOn_of_deriv_nonpos (convex_Icc _ _) cD dD fun x hx => by
      rw [(D x).deriv]; exact mul_nonpos_of_nonpos_of_nonneg (hf x (interior_subset hx)) (hE x).le
    exact (mul_pos hq (hE q)).trans_le (this ht ⟨hpq, le_rfl⟩ ht.2)

theorem cont_lin (a b k : ℝ) : Continuous (lin a b k) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_lin a b k t).continuousAt
theorem cont_quad (a l : ℝ) : Continuous (quad a l) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_quad a l t).continuousAt

/-- A positive periodic solution of the normal form lies above both barriers. -/
theorem Sol.orbit {a b k l r : ℝ} {u : ℝ → ℝ} (h : Sol a (lin a b k) (quad a l) u) (hr : 0 < r)
    (hb : b = 1/r - r) : Orbit a b k l r u := by
  have cu := h.cont
  have du : ∀ t, HasDerivAt u (fld a b k l t (u t)) t := fun t => by
    rw [fld_eq (h.pos t).ne']; exact h.du t
  -- it suffices to look at one turn
  have per1 : ∀ m : ℝ, (∀ t ∈ Icc 0 (2*π), 0 < u t - m*sin t) → ∀ t, m*sin t < u t := by
    intro m hm t
    have p1 : Function.Periodic (fun t => u t - m*sin t) (2*π) := fun x => by
      simp only [h.per x, sin_add_two_pi]
    obtain ⟨y, hy, e⟩ := p1.exists_mem_Ico₀ two_pi_pos' t
    have := hm y ⟨hy.1, hy.2.le⟩
    have e : u t - m*sin t = u y - m*sin y := e
    linarith
  have ends : ∀ m : ℝ, 0 < u 0 - m*sin 0 ∧ 0 < u π - m*sin π ∧ 0 < u (2*π) - m*sin (2*π) := by
    intro m; simp [h.pos]
  have h1 : ∀ t, r*sin t < u t := by
    refine per1 r fun t ht => ?_
    rcases le_total t π with h3 | h3
    · refine pos_between (w := fun t => u t - r*sin t)
        (c := fun t => -a*(u t + sin t/r)/u t - cos t/(r*u t) - k*(sin t/u t))
        (f := fun t => -(k*r + l)*(sin t^2/u t)) (p := 0) (q := π) ?_ (fun t => ?_) ?_
        (ends r).1 (ends r).2.1 t ⟨ht.1, h3⟩
      · have : ∀ t, u t ≠ 0 := fun t => (h.pos t).ne'
        have : ∀ t, r*u t ≠ 0 := fun t => (mul_pos hr (h.pos t)).ne'
        fun_prop (disch := assumption)
      · refine ((du t).sub ((hasDerivAt_sin t).const_mul r)).congr_deriv ?_
        have := h.pos t
        rw [hb]; unfold fld rho; field_simp; ring
      · rcases le_total 0 (-(k*r + l)) with h4 | h4
        · exact .inl fun t _ => mul_nonneg h4 (div_nonneg (sq_nonneg _) (h.pos t).le)
        · exact .inr fun t _ => mul_nonpos_of_nonpos_of_nonneg h4 (div_nonneg (sq_nonneg _) (h.pos t).le)
    · have hs := sin_nonpos_of_nonpos_of_neg_pi_le (x := t - 2*π) (by linarith [ht.2]) (by linarith)
      rw [sin_sub_two_pi] at hs
      have := h.pos t; nlinarith
  have h2 : ∀ t, -(1/r)*sin t < u t := by
    refine per1 (-(1/r)) fun t ht => ?_
    rcases le_total t π with h3 | h3
    · have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 h3
      have := h.pos t; have : 0 ≤ 1/r*sin t := by positivity
      linarith
    · refine pos_between (w := fun t => u t - -(1/r)*sin t)
        (c := fun t => -a*(u t - r*sin t)/u t + r*cos t/u t - k*(sin t/u t))
        (f := fun t => (k/r - l)*(sin t^2/u t)) (p := π) (q := 2*π) ?_ (fun t => ?_) ?_
        (ends _).2.1 (ends _).2.2 t ⟨h3, ht.2⟩
      · have : ∀ t, u t ≠ 0 := fun t => (h.pos t).ne'
        fun_prop (disch := assumption)
      · refine ((du t).sub ((hasDerivAt_sin t).const_mul (-(1/r)))).congr_deriv ?_
        have := h.pos t
        rw [hb]; unfold fld rho; field_simp; ring
      · rcases le_total 0 (k/r - l) with h4 | h4
        · exact .inl fun t _ => mul_nonneg h4 (div_nonneg (sq_nonneg _) (h.pos t).le)
        · exact .inr fun t _ => mul_nonpos_of_nonpos_of_nonneg h4 (div_nonneg (sq_nonneg _) (h.pos t).le)
  exact ⟨hr, hb, du, h.per, h1, fun t => by have := h2 t; rw [show -sin t/r = -(1/r)*sin t by ring]; exact this⟩

end Gasull
