import Gasull.Curves

/-! From periodic orbits in the plane to the scalar equation, and the final count. -/

open Set Filter Topology Real Metric intervalIntegral

namespace Gasull

/-- The planar rigid system `x' = -y + xF`, `y' = x + yF`, with `F` of degree at most two. -/
def field (a b c d e f : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let F := a + b*z.1 + c*z.2 + d*z.1^2 + e*z.1*z.2 + f*z.2^2
  (-z.2 + z.1*F, z.1 + z.2*F)

/-- The orbit of a nonconstant periodic solution. -/
def IsPeriodicOrbit (V : ℝ × ℝ → ℝ × ℝ) (γ : Set (ℝ × ℝ)) : Prop :=
  ∃ (z : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ (∀ t, HasDerivAt z (V (z t)) t) ∧
    (∀ t, z (t + T) = z t) ∧ (∃ t, z t ≠ z 0) ∧ γ = Set.range z

/-- A limit cycle is an isolated periodic orbit: some open set contains it and contains no other
periodic orbit. -/
def IsLimitCycle (V : ℝ × ℝ → ℝ × ℝ) (γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit V γ ∧ ∃ U, IsOpen U ∧ γ ⊆ U ∧ ∀ γ', IsPeriodicOrbit V γ' → γ' ⊆ U → γ' = γ

/-- The point at angle `t` and distance `1/u t`. -/
noncomputable def pt (u : ℝ → ℝ) (t : ℝ) : ℝ × ℝ := (cos t/u t, sin t/u t)

theorem linR_per (b c t : ℝ) : linR b c (t + 2*π) = linR b c t := by simp [linR]
theorem quadG_per (d e f t : ℝ) : quadG d e f (t + 2*π) = quadG d e f t := by simp [quadG]
theorem linR_cont (b c : ℝ) : Continuous (linR b c) := by unfold linR; fun_prop
theorem quadG_cont (d e f : ℝ) : Continuous (quadG d e f) := by unfold quadG; fun_prop

section
variable {a b c d e f : ℝ} {u w : ℝ → ℝ}

theorem Sol.pt_per {M C : ℝ → ℝ} (h : Sol a M C u) (t : ℝ) : pt u (t + 2*π) = pt u t := by
  simp [pt, h.per]

theorem Sol.pt_cont {M C : ℝ → ℝ} (h : Sol a M C u) : Continuous (pt u) :=
  (continuous_cos.div h.cont fun t => (h.pos t).ne').prodMk
    (continuous_sin.div h.cont fun t => (h.pos t).ne')

theorem Sol.range_eq {M C : ℝ → ℝ} (h : Sol a M C u) :
    range (pt u) = pt u '' Icc 0 (2*π) := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  have p : Function.Periodic (pt u) (2*π) := h.pt_per
  obtain ⟨y, hy, e⟩ := p.exists_mem_Ico₀ two_pi_pos' t
  exact ⟨y, ⟨hy.1, hy.2.le⟩, e.symm⟩

/-- A periodic solution of the scalar equation gives a periodic orbit. -/
theorem Sol.orbit_plane (h : Sol a (linR b c) (quadG d e f) u) :
    IsPeriodicOrbit (field a b c d e f) (range (pt u)) := by
  refine ⟨pt u, 2*π, two_pi_pos', fun t => ?_, h.pt_per, ⟨π, fun he => ?_⟩, rfl⟩
  · have p := h.pos t
    have h1 := ((hasDerivAt_cos t).div (h.du t) p.ne').prodMk ((hasDerivAt_sin t).div (h.du t) p.ne')
    refine h1.congr_deriv ?_
    have hs := sin_sq_add_cos_sq t
    refine Prod.ext ?_ ?_
    · simp only [field, pt, linR, quadG]; field_simp; ring
    · simp only [field, pt, linR, quadG]; field_simp; ring
  · have h1 := congrArg Prod.fst he
    simp only [pt, cos_pi, cos_zero] at h1
    have h2 := div_pos one_pos (h.pos 0)
    have h3 := div_pos one_pos (h.pos π)
    rw [neg_div] at h1; linarith

/-- Two scalar solutions with a common point in the plane agree. -/
theorem Sol.eq_of_pt {M C : ℝ → ℝ} (cC : Continuous C) (hu : Sol a M C u) (hw : Sol a M C w)
    {t s : ℝ} (h : pt u t = pt w s) : u = w := by
  have p := hu.pos t; have q := hw.pos s
  have h1 : cos t/u t = cos s/w s := congrArg Prod.fst h
  have h2 : sin t/u t = sin s/w s := congrArg Prod.snd h
  have h3 : (1/u t)^2 = (1/w s)^2 := by
    have e1 : (1/u t)^2 = (cos t/u t)^2 + (sin t/u t)^2 := by
      have := sin_sq_add_cos_sq t; field_simp; linarith
    have e2 : (1/w s)^2 = (cos s/w s)^2 + (sin s/w s)^2 := by
      have := sin_sq_add_cos_sq s; field_simp; linarith
    rw [e1, e2, h1, h2]
  have h4 : u t = w s := by
    have := (sq_eq_sq₀ (by positivity) (by positivity)).1 h3
    field_simp at this; linarith
  rw [h4] at h1 h2
  have h5 : cos t = cos s := by field_simp at h1; exact h1
  have h6 : sin t = sin s := by field_simp at h2; exact h2
  have h7 : cos (s - t) = 1 := by
    rw [cos_sub, h5, h6]; have := sin_sq_add_cos_sq s; nlinarith
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h7
  have h8 : w s = w t := by
    have pw : Function.Periodic w (2*π) := hw.per
    rw [show s = t + n*(2*π) by linarith]; exact pw.int_mul n t
  have h9 := (hu.shift t).eq_of_start (cC.comp (by fun_prop)) (hw.shift t)
    (by simp only [zero_add]; rw [h4, h8])
  funext x
  have := congrFun h9 (x - t)
  simpa using this

/-- A linear equation on the whole line. -/
theorem exp_solR {z g : ℝ → ℝ} (cg : Continuous g) (hz : ∀ t, HasDerivAt z (g t*z t) t) (t : ℝ) :
    z t = z 0*exp (∫ x in (0:ℝ)..t, g x) := by
  have D : ∀ t, HasDerivAt (fun t => z t*exp (-∫ x in (0:ℝ)..t, g x)) 0 t := fun t => by
    refine ((hz t).mul ((cg.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp)).congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  have h1 := is_const_of_deriv_eq_zero (fun t => (D t).differentiableAt) (fun t => (D t).deriv) t 0
  simp only [integral_same, exp_neg, exp_zero, inv_one, mul_one] at h1
  have := exp_pos (∫ x in (0:ℝ)..t, g x)
  rw [← h1]; field_simp

/-- Every periodic orbit of the plane system comes from the scalar equation. -/
theorem exists_sol {γ : Set (ℝ × ℝ)} (h : IsPeriodicOrbit (field a b c d e f) γ) :
    ∃ u, Sol a (linR b c) (quadG d e f) u ∧ γ = range (pt u) := by
  obtain ⟨z, T, hT, hz, hper, ⟨t1, ht1⟩, rfl⟩ := h
  have cz : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  let F := fun t => a + b*(z t).1 + c*(z t).2 + d*(z t).1^2 + e*(z t).1*(z t).2 + f*(z t).2^2
  have cF : Continuous F := by fun_prop
  have dx : ∀ t, HasDerivAt (fun t => (z t).1) (-(z t).2 + (z t).1*F t) t := fun t => by
    simpa [field, F] using (hz t).hasFDerivAt.fst.hasDerivAt
  have dy : ∀ t, HasDerivAt (fun t => (z t).2) ((z t).1 + (z t).2*F t) t := fun t => by
    simpa [field, F] using (hz t).hasFDerivAt.snd.hasDerivAt
  let E := fun t => exp (∫ x in (0:ℝ)..t, F x)
  have hE : ∀ t, 0 < E t := fun t => exp_pos _
  have dE : ∀ t, HasDerivAt E (E t*F t) t := fun t =>
    (cF.integral_hasStrictDerivAt 0 t).hasDerivAt.exp
  have E0 : E 0 = 1 := by simp [E]
  -- in the rotating frame the direction is fixed
  have hp : ∀ t, (z t).1*cos t + (z t).2*sin t = (z 0).1*E t := fun t => by
    have := exp_solR (z := fun t => (z t).1*cos t + (z t).2*sin t) cF (fun t => by
      refine (((dx t).mul (hasDerivAt_cos t)).add ((dy t).mul (hasDerivAt_sin t))).congr_deriv ?_
      ring) t
    simpa using this
  have hq : ∀ t, (z t).2*cos t - (z t).1*sin t = (z 0).2*E t := fun t => by
    have := exp_solR (z := fun t => (z t).2*cos t - (z t).1*sin t) cF (fun t => by
      refine (((dy t).mul (hasDerivAt_cos t)).sub ((dx t).mul (hasDerivAt_sin t))).congr_deriv ?_
      ring) t
    simpa using this
  have hx : ∀ t, (z t).1 = E t*((z 0).1*cos t - (z 0).2*sin t) := fun t => by
    have := sin_sq_add_cos_sq t
    linear_combination cos t*hp t - sin t*hq t - (z t).1*this
  have hy : ∀ t, (z t).2 = E t*((z 0).1*sin t + (z 0).2*cos t) := fun t => by
    have := sin_sq_add_cos_sq t
    linear_combination sin t*hp t + cos t*hq t - (z t).2*this
  -- polar form of the starting point
  have hne : z 0 ≠ 0 := by
    intro h0
    have i1 : (z 0).1 = 0 := by rw [h0]; rfl
    have i2 : (z 0).2 = 0 := by rw [h0]; rfl
    refine ht1 (Prod.ext ?_ ?_)
    · rw [hx t1, i1, i2]; ring
    · rw [hy t1, i1, i2]; ring
  obtain ⟨R, φ, hR, h1, h2⟩ : ∃ R φ, 0 < R ∧ (z 0).1 = R*cos φ ∧ (z 0).2 = R*sin φ := by
    let ζ : ℂ := ⟨(z 0).1, (z 0).2⟩
    have hζ : ζ ≠ 0 := fun h => hne (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
    refine ⟨‖ζ‖, Complex.arg ζ, norm_pos_iff.2 hζ, ?_, ?_⟩
    · exact (Complex.norm_mul_cos_arg ζ).symm
    · exact (Complex.norm_mul_sin_arg ζ).symm
  have hx' : ∀ t, (z t).1 = R*E t*cos (t + φ) := fun t => by rw [hx, h1, h2, cos_add]; ring
  have hy' : ∀ t, (z t).2 = R*E t*sin (t + φ) := fun t => by rw [hy, h1, h2, sin_add]; ring
  -- the period is a multiple of a full turn
  have nsq : ∀ t, (z t).1^2 + (z t).2^2 = (R*E t)^2 := fun t => by
    rw [hx', hy']; have := sin_sq_add_cos_sq (t + φ); linear_combination (R*E t)^2*this
  have ET : ∀ t, E (t + T) = E t := fun t => by
    have i1 := nsq (t + T)
    rw [hper, nsq t] at i1
    have i2 := (sq_eq_sq₀ (mul_pos hR (hE _)).le (mul_pos hR (hE _)).le).1 i1
    exact (mul_left_cancel₀ hR.ne' i2).symm
  have hcos : cos T = 1 := by
    have i0 := hper 0
    rw [zero_add] at i0
    have ee : E T = 1 := by have := ET 0; rwa [zero_add, E0] at this
    have i1 := hx' T; have i2 := hy' T
    rw [i0, h1, ee, mul_one] at i1
    rw [i0, h2, ee, mul_one] at i2
    have i3 := mul_left_cancel₀ hR.ne' i1
    have i4 := mul_left_cancel₀ hR.ne' i2
    have : cos T = cos (T + φ)*cos φ + sin (T + φ)*sin φ := by rw [← cos_sub]; congr 1; ring
    rw [this, ← i3, ← i4]; have := sin_sq_add_cos_sq φ; linarith
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hcos
  have n0 : 0 < n := by
    have : (0:ℝ) < n := pos_of_mul_pos_left (hn ▸ hT) two_pi_pos'.le
    exact_mod_cast this
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le n0.le
  have m0 : m ≠ 0 := by rintro rfl; simp at n0
  -- reciprocal radius as a function of the angle
  let u := fun t => 1/(R*E (t - φ))
  have pu : ∀ t, 0 < u t := fun t => one_div_pos.2 (mul_pos hR (hE _))
  have ept : ∀ t, pt u t = z (t - φ) := fun t => by
    refine Prod.ext ?_ ?_
    · rw [hx']; simp only [pt, u, sub_add_cancel]; field_simp
    · rw [hy']; simp only [pt, u, sub_add_cancel]; field_simp
  have du : ∀ t, HasDerivAt u (-a*u t - linR b c t - quadG d e f t/u t) t := fun t => by
    have i1 := ((dE (t - φ)).comp_sub_const t φ).const_mul R
    have i2 := i1.inv (mul_pos hR (hE _)).ne'
    have i3 : HasDerivAt u _ t := i2.congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp [u])
    refine i3.congr_deriv ?_
    have p := hE (t - φ)
    have j1 := congrArg Prod.fst (ept t); have j2 := congrArg Prod.snd (ept t)
    simp only [pt] at j1 j2
    simp only [F, ← j1, ← j2, u, linR, quadG]
    field_simp; ring
  have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (du t).continuousAt
  have uT : u (0 + m*(2*π)) = u 0 := by
    have : (m:ℝ)*(2*π) = T := by simpa using hn
    rw [this]; simp only [u]; rw [show 0 + T - φ = 0 - φ + T by ring, ET]
  -- monotone iteration of the return map
  have cg : Continuous fun t => -a + quadG d e f t/(u t*u (t + 2*π)) :=
    continuous_const.add ((quadG_cont d e f).div (cu.mul (cu.comp (by fun_prop)))
      fun t => (mul_pos (pu _) (pu _)).ne')
  have diff : ∀ t, u (t + 2*π) - u t
      = (u (0 + 2*π) - u 0)*exp (∫ x in (0:ℝ)..t, (-a + quadG d e f x/(u x*u (x + 2*π)))) := fun t =>
    exp_solR (z := fun t => u (t + 2*π) - u t) cg (fun t => by
      refine (((du (t + 2*π)).comp_add_const t (2*π)).sub (du t)).congr_deriv ?_
      have := pu t; have := pu (t + 2*π)
      rw [linR_per, quadG_per]; field_simp; ring) t
  have h0 : u (0 + 2*π) - u 0 = 0 := by
    by_contra hne
    have key : ∀ (σ : ℝ), 0 < σ*(u (0 + 2*π) - u 0) → ∀ k : ℕ, 0 < k →
        0 < σ*(u (0 + k*(2*π)) - u 0) := by
      intro σ hσ k hk
      induction k, hk using Nat.le_induction with
      | base => simpa using hσ
      | succ k _ ih =>
        have i1 := diff (0 + k*(2*π))
        have i2 := mul_pos hσ (exp_pos
          (∫ x in (0:ℝ)..(0 + k*(2*π)), (-a + quadG d e f x/(u x*u (x + 2*π)))))
        have i3 : (0:ℝ) + ((k + 1 : ℕ) : ℝ)*(2*π) = 0 + k*(2*π) + 2*π := by push_cast; ring
        have i4 : σ*(u (0 + k*(2*π) + 2*π) - u 0) = σ*(u (0 + k*(2*π)) - u 0)
            + σ*(u (0 + 2*π) - u 0)*exp
              (∫ x in (0:ℝ)..(0 + k*(2*π)), (-a + quadG d e f x/(u x*u (x + 2*π)))) := by
          linear_combination σ*i1
        rw [i3, i4]
        exact add_pos ih i2
    rcases lt_or_gt_of_ne hne with h | h
    · have := key (-1) (by linarith) m (Nat.pos_of_ne_zero m0); rw [uT] at this; simp at this
    · have := key 1 (by linarith) m (Nat.pos_of_ne_zero m0); rw [uT] at this; simp at this
  refine ⟨u, ⟨pu, du, fun t => ?_⟩, ?_⟩
  · have := diff t; rw [h0, zero_mul] at this; linarith
  · ext p; constructor
    · rintro ⟨t, rfl⟩; exact ⟨t + φ, by rw [ept, add_sub_cancel_right]⟩
    · rintro ⟨t, rfl⟩; exact ⟨t - φ, (ept t).symm⟩

/-- A solution which is not isolated does not give a limit cycle. -/
theorem Loose.not_cycle (h : Loose a (linR b c) (quadG d e f) u)
    (hu : Sol a (linR b c) (quadG d e f) u) : ¬ IsLimitCycle (field a b c d e f) (range (pt u)) := by
  rintro ⟨-, U, oU, hU, hiso⟩
  have hK : IsCompact (range (pt u)) := by
    rw [hu.range_eq]; exact isCompact_Icc.image hu.pt_cont
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open oU hU
  have h2 := two_pi_pos'
  obtain ⟨tm, -, hm⟩ := isCompact_Icc.exists_isMinOn (⟨0, le_rfl, h2.le⟩ : (Icc 0 (2*π)).Nonempty)
    hu.cont.continuousOn
  have low : ∀ t, u tm ≤ u t := fun t => by
    have p : Function.Periodic u (2*π) := hu.per
    obtain ⟨y, hy, e⟩ := p.exists_mem_Ico₀ h2 t
    rw [e]; exact hm ⟨hy.1, hy.2.le⟩
  have pm := hu.pos tm
  set m := u tm with hmdef
  obtain ⟨v, hv, hne, hlt⟩ := h (min (m/2) (δ*m^2/4)) (by positivity)
  refine hne ?_
  have hr : range (pt v) = range (pt u) := by
    refine hiso _ hv.orbit_plane fun p hp => hsub ?_
    obtain ⟨t, rfl⟩ := hp
    rw [mem_thickening_iff]
    refine ⟨pt u t, ⟨t, rfl⟩, ?_⟩
    have l1 := (hlt t).trans_le (min_le_left _ _)
    have l2 := (hlt t).trans_le (min_le_right _ _)
    have p1 : m/2 < v t := by linarith [(abs_lt.1 l1).1, low t]
    have p2 := low t
    have pv := hv.pos t; have pu := hu.pos t
    have key : ∀ x : ℝ, |x| ≤ 1 → |x/v t - x/u t| < δ := by
      intro x hx
      have e : x/v t - x/u t = x*(-(v t - u t)/(v t*u t)) := by field_simp; ring
      rw [e, abs_mul, abs_div, abs_neg, abs_of_pos (mul_pos pv pu)]
      have p3 : m/2*m ≤ v t*u t := mul_le_mul p1.le p2 pm.le pv.le
      calc |x| * (|v t - u t|/(v t*u t)) ≤ 1*(|v t - u t|/(m/2*m)) := by gcongr
        _ ≤ (δ*m^2/4)/(m/2*m) := by rw [one_mul]; gcongr
        _ = δ/2 := by field_simp; ring
        _ < δ := by linarith
    rw [Prod.dist_eq]
    exact max_lt (key _ (abs_cos_le_one t)) (key _ (abs_sin_le_one t))
  obtain ⟨s, hs⟩ : pt v 0 ∈ range (pt u) := hr ▸ ⟨0, rfl⟩
  exact hv.eq_of_pt (quadG_cont d e f) hu hs.symm

end

/-- The upper bound. -/
theorem at_most_two (a b c d e f : ℝ) : {γ | IsLimitCycle (field a b c d e f) γ}.encard ≤ 2 := by
  rcases scalar_general a b c d e f with h | ⟨-, h⟩
  · refine le_trans (Set.encard_le_encard (t := (fun u => range (pt u)) ''
      {u | Sol a (linR b c) (quadG d e f) u}) ?_) ((Set.encard_image_le _ _).trans h)
    intro γ hγ
    obtain ⟨u, hu, rfl⟩ := exists_sol hγ.1
    exact ⟨u, hu, rfl⟩
  · have : {γ | IsLimitCycle (field a b c d e f) γ} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun γ hγ => ?_
      obtain ⟨u, hu, rfl⟩ := exists_sol hγ.1
      exact (h u hu).not_cycle hu hγ
    rw [this]; simp

end Gasull
