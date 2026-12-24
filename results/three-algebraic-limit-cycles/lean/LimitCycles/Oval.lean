import LimitCycles.Flow

/-! A star-shaped oval with a positive cofactor certificate is a hyperbolic limit cycle. -/

open Set Filter Topology

namespace AlgebraicLimitCycles

/-- `Γ` is the image of a nonconstant periodic solution. -/
def IsPeriodicOrbit (X : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsSolution X γ ∧ 0 < T ∧ (∀ t, γ (t + T) = γ t) ∧
    (∃ t, γ t ≠ γ 0) ∧ range γ = Γ

/-- `Γ` is a periodic orbit with a neighborhood that contains no other periodic orbit. -/
def IsLimitCycle (X : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit X Γ ∧ ∃ U, IsOpen U ∧ Γ ⊆ U ∧ ∀ Γ', IsPeriodicOrbit X Γ' → Γ' ⊆ U → Γ' = Γ

/-- A differentiable function whose derivative is positive at each of its zeros in `[a, b]`
does not vanish at both ends. -/
theorem no_two_zeros {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hpos : ∀ s ∈ Icc a b, g s = 0 → 0 < g' s) (ha : g a = 0) (hb : g b = 0) : False := by
  have hcont : ContinuousOn g (Icc a b) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  -- the first zero after `a`
  have ha' : ∀ᶠ s in 𝓝[>] a, 0 < g s := by
    have h := (hg a ⟨le_rfl, hab.le⟩).tendsto_slope.mono_left
      (nhdsWithin_mono a (fun s (hs : a < s) => ne_of_gt hs))
    have h2 := h.eventually_const_lt (hpos a ⟨le_rfl, hab.le⟩ ha)
    filter_upwards [h2, self_mem_nhdsWithin] with s hs (has : a < s)
    rw [slope_def_field, ha, sub_zero] at hs
    exact (div_pos_iff_of_pos_right (sub_pos.2 has)).1 hs
  obtain ⟨d, had, hd⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 ha'
  obtain ⟨e, hae, he⟩ := exists_between (lt_min had hab)
  have hed : e < d := lt_of_lt_of_le he (min_le_left _ _)
  have heb : e < b := lt_of_lt_of_le he (min_le_right _ _)
  let Z : Set ℝ := {s | s ∈ Icc e b ∧ g s = 0}
  have hZc : IsCompact Z := by
    have : Z = Icc e b ∩ g ⁻¹' {0} := rfl
    rw [this]
    exact isCompact_Icc.of_isClosed_subset
      ((hcont.mono (Icc_subset_Icc_left hae.le)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨m, hmZ, hm⟩ := hZc.exists_isLeast ⟨b, ⟨heb.le, le_rfl⟩, hb⟩
  have hge : 0 < g e := hd ⟨hae, hed⟩
  have hem : e < m := lt_of_le_of_ne hmZ.1.1 (fun h => by rw [h, hmZ.2] at hge; exact lt_irrefl _ hge)
  have hmI : m ∈ Icc a b := ⟨hae.le.trans hem.le, hmZ.1.2⟩
  have hposm : ∀ s ∈ Ioo e m, 0 < g s := by
    intro s hs
    by_contra hneg
    push Not at hneg
    have hsub : Icc e s ⊆ Icc a b := Icc_subset_Icc hae.le (hs.2.le.trans hmI.2)
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hs.1.le (hcont.mono hsub) ⟨hneg, hge.le⟩
    have := hm (show z ∈ Z from ⟨⟨hz.1, hz.2.trans (hs.2.le.trans hmI.2)⟩, hz0⟩)
    exact absurd this (not_le.2 (lt_of_le_of_lt hz.2 hs.2))
  have hle : 𝓝[<] m ≤ 𝓝[≠] m := nhdsWithin_mono m (fun s (hs : s < m) => ne_of_lt hs)
  have h := (hg m hmI).tendsto_slope.mono_left hle
  have h2 := h.eventually_const_lt (hpos m hmI hmZ.2)
  have h3 : ∀ᶠ s in 𝓝[<] m, s ∈ Ioo e m := Ioo_mem_nhdsLT hem
  obtain ⟨s, hs1, hs2⟩ := (h2.and h3).exists
  rw [slope_def_field, hmZ.2, sub_zero] at hs1
  have := div_neg_of_pos_of_neg (hposm s hs2) (sub_neg.2 hs2.2)
  linarith

/-- The data attached to one oval `{p ∈ R | f p = 0}` of an invariant curve. -/
structure OvalData (X : ℝ × ℝ → ℝ × ℝ) (f K : ℝ × ℝ → ℝ) (R : Set (ℝ × ℝ)) where
  compact : IsCompact R
  convex : Convex ℝ R
  /-- the oval does not meet the boundary of `R` -/
  inside : ∀ p ∈ R, f p = 0 → p ∈ interior R
  nonempty : ∃ p ∈ R, f p = 0
  /-- a centre about which the flow on the oval turns in one direction -/
  c : ℝ × ℝ
  turn : ∀ p ∈ R, f p = 0 → 0 < (p.1 - c.1) * (X p).2 - (p.2 - c.2) * (X p).1
  c_mem : c ∈ R
  /-- each ray from the centre crosses the oval in one direction -/
  σ : ℝ
  radial : ∀ p ∈ R, f p = 0 → 0 < σ * fderiv ℝ f p (p - c)
  /-- a function whose flow derivative makes the cofactor positive on the oval -/
  W : ℝ × ℝ → ℝ
  smoothW : ContDiff ℝ 1 W
  positive : ∀ p ∈ R, f p = 0 → 0 < K p + fderiv ℝ W p (X p)

variable {X : ℝ × ℝ → ℝ × ℝ} {f K : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)}

/-- Two points of the oval on the same ray from the centre coincide. -/
theorem OvalData.ray (D : OvalData X f K R) (hf : ContDiff ℝ 1 f) {p p' : ℝ × ℝ}
    (hp : p ∈ R) (hp0 : f p = 0) (hp' : p' ∈ R) (hp0' : f p' = 0) {r : ℝ} (hr : 0 < r)
    (h : p' - D.c = r • (p - D.c)) : p' = p := by
  wlog hr1 : 1 ≤ r generalizing p p' r
  · push Not at hr1
    refine (this hp' hp0' hp hp0 (r := r⁻¹) (inv_pos.2 hr) ?_ ((one_le_inv₀ hr).2 hr1.le)).symm
    rw [h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rcases hr1.eq_or_lt with rfl | hr1
  · rw [one_smul] at h; exact sub_left_injective h
  exfalso
  let w := p - D.c
  have hmem : ∀ s ∈ Icc (1 : ℝ) r, D.c + s • w ∈ R := by
    intro s hs
    have e : D.c + s • w = (1 - s / r) • D.c + (s / r) • p' := by
      have hp'e : p' = D.c + r • w := by rw [← h]; abel
      rw [hp'e, smul_add, smul_smul, div_mul_cancel₀ _ hr.ne', sub_smul, one_smul]; abel
    rw [e]
    have h0 : 0 ≤ s / r := div_nonneg (by linarith [hs.1]) hr.le
    have h1 : s / r ≤ 1 := (div_le_one hr).2 hs.2
    exact D.convex D.c_mem hp' (by linarith) h0 (by ring)
  have hline : ∀ s, HasDerivAt (fun s : ℝ => D.c + s • w) w s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const w).const_add D.c
  refine no_two_zeros (g := fun s => D.σ * f (D.c + s • w))
    (g' := fun s => D.σ * fderiv ℝ f (D.c + s • w) w) hr1 (fun s _ =>
      (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s (hline s)).const_mul _)
    ?_ ?_ ?_
  · intro s hs h0
    have hσ : D.σ ≠ 0 := by
      intro h; have := D.radial p hp hp0; rw [h, zero_mul] at this; exact lt_irrefl _ this
    have h0' : f (D.c + s • w) = 0 := (mul_eq_zero.1 h0).resolve_left hσ
    have := D.radial _ (hmem s hs) h0'
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at this
    have hs0 : 0 < s := by linarith [hs.1]
    have e : D.σ * (s * fderiv ℝ f (D.c + s • w) w) = s * (D.σ * fderiv ℝ f (D.c + s • w) w) := by
      ring
    rw [e] at this
    exact (mul_pos_iff_of_pos_left hs0).1 this
  · have : D.c + (1 : ℝ) • w = p := by simp [w]
    change D.σ * f (D.c + (1 : ℝ) • w) = 0
    rw [this, hp0, mul_zero]
  · have : D.c + r • w = p' := by rw [← h]; abel
    change D.σ * f (D.c + r • w) = 0
    rw [this, hp0', mul_zero]

/-- The solution through a point of the oval turns around the centre through every angle. -/
theorem OvalData.angle (D : OvalData X f K R) (hX : ContDiff ℝ 1 X) (hf : ContDiff ℝ 1 f)
    {γ : ℝ → ℝ × ℝ} (hγ : IsSolution X γ) (hin : ∀ t, γ t ∈ R ∧ f (γ t) = 0) :
    (∃ T, 0 < T ∧ γ T = γ 0) ∧ ∀ p ∈ R, f p = 0 → ∃ t, γ t = p := by
  let z : ℝ → ℂ := fun t => ⟨(γ t).1 - D.c.1, (γ t).2 - D.c.2⟩
  let z' : ℝ → ℂ := fun t => ⟨(X (γ t)).1, (X (γ t)).2⟩
  have hγc := hγ.continuous
  have hXc : Continuous fun t => X (γ t) := hX.continuous.comp hγc
  have ez : z = fun t => (((γ t).1 - D.c.1 : ℝ) : ℂ) + (((γ t).2 - D.c.2 : ℝ) : ℂ) * Complex.I := by
    funext t; apply Complex.ext <;> simp [z]
  have ez' : z' = fun t => (((X (γ t)).1 : ℝ) : ℂ) + (((X (γ t)).2 : ℝ) : ℂ) * Complex.I := by
    funext t; apply Complex.ext <;> simp [z']
  have hzc : Continuous z := by rw [ez]; fun_prop
  have hzc' : Continuous z' := by rw [ez']; fun_prop
  have hz : ∀ t, HasDerivAt z (z' t) t := by
    intro t
    have g1 : HasDerivAt (fun t => (γ t).1) (X (γ t)).1 t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
    have g2 : HasDerivAt (fun t => (γ t).2) (X (γ t)).2 t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
    have h1 := (g1.sub_const D.c.1).ofReal_comp
    have h2 := ((g2.sub_const D.c.2).ofReal_comp).mul_const Complex.I
    rw [ez, ez']; exact h1.add h2
  have hne : ∀ t, z t ≠ 0 := by
    intro t h0
    have h := D.turn _ (hin t).1 (hin t).2
    have h1 : (γ t).1 - D.c.1 = 0 := congrArg Complex.re h0
    have h2 : (γ t).2 - D.c.2 = 0 := congrArg Complex.im h0
    rw [h1, h2] at h; simp at h
  let k : ℝ → ℂ := fun t => z' t / z t
  have hk : Continuous k := hzc'.div hzc hne
  let L : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, k s
  have hzL : ∀ t, z t = z 0 * Complex.exp (L t) := complex_linear hk (fun t => by
    have := hz t; rwa [show k t * z t = z' t from div_mul_cancel₀ _ (hne t)])
  have hL : ∀ t, HasDerivAt L (k t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt
  let θ : ℝ → ℝ := fun t => (L t).im
  have hθ : ∀ t, HasDerivAt θ ((k t).im) t := fun t =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hL t)
  have hθ0 : θ 0 = 0 := by simp [θ, L]
  -- the angular speed is bounded below on the compact oval
  let Γ : Set (ℝ × ℝ) := R ∩ f ⁻¹' {0}
  have hΓ : IsCompact Γ := D.compact.inter_right (isClosed_singleton.preimage hf.continuous)
  let ω : ℝ × ℝ → ℝ := fun p => ((p.1 - D.c.1) * (X p).2 - (p.2 - D.c.2) * (X p).1) /
    ((p.1 - D.c.1) ^ 2 + (p.2 - D.c.2) ^ 2)
  have hden : ∀ p ∈ Γ, 0 < (p.1 - D.c.1) ^ 2 + (p.2 - D.c.2) ^ 2 := by
    intro p hp
    rcases (add_nonneg (sq_nonneg (p.1 - D.c.1)) (sq_nonneg (p.2 - D.c.2))).eq_or_lt with h | h
    · exfalso
      have h1 : p.1 - D.c.1 = 0 := by nlinarith [sq_nonneg (p.1 - D.c.1), sq_nonneg (p.2 - D.c.2)]
      have h2 : p.2 - D.c.2 = 0 := by nlinarith [sq_nonneg (p.1 - D.c.1), sq_nonneg (p.2 - D.c.2)]
      have := D.turn p hp.1 hp.2
      rw [h1, h2] at this; simp at this
    · exact h
  have hω : ContinuousOn ω Γ := by
    have hXc' := hX.continuous
    refine ContinuousOn.div ?_ ?_ (fun p hp => (hden p hp).ne') <;> fun_prop
  obtain ⟨p₀, hp₀, hmin⟩ := hΓ.exists_isMinOn ⟨γ 0, (hin 0).1, (hin 0).2⟩ hω
  have hδ : 0 < ω p₀ := div_pos (D.turn p₀ hp₀.1 hp₀.2) (hden p₀ hp₀)
  have hkω : ∀ t, (k t).im = ω (γ t) := by
    intro t
    simp only [k, ω, z, z', Complex.div_im, Complex.normSq_mk]
    ring
  have hspeed : ∀ t, ω p₀ ≤ (k t).im := fun t => by
    rw [hkω]; exact hmin ⟨(hin t).1, (hin t).2⟩
  have hmono : Monotone fun t => θ t - ω p₀ * t := by
    refine monotone_of_deriv_nonneg (fun t => ?_) (fun t => ?_)
    · exact ((hθ t).sub ((hasDerivAt_id t).const_mul (ω p₀))).differentiableAt
    · have := ((hθ t).sub ((hasDerivAt_id t).const_mul (ω p₀))).deriv
      have e : deriv (fun t => θ t - ω p₀ * t) t = (k t).im - ω p₀ * 1 := this
      rw [e]; linarith [hspeed t]
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  have hsurj : ∀ a, ∃ t, θ t = a := by
    intro a
    have hpos : ∀ t, 0 ≤ t → ω p₀ * t ≤ θ t := fun t ht => by
      have := hmono ht; simp only [hθ0, mul_zero, sub_zero] at this; linarith
    have hneg : ∀ t, t ≤ 0 → θ t ≤ ω p₀ * t := fun t ht => by
      have := hmono ht; simp only [hθ0, mul_zero, sub_zero] at this; linarith
    have hb : 0 ≤ |a| / ω p₀ := div_nonneg (abs_nonneg a) hδ.le
    have h1 := hneg (-(|a| / ω p₀)) (by linarith)
    have h2 := hpos (|a| / ω p₀) hb
    rw [mul_neg, mul_div_cancel₀ _ hδ.ne'] at h1
    rw [mul_div_cancel₀ _ hδ.ne'] at h2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : -(|a| / ω p₀) ≤ |a| / ω p₀)
      hθc.continuousOn ⟨h1.trans (neg_abs_le a), (le_abs_self a).trans h2⟩
    exact ⟨t, ht⟩
  -- a point of the oval at angle `θ t` is `γ t`
  have hhit : ∀ p ∈ R, f p = 0 → ∀ (t : ℝ) (ρ : ℝ), 0 < ρ →
      (⟨p.1 - D.c.1, p.2 - D.c.2⟩ : ℂ) = (ρ : ℂ) * z t → p = γ t := by
    intro p hp hp0 t ρ hρ he
    refine D.ray hf (hin t).1 (hin t).2 hp hp0 hρ ?_
    have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.im he
    simp only [z, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1 h2
    exact Prod.ext h1 h2
  constructor
  · obtain ⟨T, hT⟩ := hsurj (2 * Real.pi)
    have hT0 : 0 < T := by
      by_contra h
      push Not at h
      have := hmono h
      simp only [hθ0, mul_zero, sub_zero, hT] at this
      nlinarith [Real.pi_pos]
    refine ⟨T, hT0, ?_⟩
    refine (hhit (γ 0) (hin 0).1 (hin 0).2 T (Real.exp (-(L T).re)) (Real.exp_pos _) ?_).symm
    change z 0 = _
    have hLT : L T = ((L T).re : ℂ) + 2 * Real.pi * Complex.I := by
      apply Complex.ext
      · simp
      · have : (L T).im = 2 * Real.pi := hT
        simp [this]
    have e : Complex.exp (L T) = Complex.exp ((L T).re : ℂ) := by
      conv_lhs => rw [hLT]
      exact Complex.exp_periodic _
    rw [hzL T, e, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [mul_left_comm, ← Complex.exp_add]; simp
  · intro p hp hp0
    let y : ℂ := ⟨p.1 - D.c.1, p.2 - D.c.2⟩
    have hy : y ≠ 0 := by
      intro h0
      have h1 : p.1 - D.c.1 = 0 := congrArg Complex.re h0
      have h2 : p.2 - D.c.2 = 0 := congrArg Complex.im h0
      have := D.turn p hp hp0
      rw [h1, h2] at this; simp at this
    let ℓ : ℂ := Complex.log (y / z 0)
    have hℓ : Complex.exp ℓ = y / z 0 := Complex.exp_log (div_ne_zero hy (hne 0))
    obtain ⟨t, ht⟩ := hsurj ℓ.im
    refine ⟨t, (hhit p hp hp0 t (Real.exp (ℓ.re - (L t).re)) (Real.exp_pos _) ?_).symm⟩
    change y = _
    have e : ((ℓ.re - (L t).re : ℝ) : ℂ) + L t = ℓ := by
      apply Complex.ext
      · simp
      · have : (L t).im = ℓ.im := ht
        simp [this]
    rw [hzL t, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add, e, hℓ,
      mul_div_cancel₀ _ (hne 0)]

/-- The oval is a limit cycle, and the cofactor has a positive integral over every period. -/
theorem OvalData.limitCycle (D : OvalData X f K R) (hX : ContDiff ℝ 1 X) (hf : ContDiff ℝ 1 f)
    (hK : Continuous K) (hfX : ∀ p, fderiv ℝ f p (X p) = K p * f p) :
    IsLimitCycle X (R ∩ f ⁻¹' {0}) := by
  obtain ⟨p, hpR, hp0⟩ := D.nonempty
  obtain ⟨γ, hγ0, hγ, hin⟩ := exists_solution_on hX hf hK hfX D.compact D.inside hpR hp0
  obtain ⟨⟨T, hT, hγT⟩, hall⟩ := D.angle hX hf hγ hin
  have hrange : range γ = R ∩ f ⁻¹' {0} := by
    ext q; constructor
    · rintro ⟨t, rfl⟩; exact ⟨(hin t).1, (hin t).2⟩
    · rintro ⟨h1, h2⟩; exact hall q h1 h2
  refine ⟨⟨γ, T, hγ, hT, fun t => ?_, ?_, hrange⟩, ?_⟩
  · simpa using solution_translate hX hγ hγ (a := T) (b := 0) hγT t
  · by_contra hcon
    push Not at hcon
    have h0 : HasDerivAt γ 0 0 :=
      (hasDerivAt_const (0 : ℝ) (γ 0)).congr_of_eventuallyEq (.of_forall hcon)
    have h1 := (hγ 0).unique h0
    have := D.turn _ (hin 0).1 (hin 0).2
    rw [h1] at this; simp at this
  · let G : ℝ × ℝ → ℝ := fun p => K p + fderiv ℝ D.W p (X p)
    have hG : Continuous G :=
      hK.add ((D.smoothW.continuous_fderiv one_ne_zero).clm_apply hX.continuous)
    refine ⟨interior R ∩ G ⁻¹' Ioi 0, isOpen_interior.inter (isOpen_Ioi.preimage hG),
      fun q hq => ⟨D.inside q hq.1 hq.2, D.positive q hq.1 hq.2⟩, ?_⟩
    rintro Γ' ⟨η, S, hη, hS, hηS, -, rfl⟩ hU
    have hUt : ∀ t, η t ∈ interior R ∧ 0 < G (η t) := fun t => hU (mem_range_self t)
    have hfη : ∀ t, HasDerivAt (fun t => f (η t)) (K (η t) * f (η t)) t := fun t => by
      have := ((hf.differentiable one_ne_zero) (η t)).hasFDerivAt.comp_hasDerivAt t (hη t)
      rw [hfX] at this; exact this
    have hlin := real_linear (hK.comp hη.continuous) hfη
    by_cases h0 : f (η 0) = 0
    · obtain ⟨a, ha⟩ := hall (η 0) (interior_subset (hUt 0).1) h0
      have htr := solution_translate hX hγ hη (a := a) (b := 0) ha
      rw [← hrange]
      ext q; constructor
      · rintro ⟨t, rfl⟩; exact ⟨t + a, by simpa using htr t⟩
      · rintro ⟨t, rfl⟩; exact ⟨t - a, by simpa using (htr (t - a)).symm⟩
    · exfalso
      have hWη : ∀ t, HasDerivAt (fun t => D.W (η t)) (fderiv ℝ D.W (η t) (X (η t))) t := fun t =>
        ((D.smoothW.differentiable one_ne_zero) (η t)).hasFDerivAt.comp_hasDerivAt t (hη t)
      have hne : ∀ t, f (η t) ≠ 0 := fun t => by
        rw [hlin t]; exact mul_ne_zero h0 (Real.exp_pos _).ne'
      let Φ : ℝ → ℝ := fun t => f (η t) ^ 2 * Real.exp (2 * D.W (η t))
      have hΦ : ∀ t, HasDerivAt Φ (2 * G (η t) * Φ t) t := fun t => by
        have := ((hfη t).pow 2).mul (((hWη t).const_mul 2).exp)
        refine this.congr_deriv ?_
        simp only [G, Φ, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]; ring
      have hmono : StrictMono Φ := strictMono_of_deriv_pos fun t => by
        rw [(hΦ t).deriv]
        have : 0 < Φ t := mul_pos (by have := hne t; positivity) (Real.exp_pos _)
        have := (hUt t).2
        positivity
      have h1 := hmono hS
      have h2 : Φ S = Φ 0 := by
        have := hηS 0; rw [zero_add] at this; simp only [Φ, this]
      rw [h2] at h1
      exact lt_irrefl _ h1

/-- Along a periodic solution on the oval the cofactor has a positive integral over a period. -/
theorem OvalData.integral_pos (D : OvalData X f K R) (hX : ContDiff ℝ 1 X) (hK : Continuous K)
    {γ : ℝ → ℝ × ℝ} (hγ : IsSolution X γ) (hin : ∀ t, γ t ∈ R ∧ f (γ t) = 0) {T : ℝ} (hT : 0 < T)
    (hγT : γ T = γ 0) : 0 < ∫ t in (0 : ℝ)..T, K (γ t) := by
  have hγc := hγ.continuous
  have hWc : Continuous fun t => fderiv ℝ D.W (γ t) (X (γ t)) :=
    ((D.smoothW.continuous_fderiv one_ne_zero).comp hγc).clm_apply (hX.continuous.comp hγc)
  have hKc : Continuous fun t => K (γ t) := hK.comp hγc
  have hW : ∫ t in (0 : ℝ)..T, fderiv ℝ D.W (γ t) (X (γ t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => D.W (γ t)) (fun t _ =>
      ((D.smoothW.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t))
      (hWc.intervalIntegrable _ _), hγT, sub_self]
  have h := intervalIntegral.intervalIntegral_pos_of_pos
    ((hKc.add hWc).intervalIntegrable 0 T) (fun t => D.positive _ (hin t).1 (hin t).2) hT
  simp only [Pi.add_apply] at h
  rw [intervalIntegral.integral_add (hKc.intervalIntegrable _ _) (hWc.intervalIntegrable _ _),
    hW, add_zero] at h
  exact h

end AlgebraicLimitCycles
