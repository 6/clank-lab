import MachBound.Smooth

/-! # A maximum on the shock gives the data of `ShockMax`

The curvature of the shock isn't used: the jump condition for the mass flux is written as the
vanishing of one scalar function `jumpF` on the shock, and is differentiated along it. -/

open Set Filter Topology Complex WedgeShock

namespace MachBound

/-- `φ₁ - φ₁(P₃)`. -/
noncomputable def phi1 (u : ℝ) (x : ℂ) : ℝ := u * x.re - ‖x‖ ^ 2 / 2

/-- `Dφ₁ = (u,0) - x`. -/
noncomputable def up (u : ℝ) (x : ℂ) : ℂ := (u : ℂ) - x

/-- `(ρ Dg - Dφ₁) · (Dφ₁ - Dg)`: it vanishes on the shock, where `Dφ₁ - Dg` is normal. -/
noncomputable def jumpF (γ u : ℝ) (g : ℂ → ℝ) (x : ℂ) : ℝ :=
  (cs γ u g x ^ (1 / (γ - 1)) * (grad g x).re - (up u x).re) * ((up u x).re - (grad g x).re) +
    (cs γ u g x ^ (1 / (γ - 1)) * (grad g x).im - (up u x).im) * ((up u x).im - (grad g x).im)

variable {γ u m₀ ε R : ℝ} {g : ℂ → ℝ} {x₀ e₁ e₂ v : ℂ}

theorem D1_eq_ip (g : ℂ → ℝ) (v x : ℂ) : D1 g v x = ip (grad g x) v := by
  rw [D1, clm_expand]; simp only [smul_eq_mul, ip, grad]; ring

theorem Frame.dot_eq (hf : Frame e₁ e₂) (a b : ℂ) :
    a.re * b.re + a.im * b.im = ip a e₁ * ip b e₁ + ip a e₂ * ip b e₂ := by
  simp only [ip, hf.re₂, hf.im₂]
  linear_combination -(a.re * b.re + a.im * b.im) * hf.unit

theorem Frame.jumpF_eq (hf : Frame e₁ e₂) (x : ℂ) : jumpF γ u g x =
    (cs γ u g x ^ (1 / (γ - 1)) * D1 g e₁ x - ip (up u x) e₁) * (ip (up u x) e₁ - D1 g e₁ x) +
    (cs γ u g x ^ (1 / (γ - 1)) * D1 g e₂ x - ip (up u x) e₂) * (ip (up u x) e₂ - D1 g e₂ x) := by
  have := hf.dot_eq (cs γ u g x ^ (1 / (γ - 1)) • grad g x - up u x) (up u x - grad g x)
  simp only [sub_re, sub_im, smul_re, smul_im, smul_eq_mul] at this
  rw [jumpF, this]
  simp only [D1_eq_ip, ip, sub_re, sub_im, smul_re, smul_im, smul_eq_mul]
  ring

theorem hasFDerivAt_phi1 (u : ℝ) (x : ℂ) : ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (phi1 u) L x ∧
    ∀ v, L v = ip (up u x) v := by
  have h1 : phi1 u = fun x : ℂ => u * reCLM x - 2⁻¹ * (reCLM x ^ 2 + imCLM x ^ 2) := by
    funext x; simp only [phi1, reCLM_apply, imCLM_apply]; rw [Complex.sq_norm, normSq_apply]; ring
  have hr : HasFDerivAt (fun y : ℂ => reCLM y) reCLM x := reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun y : ℂ => imCLM y) imCLM x := imCLM.hasFDerivAt
  have h2 := (hr.const_mul u).sub (((hr.pow 2).add (hi.pow 2)).const_mul (2 : ℝ)⁻¹)
  refine ⟨_, by rw [h1]; exact h2, fun v => ?_⟩
  simp [ip, up]; ring

theorem zero_along_curve {E : ℂ → ℝ} {E' : ℂ →L[ℝ] ℝ} {c : ℝ → ℂ} {t₀ l : ℝ}
    (hE : HasFDerivAt E E' (c t₀)) (hc : HasDerivAt c (l • v) t₀) (hl : l ≠ 0)
    (h : IsLocalMax (E ∘ c) t₀) : E' v = 0 := by
  have := h.hasDerivAt_eq_zero (hE.comp_hasDerivAt t₀ hc)
  rw [map_smul, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left hl

theorem nonpos_along {E : ℂ → ℝ} {E' : ℂ →L[ℝ] ℝ} (hE : HasFDerivAt E E' x₀)
    (h : ∀ᶠ s : ℝ in 𝓝[>] 0, E (x₀ + s * v) ≤ E x₀) : E' v ≤ 0 := by
  have h0 : HasFDerivAt E E' (x₀ + ((0 : ℝ) : ℂ) * v) := by rwa [line_zero]
  have h1 := (h0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x₀ v 0)).tendsto_slope
  have h2 := h1.mono_left (nhdsWithin_mono (0 : ℝ) fun s (hs : s ∈ Ioi (0 : ℝ)) => ne_of_gt hs)
  refine le_of_tendsto h2 ?_
  filter_upwards [h, self_mem_nhdsWithin] with s hs hs0
  have hs0' : (0 : ℝ) < s := hs0
  rw [slope_def_field, sub_zero]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hs0'.le
  simp only [Function.comp_apply, line_zero]
  linarith

theorem fderiv_Phi (hf : Frame e₁ e₂) (h : ContDiffAt ℝ 2 g x₀) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (Phi γ u m₀ ε R g) L x₀ ∧ ∀ v : ℂ, v.re ^ 2 + v.im ^ 2 = 1 →
      L v = (2 + (γ - 1) * bet m₀ ε R x₀) * (D1 g e₁ x₀ * D2 g v e₁ x₀ + D1 g e₂ x₀ * D2 g v e₂ x₀) +
        (γ - 1) * bet m₀ ε R x₀ * D1 g v x₀ - 2 * (ε / R ^ 2) * ip x₀ v * cs γ u g x₀ := by
  have hd : DifferentiableAt ℝ (Phi γ u m₀ ε R g) x₀ := by
    have e : Phi γ u m₀ ε R g = fun x => (1 + (γ - 1) / 2 * (m₀ - ε + ε / R ^ 2 *
        (reCLM x ^ 2 + imCLM x ^ 2))) * (D1 g e₁ x ^ 2 + D1 g e₂ x ^ 2) -
        (m₀ - ε + ε / R ^ 2 * (reCLM x ^ 2 + imCLM x ^ 2)) *
          (1 + (γ - 1) / 2 * u ^ 2 - (γ - 1) * g x) := by
      funext x; rw [hf.Phi_eq]; rfl
    rw [e]
    have a1 : DifferentiableAt ℝ (D1 g e₁) x₀ := (hasFDerivAt_D1 h e₁).differentiableAt
    have a2 : DifferentiableAt ℝ (D1 g e₂) x₀ := (hasFDerivAt_D1 h e₂).differentiableAt
    have a0 : DifferentiableAt ℝ g x₀ := h.differentiableAt (by norm_num)
    fun_prop
  refine ⟨_, hd.hasFDerivAt, fun v hv => ?_⟩
  have h0 : HasFDerivAt (Phi γ u m₀ ε R g) (fderiv ℝ (Phi γ u m₀ ε R g) x₀)
    (x₀ + ((0 : ℝ) : ℂ) * v) := by rw [line_zero]; exact hd.hasFDerivAt
  have h1 := h0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x₀ v 0)
  have h2 := line_Phi (γ := γ) (u := u) (m₀ := m₀) (ε := ε) (R := R) (s := 0) hf hv
    (by rw [line_zero]; exact h)
  rw [h1.unique h2, hf.cs_eq]
  simp only [dPhi, line_zero]
  ring

/-- The differentiated mass flux condition. -/
theorem jump_deriv (hf : Frame e₁ e₂) (hγ : 1 < γ) (h : ContDiffAt ℝ 2 g x₀)
    (hc : 0 < cs γ u g x₀) (htr : D1 g e₂ x₀ = ip (up u x₀) e₂)
    (hfl : cs γ u g x₀ ^ (1 / (γ - 1)) * D1 g e₁ x₀ = ip (up u x₀) e₁) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (jumpF γ u g) L x₀ ∧
      L e₂ * cs γ u g x₀ = (cs γ u g x₀ ^ (1 / (γ - 1)) - 1) *
        (cs γ u g x₀ ^ (1 / (γ - 1)) * D1 g e₁ x₀ * (cs γ u g x₀ - D1 g e₁ x₀ ^ 2) *
            D2 g e₂ e₁ x₀ -
          D1 g e₂ x₀ * (cs γ u g x₀ ^ (1 / (γ - 1)) * D1 g e₁ x₀ ^ 2 + cs γ u g x₀) *
            (D2 g e₂ e₂ x₀ + 1)) := by
  have hγ' : γ - 1 ≠ 0 := by linarith
  have hd : DifferentiableAt ℝ (jumpF γ u g) x₀ := by
    have a1 : DifferentiableAt ℝ (D1 g e₁) x₀ := (hasFDerivAt_D1 h e₁).differentiableAt
    have a2 : DifferentiableAt ℝ (D1 g e₂) x₀ := (hasFDerivAt_D1 h e₂).differentiableAt
    have a3 : DifferentiableAt ℝ (cs γ u g) x₀ :=
      (contDiffAt_soundSq h).differentiableAt (by norm_num)
    have a4 : DifferentiableAt ℝ (fun x => cs γ u g x ^ (1 / (γ - 1))) x₀ :=
      a3.rpow_const (Or.inl hc.ne')
    have a5 : ∀ v, DifferentiableAt ℝ (fun x => ip (up u x) v) x₀ := by
      intro v
      have e : (fun x => ip (up u x) v) = fun x => (u - reCLM x) * v.re + (0 - imCLM x) * v.im := by
        funext x; simp [ip, up]
      rw [e]; fun_prop
    have a6 := a5 e₁
    have a7 := a5 e₂
    have e : jumpF γ u g = fun x => _ := funext fun x => hf.jumpF_eq x
    rw [e]
    fun_prop
  refine ⟨_, hd.hasFDerivAt, ?_⟩
  have u2 : e₂.re ^ 2 + e₂.im ^ 2 = 1 := by rw [hf.re₂, hf.im₂]; linarith [hf.unit]
  have u12 : e₂.re * e₁.re + e₂.im * e₁.im = 0 := by rw [hf.re₂, hf.im₂]; ring
  have h0 : HasFDerivAt (jumpF γ u g) (fderiv ℝ (jumpF γ u g) x₀) (x₀ + ((0 : ℝ) : ℂ) * e₂) := by
    rw [line_zero]; exact hd.hasFDerivAt
  have h1 := h0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x₀ e₂ 0)
  have h2' : ContDiffAt ℝ 2 g (x₀ + ((0 : ℝ) : ℂ) * e₂) := by rwa [line_zero]
  have d1 := line_D1 h2' e₁
  have d2 := line_D1 h2' e₂
  have dg := line_g (h2'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have dc : HasDerivAt (fun s : ℝ => cs γ u g (x₀ + s * e₂))
      (-(γ - 1) * (D1 g e₁ x₀ * D2 g e₂ e₁ x₀ + D1 g e₂ x₀ * (D2 g e₂ e₂ x₀ + 1))) 0 := by
    simp only [hf.cs_eq]
    refine ((((d1.pow 2).add (d2.pow 2)).const_mul ((γ - 1) / 2)).const_sub
      (1 + (γ - 1) / 2 * u ^ 2) |>.sub (dg.const_mul (γ - 1))).congr_deriv ?_
    simp only [line_zero]; push_cast; ring
  have dr : HasDerivAt (fun s : ℝ => cs γ u g (x₀ + s * e₂) ^ (1 / (γ - 1)))
      (-(cs γ u g x₀ ^ (1 / (γ - 1)) / cs γ u g x₀) *
        (D1 g e₁ x₀ * D2 g e₂ e₁ x₀ + D1 g e₂ x₀ * (D2 g e₂ e₂ x₀ + 1))) 0 := by
    refine (dc.rpow_const (p := 1 / (γ - 1)) (Or.inl (by rw [line_zero]; exact hc.ne'))).congr_deriv ?_
    rw [line_zero, Real.rpow_sub_one hc.ne']
    field_simp
  have dv : ∀ w : ℂ, HasDerivAt (fun s : ℝ => ip (up u (x₀ + s * e₂)) w)
      (-(e₂.re * w.re + e₂.im * w.im)) 0 := by
    intro w
    have e : (fun s : ℝ => ip (up u (x₀ + s * e₂)) w) = fun s : ℝ =>
        ip (up u x₀) w + s * -(e₂.re * w.re + e₂.im * w.im) := by
      funext s; simp [ip, up]; ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-(e₂.re * w.re + e₂.im * w.im))).const_add
      (ip (up u x₀) w)
  have dv1 := dv e₁
  have dv2 := dv e₂
  rw [u12] at dv1
  rw [← sq, ← sq, u2] at dv2
  have h3 := (((dr.mul d1).sub dv1).mul (dv1.sub d1)).add (((dr.mul d2).sub dv2).mul (dv2.sub d2))
  have h4 : HasDerivAt (fun s : ℝ => jumpF γ u g (x₀ + s * e₂)) _ 0 :=
    h3.congr_of_eventuallyEq (Eventually.of_forall fun s => hf.jumpF_eq _)
  rw [h1.unique h4]
  simp only [Pi.sub_apply, Pi.mul_apply, line_zero, ← htr, ← hfl]
  field_simp
  ring

/-- **A maximum of `M² + b` on the shock** gives the data that `no_shock_max` excludes. `e₁` is the
inward normal, `e₂` the tangent; `c` parametrises the shock, `w` points into the flow region. -/
theorem shock_point {Cm η l α μ t₀ : ℝ} {c : ℝ → ℂ} {w : ℂ} (hγ : 1 < γ) (hf : Frame e₁ e₂)
    (h : ContDiffAt ℝ 2 g x₀) (heq : eqn γ u g x₀ = 0)
    (hR : 0 < R) (hε : 0 < ε) (hx : ‖x₀‖ ≤ R) (hCm1 : 1 ≤ Cm)
    (hc0 : c t₀ = x₀) (hc : HasDerivAt c (l • e₂) t₀) (hl : l ≠ 0)
    (htr : ∀ᶠ t in 𝓝 t₀, g (c t) = phi1 u (c t))
    (hfl : ∀ᶠ t in 𝓝 t₀, jumpF γ u g (c t) = 0)
    (hfl0 : cs γ u g x₀ ^ (1 / (γ - 1)) * D1 g e₁ x₀ = ip (up u x₀) e₁)
    (hΦ0 : Phi γ u m₀ ε R g x₀ = 0) (hΦ : ∀ᶠ t in 𝓝 t₀, Phi γ u m₀ ε R g (c t) ≤ 0)
    (hw : w = α • e₁ + μ • e₂) (hα : 0 < α)
    (hin : ∀ᶠ s : ℝ in 𝓝[>] 0, Phi γ u m₀ ε R g (x₀ + s * w) ≤ 0 ∧
      g (x₀ + s * w) ≤ phi1 u (x₀ + s * w))
    (hup : 1 + η ≤ ‖up u x₀‖ ^ 2) (hη : 0 < η)
    (hcl : 0 < cs γ u g x₀) (hCm : cs γ u g x₀ ≤ Cm)
    (hβ1 : bet m₀ ε R x₀ ≤ 1) (hβ2 : 1 - ε ≤ bet m₀ ε R x₀) :
    ShockMax (γ - 1) η Cm (ε * (1 + 2 / R + 2 / R ^ 2) * Cm) (D1 g e₁ x₀) (D1 g e₂ x₀)
      (ip (up u x₀) e₁) (cs γ u g x₀) (cs γ u g x₀ ^ (1 / (γ - 1))) (bet m₀ ε R x₀)
      (2 * (ε / R ^ 2) * ip x₀ e₂ * cs γ u g x₀) (2 * (ε / R ^ 2) * ip x₀ e₁ * cs γ u g x₀)
      (D2 g e₂ e₁ x₀) (D2 g e₂ e₂ x₀ + 1) (D2 g e₁ e₁ x₀ + 1) := by
  subst hc0
  set x₀ := c t₀ with hx₀
  have ha : 0 < γ - 1 := by linarith
  have u1 := hf.unit
  have u2 : e₂.re ^ 2 + e₂.im ^ 2 = 1 := by rw [hf.re₂, hf.im₂]; linarith
  -- continuity of the potential, differentiated
  obtain ⟨L1, hL1, hL1v⟩ := hasFDerivAt_phi1 u x₀
  have hg1 : HasFDerivAt g (fderiv ℝ g x₀) x₀ := (h.differentiableAt (by norm_num)).hasFDerivAt
  have htr0 : g x₀ = phi1 u x₀ := htr.self_of_nhds
  have t2 : D1 g e₂ x₀ = ip (up u x₀) e₂ := by
    have := zero_along_curve (E := fun x => g x - phi1 u x) (hg1.sub hL1) hc hl (by
      filter_upwards [htr] with t ht
      simp only [Function.comp_apply]
      rw [ht, ← hx₀, htr0]; simp)
    rw [_root_.sub_apply, hL1v] at this
    rw [D1]; linarith
  have t1 : D1 g e₁ x₀ ≤ ip (up u x₀) e₁ := by
    have := nonpos_along (E := fun x => g x - phi1 u x) (v := w) (hg1.sub hL1) (by
      filter_upwards [hin] with s hs
      rw [htr0]; linarith [hs.2])
    rw [hw, map_add, map_smul, map_smul] at this
    simp only [_root_.sub_apply, hL1v, smul_eq_mul] at this
    rw [← t2] at this
    simp only [D1] at this ⊢
    have h' : α * (fderiv ℝ g x₀ e₁ - ip (up u x₀) e₁) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right h' hα
    linarith
  -- the perturbed Mach number
  obtain ⟨LP, hLP, hLPv⟩ := fderiv_Phi (γ := γ) (u := u) (m₀ := m₀) (ε := ε) (R := R) hf h
  have p2 := zero_along_curve hLP hc hl (by
    filter_upwards [hΦ] with t ht
    simp only [Function.comp_apply]
    rw [← hx₀, hΦ0]; exact ht)
  have p1 : LP e₁ ≤ 0 := by
    have := nonpos_along (v := w) hLP (by
      filter_upwards [hin] with s hs
      rw [hΦ0]; exact hs.1)
    rw [hw, map_add, map_smul, map_smul, p2] at this
    simp only [smul_eq_mul, mul_zero, add_zero] at this
    exact nonpos_of_mul_nonpos_right this hα
  rw [hLPv _ u2] at p2
  rw [hLPv _ u1] at p1
  -- mass flux, differentiated
  obtain ⟨LJ, hLJ, hLJv⟩ := jump_deriv hf hγ h hcl t2 hfl0
  have hJ0 : jumpF γ u g x₀ = 0 := hfl.self_of_nhds
  have j2 := zero_along_curve hLJ hc hl (by
    filter_upwards [hfl] with t ht
    simp only [Function.comp_apply]
    rw [ht, ← hx₀, hJ0])
  rw [j2, zero_mul] at hLJv
  -- the state
  have hsum := hf.sq_sum g x₀
  rw [← norm_grad_sq] at hsum
  have hmach : D1 g e₁ x₀ ^ 2 + D1 g e₂ x₀ ^ 2 = bet m₀ ε R x₀ * cs γ u g x₀ := by
    rw [Phi] at hΦ0; linarith
  have hV : ip (up u x₀) e₁ ^ 2 + ip (up u x₀) e₂ ^ 2 = ‖up u x₀‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hf.dot_eq (up u x₀) (up u x₀)]; ring
  have hB : cs γ u g x₀ = 1 + (γ - 1) / 2 * (ip (up u x₀) e₁ ^ 2 - D1 g e₁ x₀ ^ 2) := by
    have e1 : ‖up u x₀‖ ^ 2 = u ^ 2 - 2 * phi1 u x₀ := by
      rw [phi1, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
      simp [up]; ring
    have e2 := hf.cs_eq γ u g x₀
    rw [htr0] at e2
    rw [← t2] at hV
    linear_combination e2 - (γ - 1) / 2 * hV - (γ - 1) / 2 * e1
  have hr1 : 1 < cs γ u g x₀ ^ (1 / (γ - 1)) := by
    refine Real.one_lt_rpow (one_lt_of_supersonic ha hB (t := D1 g e₂ x₀) ?_ ?_) (by positivity)
    · rw [t2]; linarith
    · rw [hmach]; nlinarith
  have hbd : ∀ v : ℂ, v.re ^ 2 + v.im ^ 2 = 1 → |2 * (ε / R ^ 2) * ip x₀ v * cs γ u g x₀| ≤
      ε * (1 + 2 / R + 2 / R ^ 2) * Cm := by
    intro v hv
    rw [abs_mul, abs_of_pos hcl]
    exact mul_le_mul (bump_grad_le hR hε hx hv) hCm hcl.le (by positivity)
  have hge : ε ≤ ε * (1 + 2 / R + 2 / R ^ 2) * Cm := by
    have k1 : 0 < 2 / R := by positivity
    have k2 : 0 < 2 / R ^ 2 := by positivity
    rw [mul_assoc]
    exact le_mul_of_one_le_right hε.le (one_le_mul_of_one_le_of_one_le (by linarith) hCm1)
  have hE := heq
  rw [← hf.eqF_eq h, eqF] at hE
  have hsym : D2 g e₁ e₂ x₀ = D2 g e₂ e₁ x₀ := D2_symm h _ _
  rw [hsym] at p1 hE
  have hcs := hf.cs_eq γ u g x₀
  rw [← hcs] at hE
  refine
    { β_near := by rw [abs_le]; constructor <;> linarith
      e_small := hbd e₂ u2
      e'_small := hbd e₁ u1
      mach := hmach
      bernoulli := hB
      dens := rfl
      flux := hfl0
      order := t1
      up := by rw [t2, hV]; exact hup
      c2_le := hCm
      β_le := hβ1
      c2_pos := hcl
      jump := ?_
      eqn := by linear_combination hE
      tang := by linear_combination p2
      inward := by linear_combination p1 }
  have := (mul_eq_zero.1 hLJv.symm).resolve_left (by linarith)
  linear_combination this

end MachBound
