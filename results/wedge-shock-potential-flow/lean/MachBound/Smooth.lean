import MachBound.Calculus

/-! # A maximum inside the flow or on a straight wall gives the data of `SmoothMax` -/

open Set Filter Topology Complex WedgeShock

namespace MachBound

/-- `β = m₀ - ε (1 - |x|²/R²)`. -/
noncomputable def bet (m₀ ε R : ℝ) (x : ℂ) : ℝ := m₀ - ε + ε / R ^ 2 * (x.re ^ 2 + x.im ^ 2)

/-- `Phi ≤ 0` says `M² + ε (1 - |x|²/R²) ≤ m₀`. -/
noncomputable def Phi (γ u m₀ ε R : ℝ) (g : ℂ → ℝ) (x : ℂ) : ℝ :=
  ‖grad g x‖ ^ 2 - bet m₀ ε R x * cs γ u g x

/-- The Euclidean inner product with the position. -/
noncomputable def ip (x v : ℂ) : ℝ := x.re * v.re + x.im * v.im

variable {γ u m₀ ε R : ℝ} {g : ℂ → ℝ} {x₀ e₁ e₂ v : ℂ}

theorem Frame.Phi_eq (hf : Frame e₁ e₂) (x : ℂ) : Phi γ u m₀ ε R g x =
    (1 + (γ - 1) / 2 * bet m₀ ε R x) * (D1 g e₁ x ^ 2 + D1 g e₂ x ^ 2) -
      bet m₀ ε R x * (1 + (γ - 1) / 2 * u ^ 2 - (γ - 1) * g x) := by
  rw [Phi, hf.cs_eq, norm_grad_sq, ← hf.sq_sum]; ring

theorem line_bet (hv : v.re ^ 2 + v.im ^ 2 = 1) (s : ℝ) :
    HasDerivAt (fun s : ℝ => bet m₀ ε R (x₀ + s * v)) (2 * (ε / R ^ 2) * (ip x₀ v + s)) s := by
  have e : (fun s : ℝ => bet m₀ ε R (x₀ + s * v)) = fun s : ℝ =>
      m₀ - ε + ε / R ^ 2 * (x₀.re ^ 2 + x₀.im ^ 2) + ε / R ^ 2 * (2 * ip x₀ v * s + s ^ 2) := by
    funext s
    simp only [bet, ip, add_re, add_im, re_ofReal_mul, im_ofReal_mul]
    linear_combination ε / R ^ 2 * s ^ 2 * hv
  rw [e]
  have := (((hasDerivAt_id s).const_mul (2 * ip x₀ v)).add ((hasDerivAt_id s).pow 2)).const_mul
    (ε / R ^ 2) |>.const_add (m₀ - ε + ε / R ^ 2 * (x₀.re ^ 2 + x₀.im ^ 2))
  refine this.congr_deriv ?_
  simp; ring

/-- The derivative of `Phi` along a line, as a function of the parameter. -/
noncomputable def dPhi (γ u m₀ ε R : ℝ) (g : ℂ → ℝ) (e₁ e₂ x₀ v : ℂ) (s : ℝ) : ℝ :=
  (γ - 1) / 2 * (2 * (ε / R ^ 2) * (ip x₀ v + s)) *
      (D1 g e₁ (x₀ + s * v) ^ 2 + D1 g e₂ (x₀ + s * v) ^ 2) +
    (1 + (γ - 1) / 2 * bet m₀ ε R (x₀ + s * v)) *
      (2 * D1 g e₁ (x₀ + s * v) * D2 g v e₁ (x₀ + s * v) +
        2 * D1 g e₂ (x₀ + s * v) * D2 g v e₂ (x₀ + s * v)) -
    (2 * (ε / R ^ 2) * (ip x₀ v + s) * (1 + (γ - 1) / 2 * u ^ 2 - (γ - 1) * g (x₀ + s * v)) +
      bet m₀ ε R (x₀ + s * v) * (-((γ - 1) * D1 g v (x₀ + s * v))))

theorem line_Phi (hf : Frame e₁ e₂) (hv : v.re ^ 2 + v.im ^ 2 = 1) {s : ℝ}
    (h : ContDiffAt ℝ 2 g (x₀ + s * v)) :
    HasDerivAt (fun s : ℝ => Phi γ u m₀ ε R g (x₀ + s * v)) (dPhi γ u m₀ ε R g e₁ e₂ x₀ v s) s := by
  simp only [hf.Phi_eq]
  have hb := line_bet (m₀ := m₀) (ε := ε) (R := R) (x₀ := x₀) hv s
  have := (((hb.const_mul ((γ - 1) / 2)).const_add 1).mul
    (((line_D1 h e₁).pow 2).add ((line_D1 h e₂).pow 2))).sub
    (hb.mul (((line_g (h.of_le (by norm_num))).const_mul (γ - 1)).const_sub
      (1 + (γ - 1) / 2 * u ^ 2)))
  refine this.congr_deriv ?_
  simp [dPhi]

theorem eventually_line {P : ℂ → Prop} (h : ∀ᶠ y in 𝓝 x₀, P y) (v : ℂ) :
    ∀ᶠ s : ℝ in 𝓝 0, P (x₀ + s * v) := by
  have : Tendsto (fun s : ℝ => x₀ + s * v) (𝓝 0) (𝓝 x₀) := by
    have := (hasDerivAt_line x₀ v 0).continuousAt.tendsto
    rwa [line_zero] at this
  exact this.eventually h

theorem line_dPhi (hf : Frame e₁ e₂) (h : ContDiffAt ℝ 3 g x₀)
    (hv : v.re ^ 2 + v.im ^ 2 = 1) (hp : D1 g e₂ x₀ = 0) :
    HasDerivAt (dPhi γ u m₀ ε R g e₁ e₂ x₀ v)
      ((1 + (γ - 1) * bet m₀ ε R x₀ / 2) * (2 * (D2 g v e₁ x₀ ^ 2 + D2 g v e₂ x₀ ^ 2) +
          2 * D1 g e₁ x₀ * D3 g v v e₁ x₀) +
        2 * (γ - 1) * (2 * (ε / R ^ 2) * ip x₀ v) * D1 g e₁ x₀ * D2 g v e₁ x₀ +
        2 * (γ - 1) * (2 * (ε / R ^ 2) * ip x₀ v) * D1 g v x₀ +
        (γ - 1) * bet m₀ ε R x₀ * D2 g v v x₀ - 2 * (ε / R ^ 2) * cs γ u g x₀) 0 := by
  have h2 : ContDiffAt ℝ 2 g (x₀ + ((0 : ℝ) : ℂ) * v) := by
    rw [line_zero]; exact h.of_le (by norm_num)
  have hb := line_bet (m₀ := m₀) (ε := ε) (R := R) (x₀ := x₀) hv 0
  have hl : HasDerivAt (fun s : ℝ => 2 * (ε / R ^ 2) * (ip x₀ v + s)) (2 * (ε / R ^ 2)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (ip x₀ v)).const_mul (2 * (ε / R ^ 2))
  have d1 := line_D1 h2 e₁
  have d2 := line_D1 h2 e₂
  have dv := line_D1 h2 v
  have dg := line_g (h2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have t1 := line_D2 (v := v) h v e₁
  have t2 := line_D2 (v := v) h v e₂
  have := (((hl.const_mul ((γ - 1) / 2)).mul ((d1.pow 2).add (d2.pow 2))).add
    (((hb.const_mul ((γ - 1) / 2)).const_add 1).mul
      (((d1.const_mul 2).mul t1).add ((d2.const_mul 2).mul t2)))).sub
    ((hl.mul ((dg.const_mul (γ - 1)).const_sub (1 + (γ - 1) / 2 * u ^ 2))).add
      (hb.mul ((dv.const_mul (γ - 1)).neg)))
  refine this.congr_deriv ?_
  rw [hf.cs_eq]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, line_zero, hp]
  push_cast
  ring

theorem bump_grad_le (hR : 0 < R) (hε : 0 < ε) (hx : ‖x₀‖ ≤ R) (hv : v.re ^ 2 + v.im ^ 2 = 1) :
    |2 * (ε / R ^ 2) * ip x₀ v| ≤ ε * (1 + 2 / R + 2 / R ^ 2) := by
  have h1 : |ip x₀ v| ≤ R := by
    refine abs_le_of_sq_le_sq ?_ hR.le
    have hn : x₀.re ^ 2 + x₀.im ^ 2 ≤ R ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hx 2
      rw [Complex.sq_norm, normSq_apply] at this; linarith
    have : ip x₀ v ^ 2 + (x₀.re * v.im - x₀.im * v.re) ^ 2 = x₀.re ^ 2 + x₀.im ^ 2 := by
      rw [ip]; linear_combination (x₀.re ^ 2 + x₀.im ^ 2) * hv
    linarith [sq_nonneg (x₀.re * v.im - x₀.im * v.re)]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ 2 * (ε / R ^ 2) * R := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε * (2 / R) := by field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      have : 0 < 2 / R ^ 2 := by positivity
      linarith

/-- **A maximum of `M² + b` at a point where the potential is `C³`** gives the data that
`no_smooth_max` excludes. `S` is the open set where the equation holds; at a wall `x₀` is on its
boundary, the second line is one-sided, and the slip condition replaces the other side. -/
theorem smooth_point {cl Cm : ℝ} (hf : Frame e₁ e₂) (h : ContDiffAt ℝ 3 g x₀)
    {S : Set ℂ} (hS : IsOpen S) (hxS : x₀ ∈ closure S) (heq : ∀ᶠ y in 𝓝[S] x₀, eqn γ u g y = 0)
    (hR : 0 < R) (hε : 0 < ε) (hx : ‖x₀‖ ≤ R) (hp : D1 g e₂ x₀ = 0)
    (hΦ : Phi γ u m₀ ε R g x₀ = 0)
    (hl1 : ∀ᶠ s : ℝ in 𝓝 0, Phi γ u m₀ ε R g (x₀ + s * e₁) ≤ 0)
    (hl2 : ∀ᶠ s : ℝ in 𝓝[>] 0, Phi γ u m₀ ε R g (x₀ + s * e₂) ≤ 0)
    (hwall : (D2 g e₂ e₁ x₀ = 0 ∧ ip x₀ e₂ = 0) ∨
      ∀ᶠ s : ℝ in 𝓝 0, Phi γ u m₀ ε R g (x₀ + s * e₂) ≤ 0)
    (hcl : cl ≤ cs γ u g x₀) (hCm : cs γ u g x₀ ≤ Cm)
    (hβ1 : bet m₀ ε R x₀ ≤ 1) (hβ2 : 1 - ε ≤ bet m₀ ε R x₀) :
    SmoothMax (γ - 1) cl Cm (ε * (1 + 2 / R + 2 / R ^ 2)) (D1 g e₁ x₀) (cs γ u g x₀)
      (bet m₀ ε R x₀) (2 * (ε / R ^ 2) * ip x₀ e₁) (2 * (ε / R ^ 2) * ip x₀ e₂)
      (2 * (ε / R ^ 2)) (D2 g e₁ e₁ x₀) (D2 g e₂ e₁ x₀) (D2 g e₂ e₂ x₀)
      (D3 g e₁ e₁ e₁ x₀) (D3 g e₂ e₂ e₁ x₀) := by
  have u1 := hf.unit
  have u2 : e₂.re ^ 2 + e₂.im ^ 2 = 1 := by rw [hf.re₂, hf.im₂]; linarith
  have h2 : ContDiffAt ℝ 2 g x₀ := h.of_le (by norm_num)
  have hev2 : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 g y := h2.eventually (by simp)
  have hsym : D2 g e₁ e₂ x₀ = D2 g e₂ e₁ x₀ := D2_symm h2 _ _
  have hder : ∀ v : ℂ, v.re ^ 2 + v.im ^ 2 = 1 → ∀ᶠ s : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ => Phi γ u m₀ ε R g (x₀ + s * v)) (dPhi γ u m₀ ε R g e₁ e₂ x₀ v s) s :=
    fun v hv => (eventually_line hev2 v).mono fun s hs => line_Phi hf hv hs
  have hcrit : ∀ v : ℂ, v.re ^ 2 + v.im ^ 2 = 1 →
      (∀ᶠ s : ℝ in 𝓝 0, Phi γ u m₀ ε R g (x₀ + s * v) ≤ 0) → dPhi γ u m₀ ε R g e₁ e₂ x₀ v 0 = 0 := by
    intro v hv hl
    have hm : IsLocalMax (fun s : ℝ => Phi γ u m₀ ε R g (x₀ + s * v)) 0 := by
      filter_upwards [hl] with s hs
      rw [line_zero, hΦ]; exact hs
    exact hm.hasDerivAt_eq_zero (hder v hv).self_of_nhds
  have hval : ∀ v : ℂ, dPhi γ u m₀ ε R g e₁ e₂ x₀ v 0 =
      D1 g e₁ x₀ * (2 + (γ - 1) * bet m₀ ε R x₀) * D2 g v e₁ x₀ +
        (γ - 1) * bet m₀ ε R x₀ * D1 g v x₀ - 2 * (ε / R ^ 2) * ip x₀ v * cs γ u g x₀ := by
    intro v
    rw [hf.cs_eq]
    simp only [dPhi, line_zero, hp]
    ring
  have hc1 := hcrit e₁ u1 hl1
  have hc2 : dPhi γ u m₀ ε R g e₁ e₂ x₀ e₂ 0 = 0 := by
    rcases hwall with ⟨w1, w2⟩ | hw
    · rw [hval, hp, w1, w2]; ring
    · exact hcrit e₂ u2 hw
  have hs1 := second_deriv_nonpos (hder e₁ u1)
    (line_dPhi (γ := γ) (u := u) (m₀ := m₀) (ε := ε) (R := R) hf h u1 hp) hc1
    ((hl1.filter_mono nhdsWithin_le_nhds).mono fun s hs => by rw [line_zero, hΦ]; exact hs)
  have hs2 := second_deriv_nonpos (hder e₂ u2)
    (line_dPhi (γ := γ) (u := u) (m₀ := m₀) (ε := ε) (R := R) hf h u2 hp) hc2
    (hl2.mono fun s hs => by rw [line_zero, hΦ]; exact hs)
  -- the equation and its first derivative
  have hE1 : ContDiffAt ℝ 1 (eqF γ u e₁ e₂ g) x₀ := by
    have a1 : ∀ w : ℂ, ContDiffAt ℝ 1 (D1 g w) x₀ := fun w => contDiffAt_fderiv_apply h2 w
    have a2 : ∀ v w : ℂ, ContDiffAt ℝ 1 (D2 g v w) x₀ := fun v w =>
      (((h.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const
    have a0 : ContDiffAt ℝ 1 g x₀ := h.of_le (by norm_num)
    have b1 := a1 e₁
    have b2 := a1 e₂
    have c1 := a2 e₁ e₁
    have c2 := a2 e₁ e₂
    have c3 := a2 e₂ e₂
    unfold eqF
    fun_prop
  obtain ⟨E0, E1⟩ := fderiv_zero_of_closure hE1 hS hxS (by
    filter_upwards [heq, hev2.filter_mono nhdsWithin_le_nhds] with y hy hy2
    rw [hf.eqF_eq hy2, hy])
  have hEl : HasDerivAt (fun s : ℝ => eqF γ u e₁ e₂ g (x₀ + s * e₁)) 0 0 := by
    have h' : HasFDerivAt (eqF γ u e₁ e₂ g) (0 : ℂ →L[ℝ] ℝ) (x₀ + ((0 : ℝ) : ℂ) * e₁) := by
      rw [line_zero, ← E1]; exact (hE1.differentiableAt (by norm_num)).hasFDerivAt
    have h3 := h'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x₀ e₁ 0)
    exact h3
  have h2' : ContDiffAt ℝ 2 g (x₀ + ((0 : ℝ) : ℂ) * e₁) := by rwa [line_zero]
  have d1 := line_D1 h2' e₁
  have d2 := line_D1 h2' e₂
  have dg := line_g (h2'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have t11 := line_D2 (v := e₁) h e₁ e₁
  have t12 := line_D2 (v := e₁) h e₁ e₂
  have t22 := line_D2 (v := e₁) h e₂ e₂
  have hEl2 := (((((((d1.pow 2).add (d2.pow 2)).const_mul ((γ - 1) / 2)).const_sub
    (1 + (γ - 1) / 2 * u ^ 2)).sub (dg.const_mul (γ - 1))).mul ((t11.add t22).add_const 2)).sub
    ((((d1.pow 2).mul t11).add (((d1.mul d2).mul t12).const_mul 2)).add ((d2.pow 2).mul t22))).sub
    ((d1.pow 2).add (d2.pow 2))
  have hE2 := hEl.unique hEl2
  have hcs := hf.cs_eq γ u g x₀
  have hk : 0 ≤ ε / R ^ 2 := by positivity
  have hipb := fun v hv => bump_grad_le (v := v) hR hε hx hv
  have hge : ε ≤ ε * (1 + 2 / R + 2 / R ^ 2) := by
    refine le_mul_of_one_le_right hε.le ?_
    have : 0 < 2 / R := by positivity
    have : 0 < 2 / R ^ 2 := by positivity
    linarith
  have hD : D1 g e₁ x₀ ^ 2 = bet m₀ ε R x₀ * cs γ u g x₀ := by
    have := hf.sq_sum g x₀
    rw [hp, ← norm_grad_sq] at this
    rw [Phi] at hΦ; linarith
  refine
    { β_near := ?_
      b1_small := hipb e₁ u1
      b2_small := hipb e₂ u2
      bb_small := ?_
      mach := hD
      β_le := hβ1
      le_c2 := hcl
      c2_le := hCm
      d1 := ?_
      d2 := ?_
      eqn := ?_
      eqn1 := ?_
      d11 := ?_
      d22 := ?_ }
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_of_nonneg (by positivity)]
    have e : 2 * (ε / R ^ 2) = ε * (2 / R ^ 2) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have : 0 < 2 / R := by positivity
    linarith
  · rw [hval] at hc1; linear_combination hc1
  · rw [hval, hp] at hc2; linear_combination hc2
  · simp only [eqF, hp] at E0
    rw [hcs, hp]; linear_combination E0
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, line_zero, hp] at hE2
    rw [D3_symm h e₁ e₂, hsym] at hE2
    rw [hcs, hp]
    push_cast at hE2
    linear_combination -hE2
  · rw [hsym] at hs1; linear_combination hs1
  · rw [hp] at hs2; linear_combination hs2

/-- A frame along the gradient. -/
theorem exists_frame (g : ℂ → ℝ) (x : ℂ) : ∃ e₁ e₂, Frame e₁ e₂ ∧ D1 g e₂ x = 0 := by
  by_cases hp : grad g x = 0
  · refine ⟨1, I, ⟨by simp, by simp, by simp⟩, ?_⟩
    exact congrArg Complex.im hp
  · have hn : ‖grad g x‖ ≠ 0 := norm_ne_zero_iff.2 hp
    have hsq := norm_grad_sq g x
    refine ⟨⟨fderiv ℝ g x 1 / ‖grad g x‖, fderiv ℝ g x I / ‖grad g x‖⟩,
      ⟨-(fderiv ℝ g x I / ‖grad g x‖), fderiv ℝ g x 1 / ‖grad g x‖⟩, ⟨?_, rfl, rfl⟩, ?_⟩
    · simp only
      rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hn)]
    · rw [D1, clm_expand]; simp only [smul_eq_mul]; ring

end MachBound
