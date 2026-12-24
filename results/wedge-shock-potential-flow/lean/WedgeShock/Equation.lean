import WedgeShock.Inputs

/-! # From the weak equation to the pointwise equation inside the flow region

The weak identity and `φ ∈ C²` give `c² Δφ - φ_j φ_k φ_jk + 2c² - |Dφ|² = 0` in the region. -/

open Set Filter Topology Complex MeasureTheory

namespace WedgeShock

variable {γ u : ℝ}

theorem norm_grad_sq (φ : ℂ → ℝ) (x : ℂ) :
    ‖grad φ x‖ ^ 2 = fderiv ℝ φ x 1 ^ 2 + fderiv ℝ φ x I ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; simp only [grad]; ring

theorem pseudoSoundSq_grad (φ : ℂ → ℝ) (x : ℂ) : pseudoSoundSq γ u ‖grad φ x‖ (φ x) =
    1 + (γ - 1) / 2 * (u ^ 2 - (fderiv ℝ φ x 1 ^ 2 + fderiv ℝ φ x I ^ 2)) - (γ - 1) * φ x := by
  rw [pseudoSoundSq, soundSq, norm_grad_sq]

/-- The left side of the pointwise equation. -/
noncomputable def eqn (γ u : ℝ) (φ : ℂ → ℝ) (x : ℂ) : ℝ :=
  pseudoSoundSq γ u ‖grad φ x‖ (φ x) * (hess φ x 0 0 + hess φ x 1 1) -
    (fderiv ℝ φ x 1 * fderiv ℝ φ x 1 * hess φ x 0 0 +
      fderiv ℝ φ x 1 * fderiv ℝ φ x I * hess φ x 0 1 +
      fderiv ℝ φ x I * fderiv ℝ φ x 1 * hess φ x 1 0 +
      fderiv ℝ φ x I * fderiv ℝ φ x I * hess φ x 1 1) +
    (2 * pseudoSoundSq γ u ‖grad φ x‖ (φ x) - ‖grad φ x‖ ^ 2)

/-- The mass flux in the direction `v`. -/
noncomputable def flux (γ u : ℝ) (φ : ℂ → ℝ) (v x : ℂ) : ℝ :=
  pseudoDens γ u ‖grad φ x‖ (φ x) * fderiv ℝ φ x v

theorem contDiffAt_fderiv_apply {φ : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 2 φ x) (v : ℂ) :
    ContDiffAt ℝ 1 (fun y => fderiv ℝ φ y v) x :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem contDiffAt_soundSq {φ : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (fun y => pseudoSoundSq γ u ‖grad φ y‖ (φ y)) x := by
  simp only [pseudoSoundSq_grad]
  have h1 := contDiffAt_fderiv_apply h 1
  have h2 := contDiffAt_fderiv_apply h I
  have h3 : ContDiffAt ℝ 1 φ x := h.of_le (by norm_num)
  fun_prop

theorem contDiffAt_dens {φ : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 2 φ x)
    (hw : 0 < pseudoSoundSq γ u ‖grad φ x‖ (φ x)) :
    ContDiffAt ℝ 1 (fun y => pseudoDens γ u ‖grad φ y‖ (φ y)) x :=
  (contDiffAt_soundSq h).rpow_const_of_ne hw.ne'

theorem contDiffAt_flux {φ : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 2 φ x)
    (hw : 0 < pseudoSoundSq γ u ‖grad φ x‖ (φ x)) (v : ℂ) :
    ContDiffAt ℝ 1 (flux γ u φ v) x :=
  (contDiffAt_dens h hw).mul (contDiffAt_fderiv_apply h v)

/-- `div (ρ Dφ) + 2ρ` is a positive multiple of the pointwise equation. -/
theorem div_flux (hγ : 1 < γ) {φ : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 2 φ x)
    (hw : 0 < pseudoSoundSq γ u ‖grad φ x‖ (φ x)) :
    fderiv ℝ (flux γ u φ 1) x 1 + fderiv ℝ (flux γ u φ I) x I +
      2 * pseudoDens γ u ‖grad φ x‖ (φ x) =
    pseudoSoundSq γ u ‖grad φ x‖ (φ x) ^ (1 / (γ - 1) - 1) * eqn γ u φ x := by
  have hD2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hp : ∀ v, HasFDerivAt (fun y => fderiv ℝ φ y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x)) x := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hD2
  have hφ : HasFDerivAt φ (fderiv ℝ φ x) x := (h.differentiableAt (by norm_num)).hasFDerivAt
  set w := pseudoSoundSq γ u ‖grad φ x‖ (φ x) with hwdef
  have hW : HasFDerivAt (fun y => pseudoSoundSq γ u ‖grad φ y‖ (φ y))
      (fderiv ℝ (fun y => pseudoSoundSq γ u ‖grad φ y‖ (φ y)) x) x :=
    ((contDiffAt_soundSq h).differentiableAt (by norm_num)).hasFDerivAt
  have hWv : ∀ v, fderiv ℝ (fun y => pseudoSoundSq γ u ‖grad φ y‖ (φ y)) x v =
      -(γ - 1) * (fderiv ℝ φ x 1 * fderiv ℝ (fderiv ℝ φ) x v 1 +
        fderiv ℝ φ x I * fderiv ℝ (fderiv ℝ φ) x v I + fderiv ℝ φ x v) := by
    intro v
    have h1 := ((((((hp 1).pow 2).add ((hp I).pow 2)).const_sub (u ^ 2)).const_mul
      ((γ - 1) / 2)).const_add 1).sub (hφ.const_mul (γ - 1))
    have h2 : HasFDerivAt (fun y => pseudoSoundSq γ u ‖grad φ y‖ (φ y)) _ x :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        simp only [pseudoSoundSq_grad]; rfl)
    rw [h2.fderiv]
    simp
    ring
  have hR : HasFDerivAt (fun y => pseudoDens γ u ‖grad φ y‖ (φ y)) _ x :=
    hW.rpow_const (p := 1 / (γ - 1)) (Or.inl hw.ne')
  have hF : ∀ v, fderiv ℝ (flux γ u φ v) x v = _ := fun v =>
    congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (hR.mul (hp v)).fderiv
  rw [hF, hF]
  have hg : γ - 1 ≠ 0 := by linarith
  have hdens : pseudoDens γ u ‖grad φ x‖ (φ x) = w ^ (1 / (γ - 1) - 1) * w := by
    rw [pseudoDens, ← hwdef]
    conv_rhs => rw [← Real.rpow_add_one hw.ne']
    congr 1; ring
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, hWv, hdens, eqn, ← hwdef, hess, e, Matrix.cons_val_zero,
    Matrix.cons_val_one, norm_grad_sq]
  field_simp
  ring

/-- The integral of a derivative of a compactly supported `C¹` function vanishes. -/
theorem integral_fderiv_zero {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (v : ℂ) : ∫ x, fderiv ℝ g x v = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
    (f := fun _ => (1 : ℝ)) (g := g) (v := v) (by simp)
    (by simpa using integrable_fderiv_apply hg hc v)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hg.differentiable (by norm_num) _)
  simpa using h

/-- A product with a test function supported where the other factor is `C¹`. -/
theorem contDiff_test_mul {η V : ℂ → ℝ} (hη : ContDiff ℝ 1 η)
    (hV : ∀ x ∈ tsupport η, ContDiffAt ℝ 1 V x) : ContDiff ℝ 1 fun x => η x * V x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport η
  · exact hη.contDiffAt.mul (hV x hx)
  · have : (fun x => η x * V x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- **The pointwise equation** on an open part `U` of the flow region. -/
theorem eqn_zero (hγ : 1 < γ) {F : Flow} {δ : ℝ} (hweak : WeakAt γ u δ F) {U : Set ℂ}
    (hUo : IsOpen U) (hU1 : ∀ x ∈ U, x ∈ region F) (hU2 : ∀ x ∈ U, ‖x‖ < δ)
    (hreg : ∀ x ∈ U, ContDiffAt ℝ 2 F.φ x)
    (hw : ∀ x ∈ U, 0 < pseudoSoundSq γ u ‖grad F.φ x‖ (F.φ x))
    {x₀ : ℂ} (hxU : x₀ ∈ U) : eqn γ u F.φ x₀ = 0 := by
  let f : ℂ → ℝ := fun x => fderiv ℝ (flux γ u F.φ 1) x 1 + fderiv ℝ (flux γ u F.φ I) x I +
    2 * pseudoDens γ u ‖grad F.φ x‖ (F.φ x)
  have hfl : ∀ v, ∀ x ∈ U, ContDiffAt ℝ 1 (flux γ u F.φ v) x := fun v x hx =>
    contDiffAt_flux (hreg x hx) (hw x hx) v
  have hfc : ContinuousOn f U := by
    intro x hx
    have h1 : ∀ v, ContinuousAt (fun y => fderiv ℝ (flux γ u F.φ v) y v) x := fun v =>
      ((hfl v x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
    exact (((h1 1).add (h1 I)).add (continuousAt_const.mul
      (contDiffAt_dens (hreg x hx) (hw x hx)).continuousAt)).continuousWithinAt
  have hae : ∀ᵐ x, x ∈ U → f x = 0 := by
    refine hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hfc.locallyIntegrableOn hUo.measurableSet) fun η hη hηc hηU => ?_
    have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
    have hη0 : ∀ x ∉ U, η x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hηU h)
    have hgη0 : ∀ x ∉ U, grad η x = 0 := fun x hx =>
      grad_eq_zero_of_notMem fun h => hx (hηU h)
    have h0 := hweak η hη hηc fun x hx => mem_ball_zero_iff.2 (hU2 x (hηU hx))
    have hout : ∫ x in outer F, (dot ((u : ℂ) - x) (grad η x) - 2 * η x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have : x ∉ U := fun h => hx.2 (hU1 x h)
      simp [hη0 x this, hgη0 x this, dot]
    rw [hout, add_zero, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have : x ∉ U := fun h => hx (hU1 x h)
      simp [hη0 x this, hgη0 x this, dot])] at h0
    have hc1 : ∀ v, ContDiff ℝ 1 fun x => η x * flux γ u F.φ v x := fun v =>
      contDiff_test_mul hη1 fun x hx => hfl v x (hηU hx)
    have hs1 : ∀ v, HasCompactSupport fun x => η x * flux γ u F.φ v x := fun v => hηc.mul_right
    have hint : ∀ v, Integrable fun x => fderiv ℝ (fun x => η x * flux γ u F.φ v x) x v :=
      fun v => integrable_fderiv_apply (hc1 v) (hs1 v) v
    have hz : ∫ x, (fderiv ℝ (fun x => η x * flux γ u F.φ 1 x) x 1 +
        fderiv ℝ (fun x => η x * flux γ u F.φ I x) x I) = 0 := by
      rw [integral_add (hint 1) (hint I), integral_fderiv_zero (hc1 1) (hs1 1),
        integral_fderiv_zero (hc1 I) (hs1 I), add_zero]
    have hpt : ∀ x, η x • f x = (fderiv ℝ (fun x => η x * flux γ u F.φ 1 x) x 1 +
        fderiv ℝ (fun x => η x * flux γ u F.φ I x) x I) -
        pseudoDens γ u ‖grad F.φ x‖ (F.φ x) * (dot (grad F.φ x) (grad η x) - 2 * η x) := by
      intro x
      by_cases hx : x ∈ U
      · have hd : ∀ v, fderiv ℝ (fun x => η x * flux γ u F.φ v x) x v =
            η x * fderiv ℝ (flux γ u F.φ v) x v + flux γ u F.φ v x * fderiv ℝ η x v := by
          intro v
          have := ((hη1.differentiable (by norm_num) x).hasFDerivAt.mul
            ((hfl v x hx).differentiableAt (by norm_num)).hasFDerivAt).fderiv
          have e2 := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) this
          refine Eq.trans ?_ (e2.trans (by simp))
          rfl
        rw [hd, hd]
        simp only [f, flux, dot, grad, smul_eq_mul]
        ring
      · have hz : ∀ v, fderiv ℝ (fun x => η x * flux γ u F.φ v x) x = 0 := by
          intro v
          have : x ∉ tsupport fun x => η x * flux γ u F.φ v x := fun h =>
            hx (hηU (tsupport_mul_subset_left h))
          by_contra h
          exact this (support_fderiv_subset ℝ h)
        simp [hz, hη0 x hx, hgη0 x hx, dot]
    simp only [hpt]
    have hsum : Integrable fun x => fderiv ℝ (fun x => η x * flux γ u F.φ 1 x) x 1 +
        fderiv ℝ (fun x => η x * flux γ u F.φ I x) x I := (hint 1).add (hint I)
    rw [integral_sub hsum ?_, hz, h0, sub_zero]
    have : (fun x => pseudoDens γ u ‖grad F.φ x‖ (F.φ x) *
        (dot (grad F.φ x) (grad η x) - 2 * η x)) = fun x =>
        flux γ u F.φ 1 x * fderiv ℝ η x 1 + flux γ u F.φ I x * fderiv ℝ η x I -
          2 * (η x * pseudoDens γ u ‖grad F.φ x‖ (F.φ x)) := by
      funext x; simp only [flux, dot, grad]; ring
    rw [this]
    have hcf : ∀ v, Integrable fun x => flux γ u F.φ v x * fderiv ℝ η x v := by
      intro v
      refine Continuous.integrable_of_hasCompactSupport ?_ (hηc.fderiv_apply ℝ v).mul_left
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport η
      · exact (hfl v x (hηU hx)).continuousAt.mul (continuous_fderiv_apply hη1 v).continuousAt
      · have : (fun x => flux γ u F.φ v x * fderiv ℝ η x v) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
          have : fderiv ℝ η y = 0 := by
            by_contra h
            exact hy (support_fderiv_subset ℝ h)
          simp [this]
        exact continuousAt_const.congr this.symm
    refine ((hcf 1).add (hcf I)).sub (Integrable.const_mul ?_ 2)
    exact (contDiff_test_mul hη1 fun x hx => contDiffAt_dens
      (hreg x (hηU hx)) (hw x (hηU hx))).continuous.integrable_of_hasCompactSupport
        hηc.mul_right
  have hzero : EqOn f (fun _ => 0) U := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℂ)) ?_ hUo hfc continuousOn_const
    exact (ae_restrict_iff' hUo.measurableSet).2 hae
  have h1 := hzero hxU
  have hwx := hw x₀ hxU
  have h2 := div_flux hγ (hreg x₀ hxU) hwx
  have h3 : f x₀ = 0 := h1
  simp only [f] at h3
  rw [h3] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (Real.rpow_pos_of_pos hwx _).ne'

end WedgeShock
