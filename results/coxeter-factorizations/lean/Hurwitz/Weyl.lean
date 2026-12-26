import Mathlib

/-! Weyl's lemma for the Cauchy–Riemann operator: a locally integrable function that is
weakly holomorphic on a disc agrees almost everywhere on a smaller disc with a holomorphic
function. -/

open MeasureTheory Metric Set Filter Complex ContinuousLinearMap Topology
open scoped Convolution ContDiff

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- `u` is weakly holomorphic on `S`, tested against real smooth functions supported in `S`. -/
def WeaklyHolo (u : ℂ → V) (S : Set ℂ) : Prop :=
  ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S →
    ∫ z, (((fderiv ℝ ψ z 1 : ℝ) : ℂ) + I * ((fderiv ℝ ψ z I : ℝ) : ℂ)) • u z = 0

lemma conv_differentiableAt {u : ℂ → V} (hu : LocallyIntegrable u) {c : ℂ} {R δ : ℝ}
    (h : WeaklyHolo u (ball c R)) {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ closedBall 0 δ) {z : ℂ} (hz : z ∈ ball c (R - δ)) :
    DifferentiableAt ℂ (ρ ⋆[lsmul ℝ ℝ, volume] u : ℂ → V) z := by
  have hc : HasCompactSupport ρ :=
    (isCompact_closedBall (0 : ℂ) δ).of_isClosed_subset (isClosed_tsupport ρ) hρs
  have hd := hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)
    (μ := volume) (hρ.of_le (by simp)) hu z
  set L' := (fderiv ℝ ρ ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).precompL ℂ, volume] u) z with hL'
  have hcd : HasCompactSupport (fderiv ℝ ρ) := hc.fderiv (𝕜 := ℝ)
  have hcont : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by simp)
  have hint := (hcd.convolutionExists_left ((lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).precompL ℂ)
    hcont hu z).integrable_swap
  have hval : ∀ v : ℂ, L' v = ∫ t, (fderiv ℝ ρ (z - t) v) • u t := by
    intro v
    rw [hL', convolution_eq_swap]
    exact ContinuousLinearMap.integral_apply hint v
  have hi1 : ∀ v : ℂ, Integrable fun t => (fderiv ℝ ρ (z - t) v) • u t := by
    intro v
    have := (ContinuousLinearMap.apply ℝ V v).integrable_comp hint
    exact this
  have key : L' I = I • L' 1 := by
    let ψ : ℂ → ℝ := fun t => ρ (z - t)
    have hψ : ContDiff ℝ ∞ ψ := hρ.comp (contDiff_const.sub contDiff_id)
    have hsub : tsupport ψ ⊆ ball c R := by
      have h1 : tsupport ψ ⊆ closedBall z δ := by
        refine closure_minimal ?_ isClosed_closedBall
        intro t ht
        have : z - t ∈ closedBall (0 : ℂ) δ := hρs (subset_tsupport _ ht)
        rw [mem_closedBall, dist_zero_right] at this
        rwa [mem_closedBall, dist_comm, dist_eq_norm]
      refine h1.trans fun t ht => ?_
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at ht
      linarith [dist_triangle t z c]
    have hcψ : HasCompactSupport ψ :=
      (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport ψ)
        (hsub.trans ball_subset_closedBall)
    have h0 := h ψ hψ hcψ hsub
    have hder : ∀ t v, fderiv ℝ ψ t v = - fderiv ℝ ρ (z - t) v := by
      intro t v
      have h1 : HasFDerivAt ρ (fderiv ℝ ρ (z - t)) (z - t) :=
        (hρ.differentiable (by simp) _).hasFDerivAt
      have h2 : HasFDerivAt (fun t : ℂ => z - t) (-(ContinuousLinearMap.id ℝ ℂ)) t := by
        simpa using (hasFDerivAt_id (𝕜 := ℝ) t).const_sub z
      have h3 : HasFDerivAt ψ ((fderiv ℝ ρ (z - t)).comp (-(ContinuousLinearMap.id ℝ ℂ))) t :=
        h1.comp t h2
      rw [h3.fderiv]; simp
    have h4 : ∫ t, ((fderiv ℝ ρ (z - t) 1) • u t + I • ((fderiv ℝ ρ (z - t) I) • u t)) = 0 := by
      rw [← neg_eq_zero, ← integral_neg, ← h0]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hder, add_smul, mul_smul, ofReal_neg, neg_smul, neg_add, smul_neg,
        Complex.coe_smul]
    have hi2 : Integrable fun t => I • ((fderiv ℝ ρ (z - t) I) • u t) := (hi1 I).smul I
    rw [integral_add (hi1 1) hi2, integral_smul, ← hval, ← hval] at h4
    have h5 := congrArg (fun x => I • x) h4
    simp only [smul_add, smul_smul, I_mul_I, neg_smul, one_smul, smul_zero] at h5
    rw [← sub_eq_add_neg, sub_eq_zero] at h5
    exact h5.symm
  let Lc : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight (L' 1)
  have hLc : Lc.restrictScalars ℝ = L' := by
    ext x
    have hx : x = x.re • (1 : ℂ) + x.im • I := by simp [Complex.re_add_im]
    have h1 : L' x = x.re • L' 1 + x.im • L' I := by
      conv_lhs => rw [hx]
      rw [map_add, map_smul, map_smul]
    rw [h1, key]
    change x • L' 1 = _
    conv_lhs => rw [← Complex.re_add_im x]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  exact (hasFDerivAt_of_restrictScalars ℝ hd hLc).differentiableAt

/-- Convolution with a normalised radial bump reproduces holomorphic functions. -/
lemma radial_conv {φ : ℝ → ℝ} {δ : ℝ} (hφ : Continuous fun z : ℂ => φ ‖z‖)
    (hs : ∀ r, δ ≤ r → φ r = 0) (h1 : ∫ z : ℂ, φ ‖z‖ = 1) {g : ℂ → V} {z : ℂ} {r : ℝ}
    (hr : δ < r) (hg : DifferentiableOn ℂ g (ball z r)) :
    ((fun z : ℂ => φ ‖z‖) ⋆[lsmul ℝ ℝ, volume] g : ℂ → V) z = g z := by
  have hφr : ContinuousOn φ (Ici 0) := by
    intro x hx
    have h2 : φ = fun x : ℝ => φ x := rfl
    have h3 : Continuous fun x : ℝ => φ ‖(x : ℂ)‖ := hφ.comp continuous_ofReal
    refine (h3.continuousWithinAt (s := Ici 0) (x := x)).congr ?_ ?_
    · intro y hy; simp [abs_of_nonneg (mem_Ici.1 hy)]
    · simp [abs_of_nonneg (mem_Ici.1 hx)]
  have hgc : ContinuousOn g (closedBall z δ) :=
    hg.continuousOn.mono (closedBall_subset_ball hr)
  have hball : ∀ t : ℂ, ‖t‖ ≤ δ → z - t ∈ closedBall z δ := by
    intro t ht; simpa [mem_closedBall, dist_eq_norm] using ht
  -- the integrand after subtracting the constant
  let k : ℂ → V := fun t => φ ‖t‖ • (g (z - t) - g z)
  have hk0 : ∫ t, k t = 0 := by
    rw [← Complex.integral_comp_polarCoord_symm]
    have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 • k (Complex.polarCoord.symm p))
        (Icc 0 δ ×ˢ Icc (-Real.pi) Real.pi) := by
      have h2 : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
        simp only [Complex.polarCoord_symm_apply]; fun_prop
      refine continuousOn_fst.smul ((hφ.comp h2).continuousOn.smul ((hgc.comp
        (continuous_const.sub h2).continuousOn ?_).sub continuousOn_const))
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      refine hball _ ?_
      rw [Complex.norm_polarCoord_symm, abs_of_nonneg ha.1]; exact ha.2
    have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 • k (Complex.polarCoord.symm p))
        (Icc 0 δ ×ˢ Icc (-Real.pi) Real.pi) :=
      hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hzero : ∀ p : ℝ × ℝ, δ ≤ p.1 → p.1 • k (Complex.polarCoord.symm p) = 0 := by
      intro p hp
      have : φ ‖Complex.polarCoord.symm p‖ = 0 := by
        rw [Complex.norm_polarCoord_symm]; exact hs _ (hp.trans (le_abs_self _))
      simp only [k, this, zero_smul, smul_zero]
    have hint2 : IntegrableOn (fun p : ℝ × ℝ => p.1 • k (Complex.polarCoord.symm p))
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
      have hu : (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ⊆
          (Icc 0 δ ×ˢ Icc (-Real.pi) Real.pi) ∪ (Ici δ ×ˢ univ) := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        rcases le_total a δ with h | h
        · exact Or.inl ⟨⟨(mem_Ioi.1 ha).le, h⟩, Ioo_subset_Icc_self hb⟩
        · exact Or.inr ⟨h, mem_univ _⟩
      refine IntegrableOn.mono_set (hint.union ?_) hu
      refine integrableOn_zero.congr_fun ?_ (measurableSet_Ici.prod MeasurableSet.univ)
      intro p hp; exact (hzero p hp.1).symm
    rw [polarCoord_target, Measure.volume_eq_prod, setIntegral_prod _ hint2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [mem_Ioi] at ha
    rcases le_total δ a with h | h
    · simp only [hzero (a, _) h, integral_zero, Pi.zero_apply]
    · have hn : ∀ b, ‖Complex.polarCoord.symm (a, b)‖ = a := by
        intro b; rw [Complex.norm_polarCoord_symm, abs_of_pos ha]
      simp only [k, hn, Pi.zero_apply, integral_smul]
      have hdc : DiffContOnCl ℂ g (ball z |a|) := by
        refine DifferentiableOn.diffContOnCl ?_
        rw [closure_ball _ (abs_pos.2 ha.ne').ne', abs_of_pos ha]
        exact hg.mono (closedBall_subset_ball (h.trans_lt hr))
      have hav := hdc.circleAverage
      have hper : ∫ b in Ioo (-Real.pi) Real.pi, (g (z - Complex.polarCoord.symm (a, b)) - g z)
          = 0 := by
        have hci : Continuous fun b : ℝ => g (z - Complex.polarCoord.symm (a, b)) := by
          have h2 : Continuous fun b : ℝ => Complex.polarCoord.symm (a, b) := by
            simp only [Complex.polarCoord_symm_apply]; fun_prop
          exact hgc.comp_continuous (continuous_const.sub h2)
            fun b => hball _ (by rw [hn]; exact h)
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          intervalIntegral.integral_sub (hci.intervalIntegrable _ _) (by simp),
          intervalIntegral.integral_const]
        have hcm : ∀ b : ℝ, g (z - Complex.polarCoord.symm (a, b))
            = g (circleMap z a (b + Real.pi)) := by
          intro b
          congr 1
          rw [circleMap, ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
            Complex.exp_mul_I, Complex.polarCoord_symm_apply]
          push_cast
          ring
        simp only [hcm]
        rw [intervalIntegral.integral_comp_add_right (fun b => g (circleMap z a b))]
        rw [Real.circleAverage] at hav
        have h5 : -Real.pi + Real.pi = 0 := by ring
        have h6 : Real.pi + Real.pi = 2 * Real.pi := by ring
        rw [h5, h6, sub_neg_eq_add, h6, sub_eq_zero]
        have h7 : (2 * Real.pi) ≠ 0 := by positivity
        rw [← hav, smul_smul, mul_inv_cancel₀ h7, one_smul]
      rw [hper, smul_zero, smul_zero]
  have hk : ∀ t, k t = φ ‖t‖ • g (z - t) - φ ‖t‖ • g z := fun t => smul_sub _ _ _
  have hcs : HasCompactSupport fun z : ℂ => φ ‖z‖ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) δ) fun x hx => hs _ ?_
    simp only [mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
  have hi2 : Integrable fun t : ℂ => φ ‖t‖ • g z :=
    (hφ.integrable_of_hasCompactSupport hcs).smul_const _
  have hi1 : Integrable fun t : ℂ => φ ‖t‖ • g (z - t) := by
    have h2 : IntegrableOn (fun t : ℂ => φ ‖t‖ • g (z - t)) (closedBall 0 δ) := by
      refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
        (hφ.continuousOn.smul (hgc.comp (by fun_prop) ?_))
      intro t ht; exact hball t (by simpa using ht)
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 h2
    intro t ht
    by_contra hx
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    exact ht (by simp only [hs _ hx.le, zero_smul])
  simp only [hk] at hk0
  rw [integral_sub hi1 hi2, integral_smul_const, h1, one_smul, sub_eq_zero] at hk0
  exact hk0

lemma conv_conv {η ρ : ℂ → ℝ} (h1 : Continuous η) (h1s : HasCompactSupport η)
    (h2 : Continuous ρ) (h2s : HasCompactSupport ρ) {u : ℂ → V} (hu : LocallyIntegrable u) (z : ℂ) :
    ((η ⋆[lsmul ℝ ℝ, volume] ρ) ⋆[lsmul ℝ ℝ, volume] u : ℂ → V) z =
      (η ⋆[lsmul ℝ ℝ, volume] (ρ ⋆[lsmul ℝ ℝ, volume] u : ℂ → V) : ℂ → V) z := by
  have hun : LocallyIntegrable fun x => ‖u x‖ := fun x => (hu x).norm
  refine convolution_assoc (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) ?_
    h1.aestronglyMeasurable h2.aestronglyMeasurable hu.aestronglyMeasurable ?_ ?_ ?_
  · intro x y v; simp only [lsmul_apply, smul_eq_mul]; exact mul_smul x y v
  · exact Eventually.of_forall (h1s.convolutionExists_left _ h1 h2.locallyIntegrable)
  · exact Eventually.of_forall (h2s.norm.convolutionExists_left _ h2.norm hun)
  · exact h1s.norm.convolutionExists_left _ h1.norm
      (h2s.norm.continuous_convolution_left _ h2.norm hun).locallyIntegrable z

/-- **Weyl's lemma** for the Cauchy–Riemann operator. -/
theorem weyl {u : ℂ → V} (hu : LocallyIntegrable u) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (h : WeaklyHolo u (ball c R)) :
    ∃ g : ℂ → V, DifferentiableOn ℂ g (ball c (R / 4)) ∧ ∀ᵐ z, z ∈ ball c (R / 4) → u z = g z := by
  set δ := R / 4 with hδdef
  have hδ : 0 < δ := by positivity
  -- a radial bump
  let φ₀ : ℝ → ℝ := fun r => Real.smoothTransition (δ ^ 2 - r ^ 2)
  have hsm₀ : ContDiff ℝ ∞ fun z : ℂ => φ₀ ‖z‖ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hs₀ : ∀ r, δ ≤ r → φ₀ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have hcs₀ : HasCompactSupport fun z : ℂ => φ₀ ‖z‖ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) δ) fun x hx => hs₀ _ ?_
    simp only [mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
  have hA : 0 < ∫ z : ℂ, φ₀ ‖z‖ := by
    refine hsm₀.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs₀
      (fun z => Real.smoothTransition.nonneg _) (x := 0) ?_
    exact (Real.smoothTransition.pos_of_pos (by simp; positivity)).ne'
  set A := ∫ z : ℂ, φ₀ ‖z‖ with hAdef
  let φ : ℝ → ℝ := fun r => A⁻¹ * φ₀ r
  have hsm : ContDiff ℝ ∞ fun z : ℂ => φ ‖z‖ := contDiff_const.mul hsm₀
  have hs : ∀ r, δ ≤ r → φ r = 0 := fun r hr => by simp only [φ, hs₀ r hr, mul_zero]
  have hcs : HasCompactSupport fun z : ℂ => φ ‖z‖ := hcs₀.mul_left
  have h1 : ∫ z : ℂ, φ ‖z‖ = 1 := by
    simp only [φ]; rw [integral_const_mul, ← hAdef, inv_mul_cancel₀ hA.ne']
  have hts : tsupport (fun z : ℂ => φ ‖z‖) ⊆ closedBall 0 δ := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hx'
    simp only [mem_closedBall, dist_zero_right, not_le] at hx'
    exact hx (hs _ hx'.le)
  set g : ℂ → V := (fun z : ℂ => φ ‖z‖) ⋆[lsmul ℝ ℝ, volume] u with hg
  have hgc : Continuous g := hcs.continuous_convolution_left _ hsm.continuous hu
  refine ⟨g, fun z hz => (conv_differentiableAt hu h hsm hts
    (ball_subset_ball (by linarith) hz)).differentiableWithinAt, ?_⟩
  -- approximation by small bumps
  let b : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨δ / (2 * (n + 1)), δ / (n + 1), by positivity,
      div_lt_div_of_pos_left hδ (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hb0 : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    by simpa [b, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hbK : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn :=
    Eventually.of_forall fun n => le_of_eq (by simp only [b]; field_simp)
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    hb0 hbK hu
  filter_upwards [hae] with z hz hzb
  have hcont := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hb0 hgc z
  refine tendsto_nhds_unique hz (hcont.congr fun n => ?_)
  have hbs : HasCompactSupport ((b n).normed volume) := (b n).hasCompactSupport_normed
  have hbc : ContDiff ℝ ∞ ((b n).normed volume) := (b n).contDiff_normed
  have hbt : tsupport ((b n).normed volume) ⊆ closedBall 0 δ := by
    rw [(b n).tsupport_normed_eq]
    refine closedBall_subset_closedBall ?_
    change δ / (n + 1) ≤ δ
    exact div_le_self hδ.le (by linarith [n.cast_nonneg (α := ℝ)])
  have hhol : DifferentiableOn ℂ ((b n).normed volume ⋆[lsmul ℝ ℝ, volume] u : ℂ → V)
      (ball z (R / 2)) := by
    intro w hw
    refine (conv_differentiableAt hu h hbc hbt ?_).differentiableWithinAt
    rw [mem_ball] at hw hzb ⊢
    linarith [dist_triangle w z c]
  have hmean := radial_conv hsm.continuous hs h1 (show δ < R / 2 by linarith) hhol
  rw [← hmean, ← conv_conv hsm.continuous hcs hbc.continuous hbs hu z, hg,
    ← conv_conv hbc.continuous hbs hsm.continuous hcs hu z]
  congr 1
  exact convolution_symm (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (by ext; simp)

end CaseFree
