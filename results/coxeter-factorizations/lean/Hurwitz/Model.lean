import Hurwitz.Bounds

/-! The model solution `z^s v` at infinity and the holomorphic section asymptotic to it. -/

open MeasureTheory Metric Set Filter Complex Topology
open scoped ContDiff ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace CaseFree

/-- The logarithm with imaginary part in `[0, 2π)`. -/
noncomputable def logb (z : ℂ) : ℂ := Real.pi * I - log (-z⁻¹)

/-- `z^s` for that logarithm. -/
noncomputable def powb (s : ℂ) (z : ℂ) : ℂ := exp (s * logb z)

lemma neg_inv_im (z : ℂ) : (-z⁻¹).im = z.im / normSq z := by simp [inv_im, neg_div]
lemma neg_inv_re (z : ℂ) : (-z⁻¹).re = -(z.re / normSq z) := by simp [inv_re]

lemma exp_logb {z : ℂ} (hz : z ≠ 0) : exp (logb z) = z := by
  rw [logb, exp_sub, exp_pi_mul_I, exp_log (by simpa using hz)]
  field_simp

lemma logb_re {z : ℂ} : (logb z).re = Real.log ‖z‖ := by
  simp [logb, log_re]

lemma norm_powb (s : ℝ) {z : ℂ} (hz : z ≠ 0) : ‖powb s z‖ = ‖z‖ ^ s := by
  rw [powb, norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hz)]
  simp [logb_re, mul_comm]

/-- Off the positive axis `logb` is holomorphic. -/
lemma logb_hasDerivAt {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 0) : HasDerivAt logb z⁻¹ z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hn : 0 < normSq z := normSq_pos.2 hz0
  have hs : -z⁻¹ ∈ slitPlane := by
    rw [mem_slitPlane_iff, neg_inv_im, neg_inv_re]
    rcases hz with h | h
    · exact Or.inr (div_ne_zero h hn.ne')
    · left; have := div_neg_of_neg_of_pos h hn; linarith
  have h1 : HasDerivAt (fun w : ℂ => -w⁻¹) ((z ^ 2)⁻¹) z :=
    (hasDerivAt_inv hz0).neg.congr_deriv (by simp)
  have h2 := (h1.clog hs).const_sub (Real.pi * I)
  refine h2.congr_deriv ?_
  field_simp

/-- Near the positive axis: upper side. -/
lemma logb_up {z : ℂ} (hr : 0 < z.re) (hi : 0 ≤ z.im) : logb z = log z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hr
  have hn : 0 < normSq z := normSq_pos.2 hz0
  have h1 : -z⁻¹ ≠ 0 := by simpa using hz0
  apply Complex.ext
  · rw [logb_re, log_re]
  · rw [logb]
    have h2 : (log (-z⁻¹)).im = Real.pi - z.arg := by
      rw [log_im]
      rcases hi.eq_or_lt with h | h
      · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [← h]
        rw [hz', arg_ofReal_of_nonneg hr.le]
        have : -((z.re : ℂ))⁻¹ = ((-(z.re)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [this, arg_ofReal_of_neg (by simpa using hr)]; ring
      · have : (z⁻¹).im < 0 := by
          have := neg_inv_im z
          have h3 := div_pos h hn
          rw [← this] at h3; simpa using h3
        rw [arg_neg_eq_arg_add_pi_of_im_neg this, arg_inv, ite_eq_right]
        · ring
        · intro h4
          have := arg_eq_pi_iff.1 h4
          linarith [this.1]
    simp [h2, log_im]

/-- Near the positive axis: lower side. -/
lemma logb_down {z : ℂ} (hr : 0 < z.re) (hi : z.im < 0) : logb z = log z + 2 * Real.pi * I := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hr
  have hn : 0 < normSq z := normSq_pos.2 hz0
  apply Complex.ext
  · rw [logb_re]; simp [log_re]
  · rw [logb]
    have h2 : (log (-z⁻¹)).im = -Real.pi - z.arg := by
      rw [log_im]
      have : 0 < (z⁻¹).im := by
        have := neg_inv_im z
        have h3 := div_neg_of_neg_of_pos hi hn
        rw [← this] at h3; simpa using h3
      rw [arg_neg_eq_arg_sub_pi_of_im_pos this, arg_inv, ite_eq_right]
      · ring
      · intro h4
        have := arg_eq_pi_iff.1 h4
        linarith [this.1]
    simp [h2, log_im]; ring

lemma powb_hasDerivAt (s : ℂ) {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 0) :
    HasDerivAt (powb s) (s * powb (s - 1) z) z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := ((logb_hasDerivAt hz).const_mul s).cexp
  refine h1.congr_deriv ?_
  have : exp (s * logb z) = powb (s - 1) z * z := by
    rw [powb]; nth_rewrite 3 [← exp_logb hz0]; rw [← exp_add]; ring_nf
  rw [this]; field_simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : JumpData V}

/-- Seen from above, the model is `exp (s log z) v` near the positive axis. -/
lemma tw_powb {s : ℂ} {v : V} (hv : D.c v = exp (2 * Real.pi * I * s) • v) {x : ℝ}
    (hx : D.M ≤ x) {z : ℂ} (hz : 0 < z.re) :
    tw D x (fun z => powb s z • v) z = exp (s * log z) • v := by
  by_cases hi : z.im < 0
  · rw [tw_down D (by simp) hi, ofReal_re, D.right x hx, powb, logb_down hz hi,
      LinearIsometryEquiv.symm_apply_eq, map_smul, hv, smul_smul, ← exp_add]
    congr 2; ring
  · rw [tw_up D (not_lt.1 hi), powb, logb_up hz (not_lt.1 hi)]

/-- The model is a holomorphic section outside the disc of radius `M`. -/
lemma holoAt_powb {s : ℂ} {v : V} (hv : D.c v = exp (2 * Real.pi * I * s) • v) {q : ℂ}
    (hq : D.M < ‖q‖) : HoloAt D (fun z => powb s z • v) q := by
  have hP : ∀ p ∈ D.P, q ≠ (p : ℂ) := by
    rintro p hp rfl
    rw [Complex.norm_real, Real.norm_eq_abs] at hq
    linarith [D.hP p hp]
  obtain ⟨r, hr, hg⟩ := exists_good hP
  have hq0 : 0 < ‖q‖ := D.hM.trans hq
  by_cases hi : q.im = 0
  · have hq' : q = (q.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [hq', Complex.norm_real, Real.norm_eq_abs] at hq
    have hball : ∀ z ∈ ball q (min r |q.re|), |z.re - q.re| < |q.re| := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      exact (abs_re_le_norm (z - q)).trans_lt (hz.trans_le (min_le_right _ _))
    have hpos : 0 < |q.re| := D.hM.trans hq
    refine ⟨min r |q.re|, lt_min hr hpos, hg.mono (min_le_left _ _), fun z hz => ?_⟩
    have hz1 := hball z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases lt_or_ge q.re 0 with h | h
    · rw [abs_of_neg h] at hz1 hq
      have hzr : z.re < 0 := by linarith [(abs_lt.1 hz1).2]
      have h1 : tw D q (fun z => powb s z • v) = fun z => powb s z • v := by
        funext w
        by_cases h2 : w.im < 0
        · rw [tw_down D hi h2, D.left _ (by linarith)]; rfl
        · rw [tw_up D (not_lt.1 h2)]
      rw [h1]
      exact (powb_hasDerivAt s (Or.inr hzr)).differentiableAt.smul_const v
    · rw [abs_of_nonneg h] at hz1 hq
      have hzr : 0 < z.re := by linarith [(abs_lt.1 hz1).1]
      have h1 : tw D q (fun z => powb s z • v) =ᶠ[𝓝 z] fun z => exp (s * log z) • v := by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hzr] with w hw
        rw [hq']; exact tw_powb hv hq.le hw
      refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
      have : DifferentiableAt ℂ log z := differentiableAt_log (Or.inl hzr)
      fun_prop
  · refine ⟨min r |q.im|, lt_min hr (abs_pos.2 hi), hg.mono (min_le_left _ _), fun z hz => ?_⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    rw [tw_nonreal D hi]
    refine (powb_hasDerivAt s (Or.inl fun h0 => ?_)).differentiableAt.smul_const v
    rw [mem_ball, dist_eq_norm] at hz
    have := (abs_im_le_norm (z - q)).trans_lt (hz.trans_le (min_le_right _ _))
    simp [h0] at this

/-- A smooth radial cutoff, 0 for `‖z‖ ≤ a` and 1 for `‖z‖ ≥ a + 1`. -/
noncomputable def cut (a : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((‖z‖ ^ 2 - a ^ 2) / ((a + 1) ^ 2 - a ^ 2))

lemma cut_contDiff (a : ℝ) : ContDiff ℝ ∞ (cut a) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

lemma cut_zero {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ ≤ a) : cut a z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by nlinarith))
  nlinarith [norm_nonneg z]

lemma cut_one {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : a + 1 ≤ ‖z‖) : cut a z = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).2 ?_)
  nlinarith

lemma cut_fderiv_eq_zero {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < a ∨ a + 1 < ‖z‖) :
    fderiv ℝ (cut a) z = 0 := by
  rcases hz with h | h
  · have : cut a =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
      exact cut_zero ha (le_of_lt hw)
    rw [this.fderiv_eq]; simp
  · have : cut a =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
      exact cut_one ha (le_of_lt hw)
    rw [this.fderiv_eq]; simp

lemma cut_fderiv_bound {a : ℝ} (ha : 0 < a) : ∃ C, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ (cut a) z‖ ≤ C := by
  have h1 : Continuous (fderiv ℝ (cut a)) := (cut_contDiff a).continuous_fderiv (by simp)
  have h2 : HasCompactSupport (fderiv ℝ (cut a)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (a + 1))
      fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hz (cut_fderiv_eq_zero ha (Or.inr (not_le.1 h)))
  obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support h2
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The truncated model. -/
noncomputable def Y0 (D : JumpData V) (s : ℂ) (v : V) (z : ℂ) : V :=
  cut (D.M + 1) z • powb s z • v

lemma tw_real_smul (q : ℂ) (a : ℂ → ℝ) (f : ℂ → V) (z : ℂ) :
    tw D q (fun z => a z • f z) z = a z • tw D q f z := by
  have h : ∀ (e : V ≃ₗᵢ[ℂ] V) (t : ℝ) (x : V), e (t • x) = t • e x := fun e t x => by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  simp only [tw]; split_ifs
  · exact h _ _ _
  · rfl

lemma Y0_contDiffAt {s : ℂ} {v : V} (hv : D.c v = exp (2 * Real.pi * I * s) • v) (q : ℂ) :
    ContDiffAt ℝ 2 (tw D q (Y0 D s v)) q := by
  have hM := D.hM
  have h0 : tw D q (Y0 D s v) = fun z => cut (D.M + 1) z • tw D q (fun z => powb s z • v) z := by
    funext z; exact tw_real_smul q _ _ z
  rw [h0]
  rcases lt_or_ge ‖q‖ (D.M + 1) with h | h
  · have : (fun z => cut (D.M + 1) z • tw D q (fun z => powb s z • v) z) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
      rw [cut_zero (by linarith) (le_of_lt hw), zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · obtain ⟨r, hr, -, hd⟩ := holoAt_powb hv (q := q) (by linarith)
    have h1 : ContDiffAt ℂ 2 (tw D q (fun z => powb s z • v)) q :=
      (hd.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds q hr)
    exact ((cut_contDiff _).contDiffAt.of_le (by simp)).smul (h1.restrict_scalars ℝ)

lemma Y0_dbar {s : ℂ} {v : V} {z : ℂ} (hz : z.im ≠ 0) :
    dbar (Y0 D s v) z = ((fderiv ℝ (cut (D.M + 1)) z 1 : ℂ) +
      I * (fderiv ℝ (cut (D.M + 1)) z I : ℂ)) • powb s z • v := by
  have h1 := ((powb_hasDerivAt s (Or.inl hz)).smul_const v).hasFDerivAt.restrictScalars ℝ
  have h2 := ((cut_contDiff (D.M + 1)).differentiable (by simp) z).hasFDerivAt.smul h1
  have h3 : fderiv ℝ (Y0 D s v) z = _ := h2.fderiv
  rw [dbar, ite_eq_right hz, h3]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  simp only [← Complex.coe_smul]
  have h4 : (I * I) • (((cut (D.M + 1) z : ℝ) : ℂ) • (s * powb (s - 1) z) • v) =
      -(((cut (D.M + 1) z : ℝ) : ℂ) • (s * powb (s - 1) z) • v) := by
    rw [I_mul_I, neg_one_smul]
  linear_combination (norm := module) h4

/-- **The holomorphic section with the prescribed jumps.** -/
theorem exists_good_section {s : ℝ} {v : V} (hv : D.c v = exp (2 * Real.pi * I * s) • v) :
    ∃ y : ℂ → V, (∀ q : ℂ, (∀ p ∈ D.P, q ≠ (p : ℂ)) → HoloAt D y q) ∧
      (∀ p ∈ D.P, ∀ ε, 0 < ε → ∃ ρ, 0 < ρ ∧ ∀ z : ℂ, z ≠ p → ‖z - p‖ < ρ → ‖y z‖ * ‖z - p‖ ≤ ε) ∧
      ∃ C R, 0 ≤ C ∧ D.M < R ∧ ∀ z : ℂ, R < ‖z‖ → ‖y z - powb s z • v‖ * ‖z‖ ≤ C := by
  have hM := D.hM
  obtain ⟨C₁, hC₁, hcut⟩ := cut_fderiv_bound (a := D.M + 1) (by linarith)
  -- the size of `dbar Y0`
  have hzero : ∀ z : ℂ, (‖z‖ < D.M + 1 ∨ D.M + 1 + 1 < ‖z‖) → dbar (Y0 D s v) z = 0 := by
    intro z hz
    by_cases hi : z.im = 0
    · simp [dbar, hi]
    · rw [Y0_dbar hi, cut_fderiv_eq_zero (by linarith) hz]; simp
  have hG : ∀ z, ‖dbar (Y0 D s v) z‖ ≤ (C₁ + C₁) * ((D.M + 2) ^ |s| * ‖v‖) := by
    intro z
    have hnn : 0 ≤ (C₁ + C₁) * ((D.M + 2) ^ |s| * ‖v‖) := by positivity
    by_cases hz : ‖z‖ < D.M + 1 ∨ D.M + 1 + 1 < ‖z‖
    · rw [hzero z hz, norm_zero]; exact hnn
    · push Not at hz
      by_cases hi : z.im = 0
      · simp only [dbar, hi, ite_true, norm_zero]; exact hnn
      · have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
        rw [Y0_dbar hi, norm_smul, norm_smul, norm_powb s hz0]
        have h1 : ∀ u : ℂ, ‖u‖ = 1 → ‖((fderiv ℝ (cut (D.M + 1)) z u : ℝ) : ℂ)‖ ≤ C₁ := by
          intro u hu
          rw [Complex.norm_real]
          simpa [hu] using (ContinuousLinearMap.le_opNorm _ u).trans
            (mul_le_mul_of_nonneg_right (hcut z) (norm_nonneg u))
        have h2 : ‖z‖ ^ s ≤ (D.M + 2) ^ |s| := by
          calc ‖z‖ ^ s ≤ ‖z‖ ^ |s| :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self s)
            _ ≤ _ := Real.rpow_le_rpow (norm_nonneg _) (by linarith) (abs_nonneg s)
        gcongr
        refine (norm_add_le _ _).trans (add_le_add (h1 1 (by simp)) ?_)
        rw [norm_mul, norm_I, one_mul]; exact h1 I (by simp)
  obtain ⟨w, hw, hloc⟩ := exists_holo (D := D) (Y0_contDiffAt hv) (b := D.M + 3) hG
    (fun z hz => hzero z (by
      by_contra hcon
      push Not at hcon
      exact hz ⟨by linarith, by linarith⟩))
  obtain ⟨y, hy, hae⟩ := exists_rep hloc
  refine ⟨y, hy, fun p hp ε hε => ?_, ?_⟩
  · refine small_near (ρ₀ := D.M - |p| + 1) hy hw (by linarith [D.hP p hp]) ?_ hε
    filter_upwards [hae] with z hz hzb
    rw [hz, Pi.add_apply, Y0, cut_zero (by linarith), zero_smul, zero_add]
    rw [mem_ball, dist_eq_norm] at hzb
    have := norm_sub_norm_le z (p : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  · obtain ⟨C, hC, h⟩ := decay (D := D) (y := y - fun z => powb s z • v) (w := w) (b := D.M + 2)
      (by linarith) (by linarith) (fun q hq => (hy q (by
        rintro p hp rfl
        rw [Complex.norm_real, Real.norm_eq_abs] at hq
        linarith [D.hP p hp])).sub (holoAt_powb hv (by linarith))) hw (by
        filter_upwards [hae] with z hz hzb
        rw [Pi.sub_apply, hz, Pi.add_apply, Y0, cut_one (by linarith) (by linarith), one_smul]
        abel)
    exact ⟨C, 2 * (D.M + 2), hC, by linarith, fun z hz => h z hz⟩

end CaseFree
