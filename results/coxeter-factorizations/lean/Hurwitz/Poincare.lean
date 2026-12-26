import Hurwitz.Sections

/-! The Poincaré inequality on circles around all the points. -/

open MeasureTheory Metric Set Filter Complex Topology
open scoped ContDiff ENNReal

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : JumpData V}

lemma circleMap_im (s θ : ℝ) : (circleMap 0 s θ).im = s * Real.sin θ := by
  simp [circleMap, Complex.exp_ofReal_mul_I_im]

/-- The continued branch along a circle, starting at the leftmost point. -/
noncomputable def branch (D : JumpData V) (φ : ℂ → V) (s : ℝ) (θ : ℝ) : V :=
  if θ < 0 then φ (circleMap 0 s θ) else D.c (φ (circleMap 0 s θ))

lemma branch_neg (φ : ℂ → V) (s : ℝ) {θ : ℝ} (h : θ < 0) :
    branch D φ s θ = φ (circleMap 0 s θ) := by simp [branch, h]

lemma branch_nonneg (φ : ℂ → V) (s : ℝ) {θ : ℝ} (h : 0 ≤ θ) :
    branch D φ s θ = D.c (φ (circleMap 0 s θ)) := by simp [branch, not_lt.2 h]

lemma norm_branch (φ : ℂ → V) (s θ : ℝ) : ‖branch D φ s θ‖ = ‖φ (circleMap 0 s θ)‖ := by
  unfold branch; split_ifs <;> simp

lemma im_neg_of {s θ : ℝ} (hs : 0 < s) (h1 : -Real.pi < θ) (h2 : θ < 0) :
    (circleMap 0 s θ).im < 0 := by
  rw [circleMap_im]; exact mul_neg_of_pos_of_neg hs (Real.sin_neg_of_neg_of_neg_pi_lt h2 h1)

lemma im_nonneg_of {s θ : ℝ} (hs : 0 < s) (h1 : 0 ≤ θ) (h2 : θ ≤ Real.pi) :
    0 ≤ (circleMap 0 s θ).im := by
  rw [circleMap_im]; exact mul_nonneg hs.le (Real.sin_nonneg_of_nonneg_of_le_pi h1 h2)

lemma branch_continuousOn {φ : ℂ → V} (h : φ ∈ Sec D) {s : ℝ} (hs : D.M ≤ s) :
    ContinuousOn (branch D φ s) (Icc (-Real.pi) Real.pi) := by
  have hs0 : 0 < s := D.hM.trans_le hs
  have hpi := Real.pi_pos
  have hc : Continuous (circleMap 0 s) := continuous_circleMap 0 s
  have hcc : Continuous (D.c : V → V) := D.c.continuous
  intro θ hθ
  -- compare with the twisted function at the point of the circle
  have htw : ∀ q, q = circleMap 0 s θ → ContinuousAt (fun t => tw D q φ (circleMap 0 s t)) θ := by
    rintro q rfl
    exact ContinuousAt.comp (g := tw D (circleMap 0 s θ) φ) (h.2.2 _).continuousAt hc.continuousAt
  rcases lt_trichotomy θ 0 with h0 | h0 | h0
  · rcases eq_or_lt_of_le hθ.1 with h1 | h1
    · -- the left end
      have hq : circleMap 0 s θ = ((-s : ℝ) : ℂ) := by
        rw [← h1]; simp [circleMap, Complex.exp_neg, Complex.exp_pi_mul_I]
      have hJ : D.J (-s) = 1 := D.left _ (by linarith)
      refine ((htw _ hq.symm).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h0)]
          with t ht ht0
        rcases eq_or_lt_of_le ht.1 with h2 | h2
        · have : circleMap 0 s t = ((-s : ℝ) : ℂ) := by rw [← h2, h1, hq]
          rw [branch_neg _ _ ht0, tw_up D (by rw [this]; simp)]
        · rw [branch_neg _ _ ht0, tw_down D (by simp) (im_neg_of hs0 h2 ht0)]
          simp only [ofReal_re, hJ]; rfl
      · rw [branch_neg _ _ h0, tw_up D (by rw [hq]; simp)]
    · have him := im_neg_of hs0 h1 h0
      have h2 : ContinuousAt (fun t => φ (circleMap 0 s t)) θ :=
        ContinuousAt.comp (g := φ) (Sec.contDiffAt h him.ne).continuousAt hc.continuousAt
      refine (h2.congr ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds h0] with t ht; exact (branch_neg _ _ ht).symm
  · have hq : circleMap 0 s θ = ((s : ℝ) : ℂ) := by rw [h0]; simp [circleMap]
    have hJ : D.J s = D.c := D.right _ hs
    have h2 := hcc.continuousAt.comp (htw _ hq.symm)
    refine (h2.congr ?_).continuousWithinAt
    have h3 : Ioo (-Real.pi) Real.pi ∈ 𝓝 θ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [h3] with t ht
    simp only [Function.comp]
    by_cases ht0 : t < 0
    · rw [branch_neg _ _ ht0, tw_down D (by simp) (im_neg_of hs0 ht.1 ht0)]
      simp only [ofReal_re, hJ]; simp
    · rw [branch_nonneg _ _ (not_lt.1 ht0), tw_up D (im_nonneg_of hs0 (not_lt.1 ht0) ht.2.le)]
  · have h2 : ContinuousWithinAt (fun t => D.c (φ (circleMap 0 s t))) (Icc 0 Real.pi) θ := by
      refine hcc.continuousAt.comp_continuousWithinAt ?_
      exact (Sec.continuousOn_up h _ (im_nonneg_of hs0 h0.le hθ.2)).comp
        hc.continuousWithinAt (fun t ht => im_nonneg_of hs0 ht.1 ht.2)
    have h3 : Icc (-Real.pi) Real.pi ∩ Ioi 0 ⊆ Icc 0 Real.pi := fun t ht => ⟨ht.2.le, ht.1.2⟩
    have h4 := (h2.mono h3).congr (g := branch D φ s)
      (fun t ht => branch_nonneg _ _ (le_of_lt ht.2)) (branch_nonneg _ _ h0.le)
    exact (continuousWithinAt_inter (Ioi_mem_nhds h0)).1 h4

lemma branch_hasDerivAt {φ : ℂ → V} (h : φ ∈ Sec D) {s : ℝ} (hs : D.M ≤ s) {θ : ℝ}
    (h1 : θ ∈ Ioo (-Real.pi) Real.pi) (h0 : θ ≠ 0) :
    DifferentiableAt ℝ (branch D φ s) θ ∧
      ‖deriv (branch D φ s) θ‖ ≤ s * ‖fderiv ℝ φ (circleMap 0 s θ)‖ := by
  have hs0 : 0 < s := D.hM.trans_le hs
  have hγ : HasDerivAt (circleMap 0 s) (circleMap 0 s θ * I) θ := hasDerivAt_circleMap 0 s θ
  have hn : ‖circleMap 0 s θ * I‖ = s := by simp [circleMap, abs_of_pos hs0]
  have hne : (circleMap 0 s θ).im ≠ 0 := by
    rcases lt_or_gt_of_ne h0 with h2 | h2
    · exact (im_neg_of hs0 h1.1 h2).ne
    · rw [circleMap_im]; exact (mul_pos hs0 (Real.sin_pos_of_pos_of_lt_pi h2 h1.2)).ne'
  have hφ : HasFDerivAt φ (fderiv ℝ φ (circleMap 0 s θ)) (circleMap 0 s θ) :=
    ((Sec.contDiffAt h hne).differentiableAt (by norm_num)).hasFDerivAt
  have hd := hφ.comp_hasDerivAt θ hγ
  have hb : ‖fderiv ℝ φ (circleMap 0 s θ) (circleMap 0 s θ * I)‖ ≤
      s * ‖fderiv ℝ φ (circleMap 0 s θ)‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hn, mul_comm]
  rcases lt_or_gt_of_ne h0 with h2 | h2
  · have h3 : branch D φ s =ᶠ[𝓝 θ] φ ∘ circleMap 0 s := by
      filter_upwards [Iio_mem_nhds h2] with t ht; exact branch_neg _ _ ht
    have h4 := hd.congr_of_eventuallyEq h3
    exact ⟨h4.differentiableAt, by rw [h4.deriv]; exact hb⟩
  · let e : V ≃L[ℝ] V := D.c.toContinuousLinearEquiv.restrictScalars ℝ
    have h3 : branch D φ s =ᶠ[𝓝 θ] fun t => e ((φ ∘ circleMap 0 s) t) := by
      filter_upwards [Ioi_mem_nhds h2] with t ht; exact branch_nonneg _ _ (le_of_lt ht)
    have h4 := (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hd).congr_of_eventuallyEq h3
    refine ⟨h4.differentiableAt, ?_⟩
    rw [h4.deriv]
    have h5 : ∀ x, ‖e x‖ = ‖x‖ := fun x => D.c.norm_map x
    exact (h5 _).le.trans hb

/-- Pointwise bound on a circle by the integral of the derivative along it. -/
lemma circle_bound {φ : ℂ → V} (h : φ ∈ Sec D) {s : ℝ} (hs : D.M ≤ s) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    ‖φ (circleMap 0 s θ)‖ₑ ≤ ENNReal.ofReal (D.K + 1) *
      ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal s * ‖fderiv ℝ φ (circleMap 0 s t)‖ₑ := by
  have hs0 : 0 < s := D.hM.trans_le hs
  have hpi := Real.pi_pos
  set a := branch D φ s with ha
  set S := ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal s * ‖fderiv ℝ φ (circleMap 0 s t)‖ₑ
  obtain ⟨B, hB0, -, hB⟩ := Sec.exists_bound h
  have hbd : ∀ᵐ t ∂(volume.restrict (Ioo (-Real.pi) Real.pi)), ‖deriv a t‖ ≤ s * B := by
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h0] with t ht ht0
    refine (branch_hasDerivAt h hs ht ht0).2.trans (mul_le_mul_of_nonneg_left (hB _ ?_) hs0.le)
    rw [circleMap_im]
    refine mul_ne_zero hs0.ne' fun h3 => ht0 ?_
    exact (Real.sin_eq_zero_iff_of_lt_of_lt ht.1 ht.2).1 h3
  have hint : IntegrableOn (deriv a) (Ioo (-Real.pi) Real.pi) := by
    borelize V
    exact Measure.integrableOn_of_bounded (M := s * B) (by simp)
      (measurable_deriv a).aestronglyMeasurable hbd
  have key : ∀ t ∈ Icc (-Real.pi) Real.pi, ‖a t - a (-Real.pi)‖ₑ ≤ S := by
    intro t ht
    have h1 : ∫ x in (-Real.pi)..t, deriv a x = a t - a (-Real.pi) := by
      refine integral_eq_of_hasDerivAt_off_countable_of_le a (deriv a) ht.1
        (countable_singleton 0) ((branch_continuousOn h hs).mono (Icc_subset_Icc_right ht.2)) ?_ ?_
      · intro x hx
        exact (branch_hasDerivAt h hs ⟨hx.1.1, hx.1.2.trans_le ht.2⟩ hx.2).1.hasDerivAt
      · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
        exact hint.mono_set (Ioo_subset_Ioo_right ht.2)
    rw [← h1, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (lintegral_mono_set (Ioo_subset_Ioo_right ht.2)).trans ?_
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h0] with x hx hx0
    have h2 := (branch_hasDerivAt h hs hx hx0).2
    rw [← ofReal_norm, ← ofReal_norm (fderiv ℝ φ _), ← ENNReal.ofReal_mul hs0.le]
    exact ENNReal.ofReal_le_ofReal h2
  -- the two ends
  have e1 : a (-Real.pi) = φ (-(s : ℂ)) := by
    rw [ha, branch_neg _ _ (by linarith)]; congr 1
    simp [circleMap, Complex.exp_neg, Complex.exp_pi_mul_I]
  have e2 : a Real.pi = D.c (φ (-(s : ℂ))) := by
    rw [ha, branch_nonneg _ _ (by linarith)]; congr 2
    simp [circleMap, Complex.exp_pi_mul_I]
  have h3 : ‖φ (-(s : ℂ))‖ₑ ≤ ENNReal.ofReal D.K * S := by
    have h4 := key Real.pi ⟨by linarith, le_rfl⟩
    rw [e1, e2] at h4
    calc ‖φ (-(s : ℂ))‖ₑ ≤ ENNReal.ofReal (D.K * ‖D.c (φ (-(s : ℂ))) - φ (-(s : ℂ))‖) := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (D.gap _)
      _ = ENNReal.ofReal D.K * ‖D.c (φ (-(s : ℂ))) - φ (-(s : ℂ))‖ₑ := by
          rw [ENNReal.ofReal_mul D.hK, ofReal_norm]
      _ ≤ _ := by gcongr
  have h5 := key θ (Ioo_subset_Icc_self hθ)
  calc ‖φ (circleMap 0 s θ)‖ₑ = ‖a θ‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ha, norm_branch]
    _ = ‖(a θ - a (-Real.pi)) + a (-Real.pi)‖ₑ := by rw [sub_add_cancel]
    _ ≤ ‖a θ - a (-Real.pi)‖ₑ + ‖a (-Real.pi)‖ₑ := enorm_add_le _ _
    _ ≤ S + ENNReal.ofReal D.K * S := by rw [e1] at h5 ⊢; gcongr
    _ = _ := by
      rw [ENNReal.ofReal_add D.hK zero_le_one, ENNReal.ofReal_one, add_mul, one_mul, add_comm]

/-- The annulus `M < |z| < M'`. -/
def annulus (a b : ℝ) : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}

lemma measurableSet_annulus (a b : ℝ) : MeasurableSet (annulus a b) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

lemma lintegral_annulus {a b : ℝ} (ha : 0 < a) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in annulus a b, f z =
      ∫⁻ s in Ioo a b, ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal s * f (circleMap 0 s t) := by
  rw [← lintegral_indicator (measurableSet_annulus a b),
    ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have hm : Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
    have : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
      simp only [Complex.polarCoord_symm_apply]; fun_prop
    exact this.measurable
  have hm2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      (annulus a b).indicator f (Complex.polarCoord.symm p) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul
      ((hf.indicator (measurableSet_annulus a b)).comp hm)
  rw [lintegral_prod _ hm2.aemeasurable]
  have hsub : Ioo a b ⊆ Ioi 0 := fun x hx => ha.trans hx.1
  have hpt : ∀ s t : ℝ, Complex.polarCoord.symm (s, t) = circleMap 0 s t := by
    intro s t; rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]; push_cast; ring
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioo a b
  · rw [indicator_of_mem hs, indicator_of_mem (hsub hs)]
    refine lintegral_congr fun t => ?_
    have h1 : circleMap 0 s t ∈ annulus a b := by
      have : ‖circleMap 0 s t‖ = s := by simp [circleMap, abs_of_pos (ha.trans hs.1)]
      simp only [annulus, mem_ofPred_eq, this]; exact hs
    simp only [hpt, indicator_of_mem h1, smul_eq_mul]
  · rw [indicator_of_notMem hs]
    by_cases hs0 : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs0]
      have h1 : ∀ t, circleMap 0 s t ∉ annulus a b := by
        intro t ht
        have : ‖circleMap 0 s t‖ = s := by simp [circleMap, abs_of_pos (mem_Ioi.1 hs0)]
        simp only [annulus, mem_ofPred_eq, this] at ht; exact hs ht
      simp [hpt, h1]
    · rw [indicator_of_notMem hs0]

/-- **Poincaré inequality** on an annulus around all the points. -/
theorem poincare {b : ℝ} {φ : ℂ → V} (h : φ ∈ Sec D) :
    ∫⁻ z in annulus D.M b, ‖φ z‖ₑ ≤
      ENNReal.ofReal (2 * Real.pi * (D.K + 1) * b) *
        ∫⁻ z in annulus D.M b, ‖fderiv ℝ φ z‖ₑ := by
  have hm1 : Measurable fun z => ‖φ z‖ₑ := (Sec.stronglyMeasurable h).enorm
  have hm2 : Measurable fun z => ‖fderiv ℝ φ z‖ₑ := (measurable_fderiv ℝ φ).enorm
  rw [lintegral_annulus D.hM hm1, lintegral_annulus D.hM hm2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have hs0 : 0 < s := D.hM.trans hs.1
  set S := ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal s * ‖fderiv ℝ φ (circleMap 0 s t)‖ₑ
  calc ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal s * ‖φ (circleMap 0 s t)‖ₑ
      ≤ ∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal s * (ENNReal.ofReal (D.K + 1) * S) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        gcongr; exact circle_bound h hs.1.le ht
    _ = ENNReal.ofReal s * (ENNReal.ofReal (D.K + 1) * S) * ENNReal.ofReal (2 * Real.pi) := by
        rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
    _ ≤ ENNReal.ofReal b * (ENNReal.ofReal (D.K + 1) * S) * ENNReal.ofReal (2 * Real.pi) := by
        gcongr; exact hs.2.le
    _ = _ := by
        have hK1 : 0 ≤ D.K + 1 := by linarith [D.hK]
        have h2pi : 0 ≤ 2 * Real.pi := by positivity
        rw [ENNReal.ofReal_mul (mul_nonneg h2pi hK1), ENNReal.ofReal_mul h2pi]
        ring

end CaseFree
