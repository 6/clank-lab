import Hurwitz.Local

/-! The weak solution is holomorphic in every local trivialization. -/

open MeasureTheory Metric Set Filter Complex Topology
open scoped ContDiff ENNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : JumpData V}

/-- `x ↦ ⟪x, e⟫` as a real linear map. -/
noncomputable def pairR (e : V) : V →L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((innerSL ℂ e).restrictScalars ℝ)

lemma pairR_apply (e x : V) : pairR e x = ⟪x, e⟫_ℂ := by
  change conj ⟪e, x⟫_ℂ = _; exact inner_conj_symm x e

lemma smul_const_contDiff {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (e : V) :
    ContDiff ℝ 2 fun z => η z • e := (hη.of_le (by simp)).smul contDiff_const

lemma tsupport_smul_const (η : ℂ → ℝ) (e : V) : tsupport (fun z => η z • e) ⊆ tsupport η :=
  closure_mono fun z hz h0 => hz (by simp [h0])

lemma fderiv_smul_const' {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (e : V) (z v : ℂ) :
    fderiv ℝ (fun z => η z • e) z v = fderiv ℝ η z v • e := by
  rw [fderiv_smul_const (hη.differentiable (by simp) z)]; rfl

/-- Pairing against the derivative of a localized test section. -/
lemma inner_fderiv_untw (q : ℂ) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (e : V) (u : ℂ → V) {z : ℂ}
    (hz : z.im ≠ 0) (v : ℂ) :
    ⟪u z, fderiv ℝ (untw D q fun w => η w • e) z v⟫_ℂ = fderiv ℝ η z v • ⟪tw D q u z, e⟫_ℂ := by
  rw [fderiv_untw q hz, inner_untw, fderiv_smul_const' hη, inner_smul_right_eq_smul]

/-- The curl identity. -/
lemma curl_eq {q : ℂ} {r : ℝ} (hg : Good D q r) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ ball q r) (e : V) {φ : ℂ → V} (hφ : φ ∈ Sec D) :
    (∫ z, ⟪fderiv ℝ φ z 1, fderiv ℝ (untw D q fun w => η w • e) z I⟫_ℂ) =
      ∫ z, ⟪fderiv ℝ φ z I, fderiv ℝ (untw D q fun w => η w • e) z 1⟫_ℂ := by
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall q r).of_isClosed_subset (isClosed_tsupport η)
      (hs.trans ball_subset_closedBall)
  have hC : ∀ w ∈ ball q r, ContDiffAt ℝ 2 (tw D q φ) w := fun w hw =>
    tw_contDiffAt hg (fun w _ => hφ.2.2 w) hw
  have e1 : ∀ u v : ℂ, ∫ z, ⟪fderiv ℝ φ z u, fderiv ℝ (untw D q fun w => η w • e) z v⟫_ℂ =
      ∫ z, fderiv ℝ η z v • pairR e (fderiv ℝ (tw D q φ) z u) := by
    intro u v
    refine integral_congr_ae ?_
    filter_upwards [ae_im_ne] with z hz
    rw [inner_fderiv_untw q hη e (fun z => fderiv ℝ φ z u) hz, pairR_apply, fderiv_tw q hz]
  have hd : ∀ w ∈ ball q r, ∀ u, ContDiffAt ℝ 1 (fun z => pairR e (fderiv ℝ (tw D q φ) z u)) w :=
    fun w hw u => (pairR e).contDiff.contDiffAt.comp w
      (((hC w hw).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  have hdd : ∀ w ∈ ball q r, ∀ u v,
      fderiv ℝ (fun z => pairR e (fderiv ℝ (tw D q φ) z u)) w v =
        pairR e (fderiv ℝ (fderiv ℝ (tw D q φ)) w v u) := by
    intro w hw u v
    have h1 : HasFDerivAt (fderiv ℝ (tw D q φ)) (fderiv ℝ (fderiv ℝ (tw D q φ)) w) w :=
      (((hC w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 := (pairR e).hasFDerivAt.comp w (h1.clm_apply (hasFDerivAt_const u w))
    have h3 := h2.fderiv
    change fderiv ℝ ((pairR e) ∘ fun z => fderiv ℝ (tw D q φ) z u) w v = _
    rw [h3]; simp
  rw [e1, e1, ibp hη hηc hs (fun w hw => hd w hw 1), ibp hη hηc hs (fun w hw => hd w hw I)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ball q r
  · have hsym : IsSymmSndFDerivAt ℝ (tw D q φ) z :=
      (hC z hz).isSymmSndFDerivAt (by simp)
    simp only [hdd z hz]; rw [hsym.eq I 1]
  · have : η z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hs h)
    simp [this]

/-- The curl identity passes to the closure of the gradients. -/
lemma curl_closure {q : ℂ} {r : ℝ} (hg : Good D q r) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ ball q r) (e : V) {w : HS V}
    (hw : w ∈ (LinearMap.range (grad D)).topologicalClosure) :
    (∫ z, ⟪w.fst z, fderiv ℝ (untw D q fun w => η w • e) z I⟫_ℂ) =
      ∫ z, ⟪w.snd z, fderiv ℝ (untw D q fun w => η w • e) z 1⟫_ℂ := by
  let ψ : Sec D := ⟨untw D q fun w => η w • e,
    untw_mem hg (smul_const_contDiff hη e) ((tsupport_smul_const η e).trans hs)⟩
  let S : HS V := WithLp.toLp 2 (dirDeriv D I norm_I' ψ, -dirDeriv D 1 norm_one' ψ)
  have hS : ∀ u : HS V, ⟪u, S⟫_ℂ = (∫ z, ⟪u.fst z, fderiv ℝ (ψ : ℂ → V) z I⟫_ℂ) -
      ∫ z, ⟪u.snd z, fderiv ℝ (ψ : ℂ → V) z 1⟫_ℂ := by
    intro u
    rw [WithLp.prod_inner_apply]
    change ⟪u.fst, dirDeriv D I norm_I' ψ⟫_ℂ + ⟪u.snd, -dirDeriv D 1 norm_one' ψ⟫_ℂ = _
    rw [inner_neg_right, ← sub_eq_add_neg, L2.inner_def, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [dirDeriv_coe I norm_I' ψ] with z hz; rw [hz]
    · refine integral_congr_ae ?_
      filter_upwards [dirDeriv_coe 1 norm_one' ψ] with z hz; rw [hz]
  have hcl : IsClosed {u : HS V | ⟪u, S⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : (LinearMap.range (grad D) : Set (HS V)) ⊆ {u : HS V | ⟪u, S⟫_ℂ = 0} := by
    rintro _ ⟨φ, rfl⟩
    change ⟪grad D φ, S⟫_ℂ = 0
    rw [hS, sub_eq_zero]
    have h1 := curl_eq hg hη hs e φ.2
    have a1 : ∀ᵐ z, (grad D φ).fst z = fderiv ℝ (φ : ℂ → V) z 1 := dirDeriv_coe 1 norm_one' φ
    have a2 : ∀ᵐ z, (grad D φ).snd z = fderiv ℝ (φ : ℂ → V) z I := dirDeriv_coe I norm_I' φ
    refine Eq.trans (integral_congr_ae ?_) (h1.trans (integral_congr_ae ?_))
    · filter_upwards [a1] with z hz; rw [hz]
    · filter_upwards [a2] with z hz; rw [hz]
  have h0 : ⟪w, S⟫_ℂ = 0 := closure_minimal hsub hcl hw
  rw [hS, sub_eq_zero] at h0; exact h0

lemma tw_aesm (q : ℂ) {f : ℂ → V} (h1 : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (tw D q f) volume := by
  classical
  have hS : MeasurableSet {z : ℂ | q.im = 0 ∧ z.im < 0} :=
    (MeasurableSet.const _).inter (measurableSet_lt measurable_im measurable_const)
  have h2 : AEStronglyMeasurable (fun z => (D.J q.re).symm (f z)) volume :=
    (D.J q.re).symm.continuous.comp_aestronglyMeasurable h1
  have h3 := (h2.restrict (s := {z : ℂ | q.im = 0 ∧ z.im < 0})).piecewise hS h1.restrict
  refine h3.congr (Eventually.of_forall fun z => ?_)
  simp only [Set.piecewise, tw]
  by_cases h : q.im = 0 ∧ z.im < 0
  · rw [ite_eq_left h, ite_eq_left (show z ∈ {z : ℂ | q.im = 0 ∧ z.im < 0} from h)]
  · rw [ite_eq_right h, ite_eq_right (show z ∉ {z : ℂ | q.im = 0 ∧ z.im < 0} from h)]

lemma tw_memLp (q : ℂ) {f : ℂ → V} (hf : MemLp f 2) : MemLp (tw D q f) 2 := by
  have hm : AEStronglyMeasurable (tw D q f) volume := tw_aesm q hf.aestronglyMeasurable
  exact hf.congr_norm hm (Eventually.of_forall fun z => (norm_tw D q z f).symm)

lemma int_combo {a b c d e f : ℂ → V} (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (hd : Integrable d) (he : Integrable e) (hf : Integrable f) :
    ∫ z, ((a z + I • b z) + ((c z + d z) + I • (e z - f z))) =
      ((∫ z, a z) + I • ∫ z, b z) + (((∫ z, c z) + ∫ z, d z) +
        I • ((∫ z, e z) - ∫ z, f z)) := by
  have h1 : Integrable fun z => I • b z := hb.smul I
  have h2 : Integrable fun z => I • (e z - f z) := (he.sub hf).smul I
  have h3 : Integrable fun z => a z + I • b z := ha.add h1
  have h4 : Integrable fun z => c z + d z := hc.add hd
  have h5 : Integrable fun z => (c z + d z) + I • (e z - f z) := h4.add h2
  rw [integral_add h3 h5, integral_add ha h1, integral_add h4 h2, integral_add hc hd,
    integral_smul, integral_smul, integral_sub he hf]

/-- `(∂₁ + i ∂₂) f`, set to zero on the axis. -/
noncomputable def dbar (f : ℂ → V) : ℂ → V := fun z =>
  if z.im = 0 then 0 else fderiv ℝ f z 1 + I • fderiv ℝ f z I

/-- **Existence**: a smooth section whose `∂̄` is bounded and supported in the annulus can be
corrected by an `L²` function to a holomorphic section. -/
theorem exists_holo {Y : ℂ → V} (hY : ∀ q, ContDiffAt ℝ 2 (tw D q Y) q) {b G : ℝ}
    (hG : ∀ z, ‖dbar Y z‖ ≤ G) (hsup : ∀ z, z ∉ annulus D.M b → dbar Y z = 0) :
    ∃ w : ℂ → V, MemLp w 2 ∧ ∀ q : ℂ, (∀ p ∈ D.P, q ≠ (p : ℂ)) → ∃ r, 0 < r ∧ Good D q r ∧
      ∃ h : ℂ → V, DifferentiableOn ℂ h (ball q r) ∧
        ∀ᵐ z, z ∈ ball q r → tw D q (Y + w) z = h z := by
  have hgm : AEStronglyMeasurable (dbar Y) volume := by
    have h1 : StronglyMeasurable fun z => fderiv ℝ Y z 1 + I • fderiv ℝ Y z I :=
      (stronglyMeasurable_fderiv_apply Y 1).add
        ((stronglyMeasurable_fderiv_apply Y I).const_smul I)
    refine h1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_im_ne] with z hz; simp [dbar, hz]
  obtain ⟨w, hwcl, hw⟩ := exists_weak hgm hG hsup
  have m1 : MemLp (w.fst : ℂ → V) 2 := Lp.memLp w.fst
  have m2 : MemLp (w.snd : ℂ → V) 2 := Lp.memLp w.snd
  let u : ℂ → V := fun z => w.fst z - I • w.snd z
  have hu : MemLp u 2 := m1.sub (m2.const_smul I)
  refine ⟨u, hu, fun q hq => ?_⟩
  obtain ⟨r, hr, hg⟩ := exists_good hq
  have hg4 : Good D q (r / 4) := fun x hx => hg x (ball_subset_ball (by linarith) hx)
  suffices hweak : WeaklyHolo (tw D q (Y + u)) (ball q r) by
    have hC : ∀ z ∈ ball q r, ContDiffAt ℝ 2 (tw D q Y) z := fun z hz =>
      tw_contDiffAt hg (fun w _ => hY w) hz
    -- truncate to get a globally locally integrable function
    let B := closedBall q (r / 2)
    have hBr : B ⊆ ball q r := closedBall_subset_ball (by linarith)
    have hli : LocallyIntegrable (B.indicator (tw D q (Y + u))) := by
      refine Integrable.locallyIntegrable ?_
      rw [integrable_indicator_iff measurableSet_closedBall, tw_add]
      refine IntegrableOn.add ?_ ?_
      · exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
          fun z hz => (hC z (hBr hz)).continuousAt.continuousWithinAt
      · exact ((tw_memLp q hu).locallyIntegrable (by norm_num)).integrableOn_isCompact
          (isCompact_closedBall _ _)
    have hw2 : WeaklyHolo (B.indicator (tw D q (Y + u))) (ball q (r / 2)) := by
      intro ψ h1 h2 h3
      rw [← hweak ψ h1 h2 (h3.trans (ball_subset_ball (by linarith)))]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ B
      · simp only [indicator_of_mem hz]
      · have h4 : z ∉ tsupport ψ := fun h => hz (ball_subset_closedBall (h3 h))
        have h5 : fderiv ℝ ψ z = 0 := by
          by_contra hne; exact h4 (support_fderiv_subset ℝ hne)
        simp [h5]
    obtain ⟨h, h1, h2⟩ := weyl hli (by linarith) hw2
    refine ⟨r / 2 / 4, by linarith, fun x hx => hg x (ball_subset_ball (by linarith) hx), h, h1, ?_⟩
    filter_upwards [h2] with z hz hzb
    rw [← hz hzb, indicator_of_mem]
    exact ball_subset_closedBall (ball_subset_ball (by linarith) hzb)
  intro η hη hηc hs
  have hC : ∀ z ∈ ball q r, ContDiffAt ℝ 1 (tw D q Y) z := fun z hz =>
    (tw_contDiffAt hg (fun w _ => hY w) hz).of_le (by norm_num)
  have hdc : ∀ v, Continuous fun z => fderiv ℝ η z v := fun v =>
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : ∀ v, HasCompactSupport fun z => fderiv ℝ η z v := fun v => hηc.fderiv_apply (𝕜 := ℝ) v
  have hiL : ∀ {f : ℂ → V}, MemLp f 2 → ∀ v, Integrable fun z => fderiv ℝ η z v • tw D q f z :=
    fun hf v => ((tw_memLp q hf).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (hdc v) (hds v)
  -- the smooth part
  have hiY : ∀ v, Integrable fun z => fderiv ℝ η z v • tw D q Y z := by
    intro v
    refine Continuous.integrable_of_hasCompactSupport ?_ (hds v).smul_right
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport η
    · exact (hdc v).continuousAt.smul (hC z (hs hz)).continuousAt
    · have h1 : z ∉ tsupport fun z => fderiv ℝ η z v :=
        fun h => hz (tsupport_fderiv_apply_subset ℝ v h)
      refine (continuousAt_const (y := (0 : V))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with w hw
      have : fderiv ℝ η w v = 0 := hw
      rw [this, zero_smul]
  have hid : ∀ a : ℂ → V, ∀ v : ℂ, Integrable (fun z => fderiv ℝ η z v • tw D q a z) → ∀ e : V,
      ⟪∫ z, fderiv ℝ η z v • tw D q a z, e⟫_ℂ =
        ∫ z, ⟪a z, fderiv ℝ (untw D q fun w => η w • e) z v⟫_ℂ := by
    intro a v hi e
    rw [← pairR_apply, ← (pairR e).integral_comp_comm hi]
    refine integral_congr_ae ?_
    filter_upwards [ae_im_ne] with z hz
    rw [inner_fderiv_untw q hη e a hz, map_smul, pairR_apply]
  -- the curl identity
  have hcurl : ∫ z, fderiv ℝ η z I • tw D q w.fst z = ∫ z, fderiv ℝ η z 1 • tw D q w.snd z := by
    refine ext_inner_right ℂ fun e => ?_
    rw [hid _ _ (hiL m1 I), hid _ _ (hiL m2 1)]
    exact curl_closure hg hη hs e hwcl
  -- the weak equation
  have hiG : Integrable fun z => η z • tw D q (dbar Y) z := by
    have hm : AEStronglyMeasurable (tw D q (dbar Y)) volume := tw_aesm q hgm
    refine memLp_one_iff_integrable.1 ?_
    refine hηc.smul_right.memLp_of_bound (hη.continuous.aestronglyMeasurable.smul hm)
      ((⨆ z, ‖η z‖) * G) (Eventually.of_forall fun z => ?_)
    change ‖η z • tw D q (dbar Y) z‖ ≤ _
    rw [norm_smul]
    have hb : BddAbove (range fun z => ‖η z‖) :=
      (hη.continuous.norm).bddAbove_range_of_hasCompactSupport hηc.norm
    exact mul_le_mul (le_ciSup hb z) ((norm_tw D q z _).le.trans (hG z)) (norm_nonneg _)
      (Real.iSup_nonneg fun _ => norm_nonneg _)
  have hweq : (∫ z, fderiv ℝ η z 1 • tw D q w.fst z) + ∫ z, fderiv ℝ η z I • tw D q w.snd z =
      ∫ z, η z • tw D q (dbar Y) z := by
    refine ext_inner_right ℂ fun e => ?_
    let ψ : Sec D := ⟨untw D q fun w => η w • e,
      untw_mem hg (smul_const_contDiff hη e) ((tsupport_smul_const η e).trans hs)⟩
    have h1 := hw ψ
    rw [inner_grad] at h1
    rw [inner_add_left, hid _ _ (hiL m1 1), hid _ _ (hiL m2 I)]
    refine h1.trans ?_
    rw [← pairR_apply, ← (pairR e).integral_comp_comm hiG]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change ⟪dbar Y z, untw D q (fun w => η w • e) z⟫_ℂ = _
    simp only [inner_untw, map_smul, pairR_apply, inner_smul_right_eq_smul]
  -- the smooth part
  have hs1 : ∀ v, ∫ z, fderiv ℝ η z v • tw D q Y z = -∫ z, η z • fderiv ℝ (tw D q Y) z v :=
    fun v => ibp hη hηc hs hC v
  have hiD : ∀ v, Integrable fun z => η z • fderiv ℝ (tw D q Y) z v := by
    intro v
    refine Continuous.integrable_of_hasCompactSupport ?_ hηc.smul_right
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport η
    · exact hη.continuous.continuousAt.smul
        ((((hC z (hs hz)).fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply
          continuousAt_const)
    · refine (continuousAt_const (y := (0 : V))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
      rw [hw]; simp
  have hsm : (∫ z, η z • fderiv ℝ (tw D q Y) z 1) + I • ∫ z, η z • fderiv ℝ (tw D q Y) z I =
      ∫ z, η z • tw D q (dbar Y) z := by
    rw [← integral_smul]
    refine (integral_add (hiD 1) ((hiD I).smul I)).symm.trans ?_
    refine integral_congr_ae ?_
    filter_upwards [ae_im_ne] with z hz
    simp only [Pi.smul_apply]
    rw [fderiv_tw q hz, fderiv_tw q hz, smul_comm I, ← smul_add]
    congr 1
    have : dbar Y z = fderiv ℝ Y z 1 + I • fderiv ℝ Y z I := by simp [dbar, hz]
    unfold tw; split_ifs <;> simp [this]
  have hexp : ∀ z, (((fderiv ℝ η z 1 : ℝ) : ℂ) + I * ((fderiv ℝ η z I : ℝ) : ℂ)) •
      tw D q (Y + u) z = (fderiv ℝ η z 1 • tw D q Y z + I • (fderiv ℝ η z I • tw D q Y z)) +
        ((fderiv ℝ η z 1 • tw D q w.fst z + fderiv ℝ η z I • tw D q w.snd z) +
        I • (fderiv ℝ η z I • tw D q w.fst z - fderiv ℝ η z 1 • tw D q w.snd z)) := by
    intro z
    have hu : tw D q u z = tw D q w.fst z - I • tw D q w.snd z := by
      simp only [tw, u]; split_ifs <;> simp
    rw [tw_add, Pi.add_apply, hu]
    simp only [← Complex.coe_smul]
    have h2 : (I * I) • (((fderiv ℝ η z I : ℝ) : ℂ) • tw D q w.snd z) =
        -(((fderiv ℝ η z I : ℝ) : ℂ) • tw D q w.snd z) := by rw [I_mul_I, neg_one_smul]
    linear_combination (norm := module) (-1 : ℂ) • h2
  simp_rw [hexp]
  rw [int_combo (hiY 1) (hiY I) (hiL m1 1) (hiL m2 I) (hiL m1 I) (hiL m2 1),
    hcurl, sub_self, smul_zero, add_zero, hweq, hs1, hs1, ← hsm]
  module

end CaseFree
