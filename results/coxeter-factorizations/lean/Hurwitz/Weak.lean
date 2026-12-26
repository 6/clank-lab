import Hurwitz.Poincare

/-! Existence of a weak solution by the Riesz representation theorem. -/

open MeasureTheory Metric Set Filter Complex Topology
open scoped ContDiff ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace CaseFree

/-- Riesz representation relative to a linear map with a lower bound. -/
lemma exists_riesz {E H : Type*} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : E →ₗ[ℂ] H) (l : E →ₗ[ℂ] ℂ) (C : ℝ)
    (h : ∀ x, ‖l x‖ ≤ C * ‖T x‖) :
    ∃ w ∈ (LinearMap.range T).topologicalClosure, ∀ x, ⟪w, T x⟫_ℂ = l x := by
  have hk : LinearMap.ker T ≤ LinearMap.ker l := by
    intro x hx
    have := h x
    rw [LinearMap.mem_ker.1 hx, norm_zero, mul_zero] at this
    exact LinearMap.mem_ker.2 (norm_le_zero_iff.1 this)
  let l' : LinearMap.range T →ₗ[ℂ] ℂ :=
    ((LinearMap.ker T).liftQ l hk).comp T.quotKerEquivRange.symm.toLinearMap
  have hl' : ∀ x, l' ⟨T x, LinearMap.mem_range_self T x⟩ = l x := by
    intro x
    have : T.quotKerEquivRange.symm ⟨T x, LinearMap.mem_range_self T x⟩ =
        Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [l', LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    exact Submodule.liftQ_apply _ _ _
  have hb : ∀ y, ‖l' y‖ ≤ C * ‖y‖ := by
    rintro ⟨_, x, rfl⟩; rw [hl']; exact h x
  obtain ⟨f, hf, -⟩ := exists_extension_norm_eq (LinearMap.range T) (l'.mkContinuous C hb)
  let K := (LinearMap.range T).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let w₀ := (InnerProductSpace.toDual ℂ H).symm f
  refine ⟨K.starProjection w₀, Submodule.starProjection_apply_mem _ _, fun x => ?_⟩
  have hx : T x ∈ K := Submodule.le_topologicalClosure _ (LinearMap.mem_range_self T x)
  have h1 : ⟪K.starProjection w₀, T x⟫_ℂ = ⟪w₀, T x⟫_ℂ := by
    have h2 := Submodule.starProjection_inner_eq_zero (K := K) w₀ (T x) hx
    rw [inner_sub_left, sub_eq_zero] at h2; exact h2.symm
  rw [h1, InnerProductSpace.toDual_symm_apply]
  have := hf ⟨T x, LinearMap.mem_range_self T x⟩
  rw [this]; exact hl' x

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : JumpData V}

lemma Sec.memLp_fderiv {φ : ℂ → V} (h : φ ∈ Sec D) {v : ℂ} (hv : ‖v‖ = 1) :
    MemLp (fun z => fderiv ℝ φ z v) 2 := by
  obtain ⟨B, hB0, -, hB⟩ := Sec.exists_bound h
  refine (h.1.fderiv_apply (𝕜 := ℝ) v).memLp_of_bound
    (stronglyMeasurable_fderiv_apply φ v).aestronglyMeasurable B ?_
  filter_upwards [ae_im_ne] with z hz
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [hv, mul_one]; exact hB z hz

lemma Sec.differentiableAt {φ : ℂ → V} (h : φ ∈ Sec D) {q : ℂ} (hq : q.im ≠ 0) :
    DifferentiableAt ℝ φ q := (Sec.contDiffAt h hq).differentiableAt (by norm_num)

abbrev HS (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :=
  WithLp 2 (Lp V 2 (volume : Measure ℂ) × Lp V 2 (volume : Measure ℂ))

/-- One directional derivative as an `L²` valued linear map. -/
noncomputable def dirDeriv (D : JumpData V) (v : ℂ) (hv : ‖v‖ = 1) :
    Sec D →ₗ[ℂ] Lp V 2 (volume : Measure ℂ) where
  toFun φ := (Sec.memLp_fderiv φ.2 hv).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_im_ne] with z hz
    have := fderiv_add (Sec.differentiableAt φ.2 hz) (Sec.differentiableAt ψ.2 hz)
    simp only [Submodule.coe_add, this, Pi.add_apply]; rfl
  map_smul' a φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_im_ne] with z hz
    have := fderiv_const_smul (Sec.differentiableAt φ.2 hz) a
    simp only [Submodule.coe_smul, this, Pi.smul_apply]; rfl

lemma dirDeriv_coe (v : ℂ) (hv : ‖v‖ = 1) (φ : Sec D) :
    (dirDeriv D v hv φ : ℂ → V) =ᵐ[volume] fun z => fderiv ℝ (φ : ℂ → V) z v :=
  MemLp.coeFn_toLp (Sec.memLp_fderiv φ.2 hv)

lemma norm_one' : ‖(1 : ℂ)‖ = 1 := norm_one
lemma norm_I' : ‖I‖ = 1 := Complex.norm_I

/-- The gradient. -/
noncomputable def grad (D : JumpData V) : Sec D →ₗ[ℂ] HS V :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((dirDeriv D 1 norm_one').prod (dirDeriv D I norm_I'))

lemma inner_grad (w : HS V) (φ : Sec D) :
    ⟪w, grad D φ⟫_ℂ = (∫ z, ⟪w.fst z, fderiv ℝ (φ : ℂ → V) z 1⟫_ℂ) +
      ∫ z, ⟪w.snd z, fderiv ℝ (φ : ℂ → V) z I⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  congr 1
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [dirDeriv_coe 1 norm_one' φ] with z hz
    change ⟪_, (dirDeriv D 1 norm_one' φ : ℂ → V) z⟫_ℂ = _
    rw [hz]; rfl
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [dirDeriv_coe I norm_I' φ] with z hz
    change ⟪_, (dirDeriv D I norm_I' φ : ℂ → V) z⟫_ℂ = _
    rw [hz]; rfl

lemma opNorm_le_two (L : ℂ →L[ℝ] V) : ‖L‖ ≤ ‖L 1‖ + ‖L I‖ := by
  refine L.opNorm_le_bound (by positivity) fun x => ?_
  have hx : L x = x.re • L 1 + x.im • L I := by
    conv_lhs => rw [show x = x.re • (1 : ℂ) + x.im • I by simp [Complex.re_add_im]]
    rw [map_add, map_smul, map_smul]
  rw [hx]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_comm ‖L 1‖, mul_comm ‖L I‖]
  gcongr
  · exact Complex.abs_re_le_norm x
  · exact Complex.abs_im_le_norm x

lemma lintegral_le_L2 {Q : Set ℂ} {f : ℂ → V} (hf : MemLp f 2) :
    ∫⁻ z in Q, ‖f z‖ₑ ≤ eLpNorm f 2 volume * (volume Q) ^ (1 / 2 : ℝ) := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Q) (p := 1) (q := 2)
    (by norm_num) hf.aestronglyMeasurable.restrict
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable.restrict,
    Measure.restrict_apply_univ] at h1
  refine h1.trans ?_
  have h2 : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [h2]
  gcongr
  exact Measure.restrict_le_self

/-- The weak solution: an `L²` pair in the closure of the gradients. -/
theorem exists_weak {b G : ℝ} {g : ℂ → V} (hgm : AEStronglyMeasurable g volume)
    (hgb : ∀ z, ‖g z‖ ≤ G) (hgs : ∀ z, z ∉ annulus D.M b → g z = 0) :
    ∃ w : HS V, w ∈ (LinearMap.range (grad D)).topologicalClosure ∧
      ∀ φ : Sec D, ⟪w, grad D φ⟫_ℂ = ∫ z, ⟪g z, (φ : ℂ → V) z⟫_ℂ := by
  have hG : 0 ≤ G := (norm_nonneg _).trans (hgb 0)
  have hint : ∀ φ : Sec D, Integrable fun z => ⟪g z, (φ : ℂ → V) z⟫_ℂ := by
    intro φ
    obtain ⟨B, hB0, hB, -⟩ := Sec.exists_bound φ.2
    have hm := hgm.inner (𝕜 := ℂ) (Sec.stronglyMeasurable φ.2).aestronglyMeasurable
    have hcs : HasCompactSupport fun z => ⟪g z, (φ : ℂ → V) z⟫_ℂ := by
      refine φ.2.1.mono fun z hz => ?_
      intro h0; exact hz (by simp [h0])
    rw [← memLp_one_iff_integrable]
    refine hcs.memLp_of_bound hm (G * B) (Eventually.of_forall fun z => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hgb z) (hB z) (norm_nonneg _) hG)
  let l : Sec D →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∫ z, ⟪g z, (φ : ℂ → V) z⟫_ℂ
      map_add' := fun φ ψ => by
        rw [← integral_add (hint φ) (hint ψ)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp
      map_smul' := fun a φ => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp }
  set A := annulus D.M b with hA
  have hAfin : volume A < ⊤ := by
    refine (measure_mono (t := ball 0 b) fun z hz => ?_).trans_lt measure_ball_lt_top
    simpa using hz.2
  set k : ℝ≥0∞ := ENNReal.ofReal G * (ENNReal.ofReal (2 * Real.pi * (D.K + 1) * b) *
    (2 * (volume A) ^ (1 / 2 : ℝ))) with hk
  have hkfin : k ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) ?_))
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAfin.ne
  have hbound : ∀ φ : Sec D, ‖l φ‖ ≤ k.toReal * ‖grad D φ‖ := by
    intro φ
    have n1 : ‖dirDeriv D 1 norm_one' φ‖ ≤ ‖grad D φ‖ := WithLp.norm_fst_le (x := grad D φ)
    have n2 : ‖dirDeriv D I norm_I' φ‖ ≤ ‖grad D φ‖ := WithLp.norm_snd_le (x := grad D φ)
    have e1 : ∀ v (hv : ‖v‖ = 1), eLpNorm (fun z => fderiv ℝ (φ : ℂ → V) z v) 2 volume =
        ‖dirDeriv D v hv φ‖ₑ := fun v hv => (Lp.enorm_toLp (hf := Sec.memLp_fderiv φ.2 hv)).symm
    have h1 : ‖l φ‖ₑ ≤ k * ‖grad D φ‖ₑ := by
      calc ‖l φ‖ₑ ≤ ∫⁻ z, ‖⟪g z, (φ : ℂ → V) z⟫_ℂ‖ₑ := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ z, A.indicator (fun z => ENNReal.ofReal G * ‖(φ : ℂ → V) z‖ₑ) z := by
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ A
            · rw [indicator_of_mem hz, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hG]
              refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
              gcongr; exact hgb z
            · simp [hgs z hz]
        _ = ENNReal.ofReal G * ∫⁻ z in A, ‖(φ : ℂ → V) z‖ₑ := by
            rw [lintegral_indicator (measurableSet_annulus _ _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal G * (ENNReal.ofReal (2 * Real.pi * (D.K + 1) * b) *
              ∫⁻ z in A, ‖fderiv ℝ (φ : ℂ → V) z‖ₑ) := by gcongr; exact poincare φ.2
        _ ≤ ENNReal.ofReal G * (ENNReal.ofReal (2 * Real.pi * (D.K + 1) * b) *
              (2 * (volume A) ^ (1 / 2 : ℝ) * ‖grad D φ‖ₑ)) := by
            gcongr
            calc ∫⁻ z in A, ‖fderiv ℝ (φ : ℂ → V) z‖ₑ
                ≤ ∫⁻ z in A, (‖fderiv ℝ (φ : ℂ → V) z 1‖ₑ + ‖fderiv ℝ (φ : ℂ → V) z I‖ₑ) := by
                  refine lintegral_mono fun z => ?_
                  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
                    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
                  exact ENNReal.ofReal_le_ofReal (opNorm_le_two _)
              _ = (∫⁻ z in A, ‖fderiv ℝ (φ : ℂ → V) z 1‖ₑ) +
                    ∫⁻ z in A, ‖fderiv ℝ (φ : ℂ → V) z I‖ₑ :=
                  lintegral_add_left (stronglyMeasurable_fderiv_apply _ _).enorm _
              _ ≤ ‖grad D φ‖ₑ * (volume A) ^ (1 / 2 : ℝ) +
                    ‖grad D φ‖ₑ * (volume A) ^ (1 / 2 : ℝ) := by
                  refine add_le_add ?_ ?_
                  · refine (lintegral_le_L2 (Sec.memLp_fderiv φ.2 norm_one')).trans ?_
                    rw [e1 1 norm_one']; gcongr
                    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal n1
                  · refine (lintegral_le_L2 (Sec.memLp_fderiv φ.2 norm_I')).trans ?_
                    rw [e1 I norm_I']; gcongr
                    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal n2
              _ = _ := by ring
        _ = k * ‖grad D φ‖ₑ := by rw [hk]; ring
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hkfin enorm_ne_top) h1
    rwa [ENNReal.toReal_mul, toReal_enorm, toReal_enorm] at h2
  obtain ⟨w, hw, hw2⟩ := exists_riesz (grad D) l k.toReal hbound
  exact ⟨w, hw, hw2⟩

end CaseFree
