import WedgeShock.Interior

/-! # Symmetry in the axis

Centres on the reflected half are treated by mirroring: the flow `φ ∘ conj` has the same region
and the same estimates, and the mirror image of a blow-up limit is a blow-up limit with the other
wedge side. No evenness of `φ` is used. -/

open Set Filter Topology Complex MeasureTheory

namespace WedgeShock

variable {γ u θ : ℝ}

/-- Complex conjugation, as a real linear homeomorphism. -/
noncomputable def cj : ℂ ≃L[ℝ] ℂ := conjCLE

@[simp] theorem cj_re (z : ℂ) : (cj z).re = z.re := by simp [cj]
@[simp] theorem cj_im (z : ℂ) : (cj z).im = -z.im := by simp [cj]
@[simp] theorem cj_cj (z : ℂ) : cj (cj z) = z := by apply Complex.ext <;> simp
@[simp] theorem norm_cj (z : ℂ) : ‖cj z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
    normSq_apply]; simp

theorem cj_one : cj 1 = 1 := by apply Complex.ext <;> simp
theorem cj_I : cj I = -I := by apply Complex.ext <;> simp
theorem dot_cj (a b : ℂ) : dot (cj a) (cj b) = dot a b := by simp [dot]
theorem dot_cj_left (a b : ℂ) : dot (cj a) b = dot a (cj b) := by simp [dot]
theorem cj_affine (a y : ℂ) (r : ℝ) : cj (a + r * y) = cj a + r * cj y := by
  apply Complex.ext <;> simp
theorem cj_sub (a b : ℂ) : cj (a - b) = cj a - cj b := map_sub cj a b

theorem measurePreserving_cj : MeasurePreserving (cj : ℂ → ℂ) :=
  conjLIE.measurePreserving

theorem setIntegral_cj (S : Set ℂ) (f : ℂ → ℝ) :
    ∫ y in (cj : ℂ → ℂ) ⁻¹' S, f (cj y) = ∫ y in S, f y :=
  measurePreserving_cj.setIntegral_preimage_emb cj.toHomeomorph.measurableEmbedding f S

theorem fderiv_cj (φ : ℂ → ℝ) (y : ℂ) :
    fderiv ℝ (φ ∘ cj) y = (fderiv ℝ φ (cj y)).comp (cj : ℂ →L[ℝ] ℂ) :=
  cj.comp_right_fderiv

theorem grad_cj (φ : ℂ → ℝ) (y : ℂ) : grad (φ ∘ cj) y = cj (grad φ (cj y)) := by
  apply Complex.ext <;> simp [grad, fderiv_cj, cj_one, cj_I]

/-- Precomposition with conjugation on covectors. -/
noncomputable def preC : (ℂ →L[ℝ] ℝ) ≃L[ℝ] (ℂ →L[ℝ] ℝ) :=
  cj.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem preC_apply (T : ℂ →L[ℝ] ℝ) (v : ℂ) : preC T v = T (cj v) := by
  simp [preC, ContinuousLinearEquiv.arrowCongr]

theorem fderiv2_cj (φ : ℂ → ℝ) (y : ℂ) : fderiv ℝ (fderiv ℝ (φ ∘ cj)) y =
    ((preC : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ)).comp (fderiv ℝ (fderiv ℝ φ) (cj y))).comp
      (cj : ℂ →L[ℝ] ℂ) := by
  have e1 : fderiv ℝ (φ ∘ cj) = (preC ∘ fderiv ℝ φ) ∘ cj := by
    funext y
    ext v
    simp only [Function.comp, preC_apply, fderiv_cj, ContinuousLinearMap.comp_apply]
    rfl
  rw [e1, cj.comp_right_fderiv, preC.comp_fderiv]

theorem hess_cj (φ : ℂ → ℝ) (y : ℂ) (j k : Fin 2) :
    hess (φ ∘ cj) y j k = fderiv ℝ (fderiv ℝ φ) (cj y) (cj (e j)) (cj (e k)) := by
  rw [hess, fderiv2_cj]
  simp only [ContinuousLinearMap.comp_apply]
  exact preC_apply _ _

theorem contDiff_cj {k : WithTop ℕ∞} : ContDiff ℝ k (cj : ℂ → ℂ) := cj.contDiff

/-! ### Mirrored flows -/

/-- The mirrored flow. -/
noncomputable def Flow.mirror (F : Flow) : Flow := { F with φ := F.φ ∘ cj }

theorem coordT_cj (θ : ℝ) (y : ℂ) : coordT θ (cj y) = coordT θ y := by simp [coordT]
theorem coordS_cj (θ : ℝ) (y : ℂ) : coordS θ (cj y) = coordS θ y := by simp [coordS]
theorem region_mirror (F : Flow) : region F.mirror = region F := rfl
theorem mem_region_cj (F : Flow) (y : ℂ) : cj y ∈ region F ↔ y ∈ region F := by
  simp only [region, mem_ofPred_eq, coordT_cj, coordS_cj]
theorem preimage_region (F : Flow) : (cj : ℂ → ℂ) ⁻¹' region F = region F :=
  Set.ext fun y => mem_region_cj F y
theorem preimage_outer (F : Flow) : (cj : ℂ → ℂ) ⁻¹' outer F = outer F := by
  ext y
  simp only [outer, mem_preimage, Set.mem_sdiff, mem_ofPred_eq, coordS_cj, mem_region_cj]
theorem mem_closure_region_cj (F : Flow) {y : ℂ} (hy : y ∈ closure (region F)) :
    cj y ∈ closure (region F) := by
  have h := cj.toHomeomorph.preimage_closure (region F)
  have h2 : (cj : ℂ → ℂ) ⁻¹' closure (region F) = closure (region F) := by
    rw [← preimage_region F] at h ⊢
    simpa [preimage_region] using h
  rw [← h2] at hy
  exact hy

theorem weakAt_mirror {δ : ℝ} {F : Flow} (h : WeakAt γ u δ F) : WeakAt γ u δ F.mirror := by
  intro η h1 h2 h3
  have h4 := h (η ∘ cj) (h1.comp contDiff_cj) (h2.comp_homeomorph cj.toHomeomorph) (by
    intro y hy
    have : cj y ∈ tsupport η := tsupport_comp_subset_preimage η cj.continuous hy
    have := mem_ball_zero_iff.1 (h3 this)
    rw [norm_cj] at this
    exact mem_ball_zero_iff.2 this)
  rw [← setIntegral_cj (region F), ← setIntegral_cj (outer F), preimage_region,
    preimage_outer] at h4
  rw [← h4]
  congr 1
  · refine congrArg (fun f : ℂ → ℝ => ∫ y in region F, f y) (funext fun y => ?_)
    show pseudoDens γ u ‖grad (F.φ ∘ cj) y‖ ((F.φ ∘ cj) y) *
      (dot (grad (F.φ ∘ cj) y) (grad η y) - 2 * η y) = _
    rw [grad_cj, grad_cj, norm_cj, dot_cj_left]
    simp only [Function.comp, cj_cj]
  · refine congrArg (fun f : ℂ → ℝ => ∫ y in outer F, f y) (funext fun y => ?_)
    rw [grad_cj]
    simp only [Function.comp, cj_cj]
    rw [← dot_cj_left, cj_sub, cj_cj]
    congr 3
    apply Complex.ext <;> simp

theorem traceAt_mirror {δ : ℝ} {F : Flow} (h : TraceAt u δ F) : TraceAt u δ F.mirror := by
  intro y hy hδ
  have := h (cj y) (by
    simp only [shockSet, mem_ofPred_eq, coordT_cj, coordS_cj]; exact hy) (by rwa [norm_cj])
  rw [norm_cj, cj_re] at this
  exact this

theorem reg_mirror {F : Flow} {a : ℂ}
    (h : ContDiffAt ℝ 2 F.φ (cj a) ∧
      ∃ K : NNReal, ∃ U ∈ 𝓝 (cj a), LipschitzOnWith K (fderiv ℝ (fderiv ℝ F.φ)) U) :
    ContDiffAt ℝ 2 F.mirror.φ a ∧
      ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (fderiv ℝ (fderiv ℝ F.mirror.φ)) U := by
  obtain ⟨h1, K, U, hU, hK⟩ := h
  let P : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ) := preC
  let Q : ℂ →L[ℝ] ℂ := cj
  refine ⟨h1.comp a contDiff_cj.contDiffAt, ‖P‖₊ * K * ‖Q‖₊, cj ⁻¹' U,
    cj.continuous.continuousAt.preimage_mem_nhds hU, LipschitzOnWith.of_dist_le_mul
      fun y hy y' hy' => ?_⟩
  have h2 := hK.dist_le_mul _ hy _ hy'
  have h3 : dist (cj y) (cj y') = dist y y' := by
    rw [dist_eq_norm, dist_eq_norm, ← cj_sub, norm_cj]
  rw [h3] at h2
  have e1 : ∀ y, fderiv ℝ (fderiv ℝ F.mirror.φ) y =
      (P.comp (fderiv ℝ (fderiv ℝ F.φ) (cj y))).comp Q := fun y => fderiv2_cj F.φ y
  have e2 : fderiv ℝ (fderiv ℝ F.mirror.φ) y - fderiv ℝ (fderiv ℝ F.mirror.φ) y' =
      (P.comp (fderiv ℝ (fderiv ℝ F.φ) (cj y) - fderiv ℝ (fderiv ℝ F.φ) (cj y'))).comp Q := by
    rw [e1, e1, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  rw [dist_eq_norm, e2]
  rw [dist_eq_norm] at h2
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _)).trans ?_
  simp only [NNReal.coe_mul, coe_nnnorm]
  calc _ ≤ ‖P‖ * (K * dist y y') * ‖Q‖ := by gcongr
    _ = _ := by ring

/-! ### Mirrored blow-up limits -/

theorem IsFrame.mirror {τ ν : ℂ} (h : IsFrame θ τ ν) : IsFrame θ (cj τ) (cj ν) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right; constructor <;> apply Complex.ext <;> simp
  · left; constructor <;> apply Complex.ext <;> simp

theorem test_mirror {η : ℂ → ℝ} {O : Set ℂ} (h1 : ContDiff ℝ (⊤ : ℕ∞) η)
    (h2 : HasCompactSupport η) (h3 : tsupport η ⊆ (cj : ℂ → ℂ) ⁻¹' O) :
    ContDiff ℝ (⊤ : ℕ∞) (η ∘ cj) ∧ HasCompactSupport (η ∘ cj) ∧ tsupport (η ∘ cj) ⊆ O := by
  refine ⟨h1.comp contDiff_cj, h2.comp_homeomorph cj.toHomeomorph, fun y hy => ?_⟩
  have h4 : cj y ∈ tsupport η := tsupport_comp_subset_preimage η cj.continuous hy
  have h5 := h3 h4
  simpa using h5

theorem HasWedgePiece.mirror {G : Set ℂ} {ψ : ℂ → ℝ} (h : HasWedgePiece γ u θ G ψ) :
    HasWedgePiece γ u θ ((cj : ℂ → ℂ) ⁻¹' G) (ψ ∘ cj) := by
  obtain ⟨τ, ν, p, O, hf, hO, hp, hG, hw⟩ := h
  have hd : ∀ y, dot (y - cj p) (cj ν) = dot (cj y - p) ν := fun y => by
    rw [← dot_cj_left, cj_sub, cj_cj]
  refine ⟨cj τ, cj ν, cj p, cj ⁻¹' O, hf.mirror, hO.preimage cj.continuous, by simpa using hp,
    fun y hy h0 => hG _ hy (by rwa [hd] at h0), fun η h1 h2 h3 => ?_⟩
  obtain ⟨a1, a2, a3⟩ := test_mirror h1 h2 h3
  have h4 := hw _ a1 a2 a3
  rw [← setIntegral_cj] at h4
  have e1 : (cj : ℂ → ℂ) ⁻¹' {y | 0 < dot (y - p) ν} = {y | 0 < dot (y - cj p) (cj ν)} := by
    ext y; simp only [mem_preimage, mem_ofPred_eq, hd]
  rw [e1] at h4
  refine Eq.trans ?_ h4
  refine congrArg (fun f : ℂ → ℝ => ∫ y in {y | 0 < dot (y - cj p) (cj ν)}, f y) (funext fun y => ?_)
  rw [grad_cj, grad_cj, norm_cj, dot_cj_left]
  simp only [cj_cj]

theorem HasShockPiece.mirror {G : Set ℂ} {ψ : ℂ → ℝ} (h : HasShockPiece γ u θ G ψ) :
    HasShockPiece γ u θ ((cj : ℂ → ℂ) ⁻¹' G) (ψ ∘ cj) := by
  obtain ⟨τ, ν, H, T₀, κ, O, hf, hH, hO, hp, hG, ht, hw⟩ := h
  have hd : ∀ y w, dot y (cj w) = dot (cj y) w := fun y w => (dot_cj_left y w).symm
  refine ⟨cj τ, cj ν, H, T₀, κ, cj ⁻¹' O, hf.mirror, hH, hO.preimage cj.continuous, ?_,
    fun y hy h0 => hG _ hy (by rwa [hd, hd] at h0), fun y hy h0 => ?_, fun η h1 h2 h3 => ?_⟩
  · have : cj (T₀ * cj τ + H T₀ * cj ν) = T₀ * τ + H T₀ * ν := by
      apply Complex.ext <;> simp
    rwa [mem_preimage, this]
  · have h4 := ht (cj y) hy (by rwa [hd, hd] at h0)
    rw [cj_re] at h4
    refine h4.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (cj.continuous.tendsto y).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using hz
  · obtain ⟨a1, a2, a3⟩ := test_mirror h1 h2 h3
    have h4 := hw _ a1 a2 a3
    rw [← setIntegral_cj {y | dot y ν < H (dot y τ)},
      ← setIntegral_cj {y | H (dot y τ) < dot y ν}] at h4
    have e1 : (cj : ℂ → ℂ) ⁻¹' {y | dot y ν < H (dot y τ)} =
        {y | dot y (cj ν) < H (dot y (cj τ))} := by
      ext y; simp only [mem_preimage, mem_ofPred_eq, hd]
    have e2 : (cj : ℂ → ℂ) ⁻¹' {y | H (dot y τ) < dot y ν} =
        {y | H (dot y (cj τ)) < dot y (cj ν)} := by
      ext y; simp only [mem_preimage, mem_ofPred_eq, hd]
    rw [e1, e2] at h4
    rw [← h4]
    congr 1
    · refine congrArg (fun f : ℂ → ℝ => ∫ y in {y | dot y (cj ν) < H (dot y (cj τ))}, f y)
        (funext fun y => ?_)
      rw [grad_cj, grad_cj, norm_cj, dot_cj_left]
      simp only [cj_cj]
    · refine congrArg (fun f : ℂ → ℝ => ∫ y in {y | H (dot y (cj τ)) < dot y (cj ν)}, f y)
        (funext fun y => ?_)
      rw [grad_cj]
      simp only [cj_cj]
      rw [← dot_cj_left]
      congr 2
      apply Complex.ext <;> simp

theorem IsBlowUp.mirror {G : Set ℂ} {ψ : ℂ → ℝ} (h : IsBlowUp γ u θ G ψ) :
    IsBlowUp γ u θ ((cj : ℂ → ℂ) ⁻¹' G) (ψ ∘ cj) where
  isOpen := h.isOpen.preimage cj.continuous
  isConnected := cj.toHomeomorph.isConnected_preimage.2 h.isConnected
  zero_mem := by simpa using h.zero_mem
  contDiff := h.contDiff.comp contDiff_cj.contDiffOn fun _ hy => hy
  equation := by
    intro y hy
    have h1 := h.equation (cj y) hy
    simp only [Fin.sum_univ_two, coef, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 ⊢
    simp only [hess_cj, grad_cj, norm_cj, cj_re, cj_im]
    simp only [hess, e, Matrix.cons_val_zero, Matrix.cons_val_one, cj_one, cj_I, map_neg,
      neg_apply] at h1 ⊢
    linear_combination h1
  piece := h.piece.imp HasWedgePiece.mirror HasShockPiece.mirror

end WedgeShock
