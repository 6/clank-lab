import WedgeShock.Polar
import WedgeShock.Hessian

/-! # Step 2, boundary pieces: from the weak equation to `q ∈ V` or `q ∈ A`

For a blow-up with constant gradient `q`: a wedge piece with the weak slip condition gives
`q ∈ V`; a shock piece, across which `ψ` is continuous and the weak equation holds, is straight
and gives the jump conditions, so `q ∈ A`. -/

open Set Filter Topology Complex MeasureTheory

namespace WedgeShock

theorem dot_grad (w : ℂ) (η : ℂ → ℝ) (y : ℂ) :
    dot w (grad η y) = w.re * fderiv ℝ η y 1 + w.im * fderiv ℝ η y I := rfl

theorem fderiv_apply_eq (η : ℂ → ℝ) (y v : ℂ) : fderiv ℝ η y v = dot v (grad η y) := by
  conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by simp [Complex.re_add_im]]
  simp only [map_add, map_smul, dot_grad, smul_eq_mul]

theorem continuous_fderiv_apply {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (v : ℂ) :
    Continuous fun y => fderiv ℝ η y v :=
  (hη.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem integrable_fderiv_apply {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (v : ℂ) : Integrable fun y => fderiv ℝ η y v :=
  (continuous_fderiv_apply hη v).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)

/-- A set integral over `{z | z.re ∈ s}` in coordinates, in both orders. -/
theorem setIntegral_re {f : ℂ → ℝ} (hf : Integrable f) (s : Set ℝ) :
    (∫ z in {z : ℂ | z.re ∈ s}, f z = ∫ x in s, ∫ y : ℝ, f (x + y * I)) ∧
    (∫ z in {z : ℂ | z.re ∈ s}, f z = ∫ y : ℝ, ∫ x in s, f (x + y * I)) := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hemb := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' {z : ℂ | z.re ∈ s} = s ×ˢ univ := by
    ext p; simp [Complex.measurableEquivRealProd_symm_apply]
  have h1 : ∫ z in {z : ℂ | z.re ∈ s}, f z =
      ∫ p, f (p.1 + p.2 * I) ∂((volume.restrict s).prod (volume : Measure ℝ)) := by
    rw [← hmp.setIntegral_preimage_emb hemb, hpre]
    rw [show (volume.restrict s).prod (volume : Measure ℝ)
        = (volume : Measure (ℝ × ℝ)).restrict (s ×ˢ univ) by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Complex.measurableEquivRealProd_symm_apply]
    congr 1
    apply Complex.ext <;> simp
  have hi : Integrable (fun p : ℝ × ℝ => f (p.1 + p.2 * I))
      ((volume.restrict s).prod (volume : Measure ℝ)) := by
    have h2 : Integrable (fun p : ℝ × ℝ => f (p.1 + p.2 * I)) := by
      have := (hmp.integrable_comp_emb hemb).2 hf
      refine this.congr (Eventually.of_forall fun p => ?_)
      simp only [Function.comp, Complex.measurableEquivRealProd_symm_apply]
      congr 1
      apply Complex.ext <;> simp
    have h3 : (volume.restrict s).prod (volume : Measure ℝ)
        = (volume : Measure (ℝ × ℝ)).restrict (s ×ˢ univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [h3]
    exact h2.restrict
  rw [h1]
  exact ⟨integral_prod _ hi, integral_prod_symm _ hi⟩

theorem hasCompactSupport_comp_line {η : ℂ → ℝ} (hc : HasCompactSupport η) {g : ℝ → ℂ}
    (hg : IsClosedEmbedding g) : HasCompactSupport (η ∘ g) := hc.comp_isClosedEmbedding hg

theorem isClosedEmbedding_line (a v : ℂ) (hv : v ≠ 0) :
    IsClosedEmbedding fun t : ℝ => a + t * v := by
  have hl : AntilipschitzWith (‖v‖₊⁻¹) fun t : ℝ => a + t * v := by
    refine AntilipschitzWith.of_le_mul_dist fun s t => ?_
    have hv' : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv
    rw [dist_eq_norm, dist_eq_norm]
    have : a + s * v - (a + t * v) = ((s - t : ℝ) : ℂ) * v := by push_cast; ring
    rw [this, norm_mul, Complex.norm_real, NNReal.coe_inv, coe_nnnorm]
    field_simp
    exact le_rfl
  have hu : UniformContinuous fun t : ℝ => a + t * v := by
    have : LipschitzWith ‖v‖₊ fun t : ℝ => a + t * v := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have : a + s * v - (a + t * v) = ((s - t : ℝ) : ℂ) * v := by push_cast; ring
      rw [this, norm_mul, Complex.norm_real, coe_nnnorm, mul_comm]
    exact this.uniformContinuous
  exact hl.isClosedEmbedding hu

theorem deriv_line {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (a v : ℂ) (t : ℝ) :
    deriv (fun t : ℝ => η (a + t * v)) t = fderiv ℝ η (a + t * v) v := by
  have h1 : HasDerivAt (fun t : ℝ => a + t * v) v t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add a
  exact ((hη.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t h1).deriv

theorem line_facts {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (a v : ℂ)
    (hv : v ≠ 0) :
    (∫ t in Iio (0 : ℝ), fderiv ℝ η (a + t * v) v = η a) ∧
    (∫ t in Ioi (0 : ℝ), fderiv ℝ η (a + t * v) v = - η a) ∧
    (∫ t : ℝ, fderiv ℝ η (a + t * v) v = 0) := by
  have hcd : ContDiff ℝ 1 fun t : ℝ => η (a + t * v) :=
    hη.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hcs : HasCompactSupport fun t : ℝ => η (a + t * v) :=
    hasCompactSupport_comp_line hc (isClosedEmbedding_line a v hv)
  have h1 := hcs.integral_Iic_deriv_eq hcd 0
  have h2 := hcs.integral_Ioi_deriv_eq hcd 0
  simp only [deriv_line hη, ofReal_zero, zero_mul, add_zero] at h1 h2
  have hint : Integrable fun t : ℝ => fderiv ℝ η (a + t * v) v := by
    have : Continuous fun t : ℝ => fderiv ℝ η (a + t * v) v :=
      (continuous_fderiv_apply hη v).comp (by fun_prop)
    refine this.integrable_of_hasCompactSupport ?_
    exact hasCompactSupport_comp_line (hc.fderiv_apply ℝ v) (isClosedEmbedding_line a v hv)
  refine ⟨by rw [← integral_Iic_eq_integral_Iio]; exact h1, h2, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn (b := 0),
    h1, h2, add_neg_cancel]

/-- Divergence theorem on the half planes `re < 0` and `re > 0` for a constant field. -/
theorem halfplane_std {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (w : ℂ) :
    (∫ z in {z : ℂ | z.re < 0}, dot w (grad η z) = w.re * ∫ y : ℝ, η (y * I)) ∧
    (∫ z in {z : ℂ | 0 < z.re}, dot w (grad η z) = -(w.re * ∫ y : ℝ, η (y * I))) := by
  have i1 := integrable_fderiv_apply hη hc 1
  have iI := integrable_fderiv_apply hη hc I
  have hsplit : ∀ s : Set ℂ, ∫ z in s, dot w (grad η z) =
      w.re * (∫ z in s, fderiv ℝ η z 1) + w.im * ∫ z in s, fderiv ℝ η z I := by
    intro s
    simp only [dot_grad]
    rw [integral_add (i1.restrict.const_mul _) (iI.restrict.const_mul _),
      integral_const_mul, integral_const_mul]
  have hI : ∀ s : Set ℝ, ∫ z in {z : ℂ | z.re ∈ s}, fderiv ℝ η z I = 0 := by
    intro s
    rw [(setIntegral_re iI s).1]
    simp only [(line_facts hη hc _ I I_ne_zero).2.2, integral_zero]
  have hneg : ∫ z in {z : ℂ | z.re ∈ Iio (0 : ℝ)}, fderiv ℝ η z 1 = ∫ y : ℝ, η (y * I) := by
    rw [(setIntegral_re i1 _).2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have := (line_facts hη hc (y * I) 1 one_ne_zero).1
    simpa [add_comm] using this
  have hpos : ∫ z in {z : ℂ | z.re ∈ Ioi (0 : ℝ)}, fderiv ℝ η z 1 = -∫ y : ℝ, η (y * I) := by
    rw [(setIntegral_re i1 _).2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have := (line_facts hη hc (y * I) 1 one_ne_zero).2.1
    simpa [add_comm] using this
  constructor
  · have := hsplit {z : ℂ | z.re ∈ Iio (0 : ℝ)}
    rw [hI, hneg] at this
    simpa using this
  · have := hsplit {z : ℂ | z.re ∈ Ioi (0 : ℝ)}
    rw [hI, hpos] at this
    simpa using this

/-- For every half plane through `p` and every neighbourhood of `p` there is a test function
that detects the normal component of constant fields. -/
theorem halfplane_test {n p : ℂ} (hn : n ≠ 0) {O : Set ℂ} (hO : IsOpen O) (hp : p ∈ O) :
    ∃ η : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ O ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ w : ℂ, (∫ y in {y | dot (y - p) n < 0}, dot w (grad η y) = c * dot w n) ∧
        (∫ y in {y | 0 < dot (y - p) n}, dot w (grad η y) = -(c * dot w n)) := by
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO p hp
  let b : ContDiffBump p := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hnn : (0 : ℝ) < ‖n‖ := norm_pos_iff.2 hn
  have hmem : n / ‖n‖ ∈ Submonoid.unitSphere ℂ := by
    simp [Submonoid.unitSphere, hnn.ne']
  let m : Circle := ⟨n / ‖n‖, hmem⟩
  have hmc : (m : ℂ) = n / ‖n‖ := rfl
  have hmm : (m : ℂ) * (starRingEnd ℂ) m = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, Circle.norm_coe]; simp
  let R : ℂ → ℂ := fun z => p + m * z
  let ζ : ℂ → ℝ := fun z => b (R z)
  have hRmp : MeasurePreserving R :=
    (measurePreserving_add_left volume p).comp (rotation m).measurePreserving
  let Rh : ℂ ≃ₜ ℂ := (rotation m).toHomeomorph.trans (Homeomorph.addLeft p)
  have hRh : ∀ z, Rh z = R z := fun z => rfl
  have hRemb : MeasurableEmbedding R := Rh.measurableEmbedding
  have hζ : ContDiff ℝ 1 ζ := b.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hζc : HasCompactSupport ζ := b.hasCompactSupport.comp_homeomorph Rh
  have hgrad : ∀ z w, dot w (grad (⇑b) (R z)) = dot ((starRingEnd ℂ) m * w) (grad ζ z) := by
    intro z w
    rw [← fderiv_apply_eq, ← fderiv_apply_eq]
    have hR : HasFDerivAt R ((ContinuousLinearMap.mul ℝ ℂ) (m : ℂ)) z :=
      (((ContinuousLinearMap.mul ℝ ℂ) (m : ℂ)).hasFDerivAt).const_add p
    have := (((b.contDiff (n := 1)).differentiable (by norm_num) (R z)).hasFDerivAt.comp z hR).fderiv
    change _ = fderiv ℝ (⇑b ∘ R) z _
    rw [this, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', ← mul_assoc, hmm,
      one_mul]
  have hre : ∀ z, dot (R z - p) n = ‖n‖ * z.re := by
    intro z
    have e1 : R z - p = m * z := by simp [R]
    have e2 : n = ‖n‖ * m := by
      rw [hmc, mul_div_cancel₀ _ (ofReal_ne_zero.2 hnn.ne')]
    have e3 : (m : ℂ).re * (m : ℂ).re + (m : ℂ).im * (m : ℂ).im = 1 := by
      have := congrArg Complex.re hmm
      simpa using this
    rw [e1]
    conv_lhs => rw [e2]
    simp only [dot, mul_re, mul_im, ofReal_re, ofReal_im]
    linear_combination (‖n‖ * z.re) * e3
  have hwre : ∀ w, ((starRingEnd ℂ) (m : ℂ) * w).re = ‖n‖⁻¹ * dot w n := by
    intro w
    rw [hmc]
    simp only [dot, map_div₀, conj_ofReal, mul_re, div_ofReal_re, div_ofReal_im, conj_re, conj_im]
    field_simp
    ring
  have hcpos : 0 < ∫ y : ℝ, ζ (y * I) := by
    have hcont : Continuous fun y : ℝ => ζ (y * I) := hζ.continuous.comp (by fun_prop)
    have hcs : HasCompactSupport fun y : ℝ => ζ (y * I) := by
      have := hasCompactSupport_comp_line hζc (isClosedEmbedding_line 0 I I_ne_zero)
      simpa [Function.comp_def] using this
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs (fun y => b.nonneg) (x := 0) ?_
    have h1 : ζ ((0 : ℝ) * I) = 1 := by
      simp only [ζ, R, ofReal_zero, zero_mul, mul_zero, add_zero]
      exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    rw [h1]
    exact one_ne_zero
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ‖n‖⁻¹ * ∫ y : ℝ, ζ (y * I),
    (mul_pos (inv_pos.2 hnn) hcpos).ne', fun w => ⟨?_, ?_⟩⟩
  · rw [b.tsupport_eq]
    refine (Metric.closedBall_subset_ball ?_).trans hεO
    change ε / 2 < ε
    linarith
  · rw [← hRmp.setIntegral_preimage_emb hRemb]
    have : R ⁻¹' {y | dot (y - p) n < 0} = {z : ℂ | z.re < 0} := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, hre]
      exact ⟨fun h => by by_contra h'; push Not at h'; exact absurd h (not_lt.2 (by positivity)),
        fun h => mul_neg_of_pos_of_neg hnn h⟩
    rw [this]
    simp only [hgrad]
    rw [(halfplane_std hζ hζc _).1, hwre]
    ring
  · rw [← hRmp.setIntegral_preimage_emb hRemb]
    have : R ⁻¹' {y | 0 < dot (y - p) n} = {z : ℂ | 0 < z.re} := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, hre]
      exact ⟨fun h => (pos_iff_pos_of_mul_pos h).1 hnn, fun h => mul_pos hnn h⟩
    rw [this]
    simp only [hgrad]
    rw [(halfplane_std hζ hζc _).2, hwre]
    ring

theorem grad_eq_zero_of_notMem {η : ℂ → ℝ} {y : ℂ} (hy : y ∉ tsupport η) : grad η y = 0 := by
  have : fderiv ℝ η y = 0 := by
    by_contra h
    exact hy (support_fderiv_subset ℝ h)
  simp [grad, this]
  rfl

/-- Two set integrals agree when sets and integrands agree where the integrand can be nonzero. -/
theorem setIntegral_congr_local {A B O : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f g : ℂ → ℝ} (hAB : ∀ y ∈ O, (y ∈ A ↔ y ∈ B)) (hf : ∀ y ∉ O, f y = 0) (hg : ∀ y ∉ O, g y = 0)
    (hfg : ∀ y ∈ A, y ∈ O → f y = g y) : ∫ y in A, f y = ∫ y in B, g y := by
  rw [← integral_indicator hA, ← integral_indicator hB]
  congr 1
  funext y
  by_cases hy : y ∈ O
  · by_cases hyA : y ∈ A
    · rw [indicator_of_mem hyA, indicator_of_mem ((hAB y hy).1 hyA), hfg y hyA hy]
    · rw [indicator_of_notMem hyA, indicator_of_notMem (fun h => hyA ((hAB y hy).2 h))]
  · simp only [indicator, hf y hy, hg y hy, ite_self]

/-- The frame of a wedge side in the direction `±θ`: `τ` points along the side away from the
vertex and `ν` into the fluid. -/
def IsFrame (θ : ℝ) (τ ν : ℂ) : Prop :=
  (τ = ⟨Real.cos θ, Real.sin θ⟩ ∧ ν = ⟨-Real.sin θ, Real.cos θ⟩) ∨
  (τ = ⟨Real.cos θ, -Real.sin θ⟩ ∧ ν = ⟨-Real.sin θ, -Real.cos θ⟩)

/-- `(G, ψ)` has a wedge piece: near some point `p` of a line parallel to a wedge side the fluid
side lies in `G`, and the slip condition holds weakly there. The piece need not lie on `∂G`:
points on the other side of the line may belong to `G` too. -/
def HasWedgePiece (γ u θ : ℝ) (G : Set ℂ) (ψ : ℂ → ℝ) : Prop :=
  ∃ τ ν p : ℂ, ∃ O : Set ℂ, IsFrame θ τ ν ∧ IsOpen O ∧ p ∈ O ∧
    (∀ y ∈ O, 0 < dot (y - p) ν → y ∈ G) ∧
    ∀ η : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ O →
      ∫ y in {y | 0 < dot (y - p) ν}, dens γ u ‖grad ψ y‖ * dot (grad ψ y) (grad η y) = 0

/-- `(G, ψ)` has a shock piece: near some point of a graph `S = F(T)` over the wedge direction the
side below the graph lies in `G`. The graph need not lie on `∂G`: points above it may belong to `G`
too. Moreover `ψ` matches the linear upstream potential
`κ + u y₁` along the graph; and the equation `div (ρ Dψ) = 0` holds weakly across it, with the
upstream state (density `1`, velocity `(u,0)`) above the graph in that equation. -/
def HasShockPiece (γ u θ : ℝ) (G : Set ℂ) (ψ : ℂ → ℝ) : Prop :=
  ∃ τ ν : ℂ, ∃ F : ℝ → ℝ, ∃ T₀ κ : ℝ, ∃ O : Set ℂ, IsFrame θ τ ν ∧ Continuous F ∧ IsOpen O ∧
    (T₀ * τ + F T₀ * ν ∈ O) ∧
    (∀ y ∈ O, dot y ν < F (dot y τ) → y ∈ G) ∧
    (∀ y ∈ O, dot y ν = F (dot y τ) → Tendsto ψ (𝓝[G] y) (𝓝 (κ + u * y.re))) ∧
    ∀ η : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ O →
      (∫ y in {y | dot y ν < F (dot y τ)},
          dens γ u ‖grad ψ y‖ * dot (grad ψ y) (grad η y)) +
        (∫ y in {y | F (dot y τ) < dot y ν}, 1 * dot (u : ℂ) (grad η y)) = 0

variable {γ u : ℝ}

theorem dens_pos {s : ℝ} (hs : Subsonic γ u s) : 0 < dens γ u s :=
  Real.rpow_pos_of_pos hs.pos _

theorem mem_linesV_of_wedgePiece {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) {G : Set ℂ}
    {ψ : ℂ → ℝ} {q : ℂ} (hq : Subsonic γ u ‖q‖) (hconst : ∀ y ∈ G, grad ψ y = q)
    (h : HasWedgePiece γ u θ G ψ) : q ∈ linesV θ := by
  obtain ⟨τ, ν, p, O, hfr, hO, hp, hG, hw⟩ := h
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hν : ν ≠ 0 := by
    rcases hfr with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro h <;> have := congrArg Complex.re h <;>
      simp at this <;> linarith
  obtain ⟨η, h1η, h2η, h3η, c, hc, hη⟩ := halfplane_test hν hO hp
  have hmeas : MeasurableSet {y : ℂ | 0 < dot (y - p) ν} :=
    (isOpen_lt continuous_const (by unfold dot; fun_prop)).measurableSet
  have e := hw η h1η h2η h3η
  rw [setIntegral_congr_local (O := O) hmeas hmeas (g := fun y => dot (dens γ u ‖q‖ * q) (grad η y))
    (fun _ _ => Iff.rfl) (fun y hy => by simp [grad_eq_zero_of_notMem (fun h => hy (h3η h)), dot])
    (fun y hy => by simp [grad_eq_zero_of_notMem (fun h => hy (h3η h)), dot])
    (fun y hy hyO => by
      rw [hconst y (hG y hyO hy)]
      simp only [dot, re_ofReal_mul, im_ofReal_mul]; ring), (hη _).2] at e
  have e2 : dot q ν = 0 := by
    have : c * (dens γ u ‖q‖ * dot q ν) = 0 := by
      simp only [dot, re_ofReal_mul, im_ofReal_mul] at e ⊢
      linarith
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc))).resolve_left (dens_pos hq).ne'
  rw [linesV, mem_ofPred_eq, ← abs_of_pos hcos, ← abs_of_pos hsin, ← abs_mul, ← abs_mul]
  rcases hfr with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp only [dot] at e2
  · congr 1; linarith
  · rw [← abs_neg]; congr 1; linarith

/-- On a connected open set a `C²` function with constant gradient `q` is affine. -/
theorem affine_of_grad_const {G : Set ℂ} (hG : IsOpen G) (hGc : IsConnected G) {ψ : ℂ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ G) {q : ℂ} (hconst : ∀ y ∈ G, grad ψ y = q) :
    ∃ c, ∀ y ∈ G, ψ y = c + dot q y := by
  let ℓ : ℂ →L[ℝ] ℝ := q.re • reCLM + q.im • imCLM
  have hℓ : ∀ y, ℓ y = dot q y := fun y => by simp [ℓ, dot]
  have hd : ∀ y ∈ G, HasFDerivAt (fun y => ψ y - ℓ y) (0 : ℂ →L[ℝ] ℝ) y := by
    intro y hy
    have h1 := ((hψ.contDiffAt (hG.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : fderiv ℝ ψ y = ℓ := by
      ext v
      rw [fderiv_apply_eq, hconst y hy, hℓ]
      simp only [dot]; ring
    have := h1.sub (ℓ.hasFDerivAt (x := y))
    rwa [h2, sub_self] at this
  obtain ⟨c, hc⟩ := hG.exists_is_const_of_fderiv_eq_zero hGc.isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).fderiv)
  exact ⟨c, fun y hy => by have := hc y hy; rw [hℓ] at this; linarith⟩

theorem IsFrame.facts {θ : ℝ} {τ ν : ℂ} (h : IsFrame θ τ ν) :
    dot τ τ = 1 ∧ dot ν ν = 1 ∧ dot τ ν = 0 ∧ dot ν τ = 0 ∧
      ∀ w y : ℂ, dot w y = dot w τ * dot y τ + dot w ν * dot y ν := by
  have hcs := Real.sin_sq_add_cos_sq θ
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [dot] <;>
    refine ⟨by linarith, by linarith, by ring, by ring, fun w y => ?_⟩ <;>
    linear_combination (-(w.re * y.re + w.im * y.im)) * hcs

theorem mem_polarA_of_shockPiece (hγ : 1 < γ) (hu : 1 < u) {θ : ℝ} {G : Set ℂ} (hGo : IsOpen G)
    (hGc : IsConnected G) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ G) {q : ℂ}
    (hq : Subsonic γ u ‖q‖) (hconst : ∀ y ∈ G, grad ψ y = q)
    (h : HasShockPiece γ u θ G ψ) : q ∈ polarA γ u := by
  obtain ⟨τ, ν, F, T₀, κ, O, hfr, hF, hO, hpO, hG, htr, hw⟩ := h
  obtain ⟨hττ, hνν, hτν, hντ, hdec⟩ := hfr.facts
  obtain ⟨c, hc⟩ := affine_of_grad_const hGo hGc hψ hconst
  have hdc : ∀ a : ℂ, Continuous fun y : ℂ => dot y a := fun a => by unfold dot; fun_prop
  have hdc' : ∀ a : ℂ, Continuous fun y : ℂ => dot a y := fun a => by unfold dot; fun_prop
  have hadd : ∀ a b d : ℂ, dot (a + b) d = dot a d + dot b d := fun a b d => by
    simp only [dot, add_re, add_im]; ring
  have hsmul : ∀ (t : ℝ) (a d : ℂ), dot (t * a) d = t * dot a d := fun t a d => by
    simp only [dot, re_ofReal_mul, im_ofReal_mul]; ring
  set w : ℂ := q - u with hwdef
  have hwne : w ≠ 0 := by
    intro h
    have h2 := hq.lt hγ hu
    rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_eq_abs] at h2
    exact absurd h2 (not_lt.2 (le_abs_self u))
  -- the matching condition on the graph
  have hline : ∀ y ∈ O, dot y ν = F (dot y τ) → dot w y = κ - c := by
    intro y hyO hyF
    have hcl : y ∈ closure G := by
      have hcurve : Tendsto (fun t : ℝ => y + (t : ℂ) * ν) (𝓝[<] 0) (𝓝 y) := by
        have : Continuous fun t : ℝ => y + (t : ℂ) * ν := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hcurve ?_
      filter_upwards [hcurve.eventually (hO.mem_nhds hyO), self_mem_nhdsWithin] with t ht ht0
      refine hG _ ht ?_
      rw [hadd, hadd, hsmul, hsmul, hνν, hντ, mul_zero, add_zero, ← hyF]
      have : t < 0 := ht0
      linarith
    have : (𝓝[G] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have h1 := htr y hyO hyF
    have h2 : Tendsto ψ (𝓝[G] y) (𝓝 (c + dot q y)) := by
      have : Tendsto (fun y => c + dot q y) (𝓝[G] y) (𝓝 (c + dot q y)) :=
        ((continuous_const.add (hdc' q)).tendsto y).mono_left nhdsWithin_le_nhds
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hc z hz).symm
    have h3 := tendsto_nhds_unique h1 h2
    simp only [hwdef, dot, sub_re, sub_im, ofReal_re, ofReal_im] at h3 ⊢
    linarith
  -- points of the graph near `T₀`
  let P : ℝ → ℂ := fun T => T * τ + F T * ν
  have hPc : Continuous P := by simp only [P]; fun_prop
  have hPτ : ∀ T, dot (P T) τ = T := fun T => by
    simp only [P]; rw [hadd, hsmul, hsmul, hττ, hντ]; ring
  have hPν : ∀ T, dot (P T) ν = F T := fun T => by
    simp only [P]; rw [hadd, hsmul, hsmul, hτν, hνν]; ring
  have hPline : ∀ T, P T ∈ O → dot w τ * T + dot w ν * F T = κ - c := by
    intro T hT
    have := hline (P T) hT (by rw [hPν, hPτ])
    rwa [hdec w (P T), hPτ, hPν] at this
  have hnear : ∀ᶠ T in 𝓝 T₀, P T ∈ O := (hPc.tendsto T₀).eventually (hO.mem_nhds hpO)
  have hβ : dot w ν ≠ 0 := by
    intro hβ
    have hα : dot w τ ≠ 0 := by
      intro hα
      have hz := hdec w w
      rw [hα, hβ] at hz
      apply hwne
      have hsq : w.re * w.re + w.im * w.im = 0 := by simpa [dot] using hz
      apply Complex.ext
      · simp only [zero_re]; nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
      · simp only [zero_im]; nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    have e1 := hPline T₀ hpO
    have e2 := hPline (T₀ + δ / 2) (hball (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith))
    rw [hβ] at e1 e2
    have : dot w τ * (δ / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hα h
    · linarith
  -- a smaller neighbourhood where the graph is the line `w · y = κ - c`
  set p := P T₀ with hpdef
  let O' : Set ℂ := O ∩ {y | P (dot y τ) ∈ O}
  have hO' : IsOpen O' := hO.inter (hO.preimage (hPc.comp (hdc τ)))
  have hpO' : p ∈ O' := ⟨hpO, by simp only [mem_ofPred_eq, hpdef, hPτ]; exact hpO⟩
  have hsub : ∀ y ∈ O', dot w (y - p) = dot w ν * (dot y ν - F (dot y τ)) := by
    intro y hy
    have e1 := hPline _ hy.2
    have e2 := hline p hpO (by rw [hpdef, hPν, hPτ])
    have e3 := hdec w y
    have e4 : dot w (y - p) = dot w y - dot w p := by
      simp only [dot, sub_re, sub_im]; ring
    rw [e4, e2, e3]
    linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, 0 < σ * dot w ν := ⟨dot w ν, mul_self_pos.2 hβ⟩
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  set n : ℂ := σ * w with hndef
  have hn : n ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hσ0) hwne
  have hn' : ∀ a : ℂ, dot a n = σ * dot w a := fun a => by
    simp only [hndef, dot, re_ofReal_mul, im_ofReal_mul]; ring
  have hyn : ∀ y ∈ O', dot (y - p) n = σ * dot w ν * (dot y ν - F (dot y τ)) := by
    intro y hy
    rw [hn', hsub y hy]; ring
  obtain ⟨η, h1η, h2η, h3η, d, hd, hη⟩ := halfplane_test hn hO' hpO'
  have hgz : ∀ y ∉ O', grad η y = 0 := fun y hy => grad_eq_zero_of_notMem fun h => hy (h3η h)
  have m1 : MeasurableSet {y : ℂ | dot y ν < F (dot y τ)} :=
    (isOpen_lt (hdc ν) (hF.comp (hdc τ))).measurableSet
  have m2 : MeasurableSet {y : ℂ | F (dot y τ) < dot y ν} :=
    (isOpen_lt (hF.comp (hdc τ)) (hdc ν)).measurableSet
  have hdcp : Continuous fun y : ℂ => dot (y - p) n := (hdc n).comp (by fun_prop)
  have m3 : MeasurableSet {y : ℂ | dot (y - p) n < 0} :=
    (isOpen_lt hdcp continuous_const).measurableSet
  have m4 : MeasurableSet {y : ℂ | 0 < dot (y - p) n} :=
    (isOpen_lt continuous_const hdcp).measurableSet
  have e := hw η h1η h2η (h3η.trans inter_subset_left)
  rw [setIntegral_congr_local (O := O') m1 m3 (g := fun y => dot (dens γ u ‖q‖ * q) (grad η y))
      (fun y hy => by
        simp only [mem_ofPred_eq, hyn y hy]
        constructor
        · intro h; exact mul_neg_of_pos_of_neg hσ (by linarith)
        · intro h; by_contra h'; push Not at h'
          exact absurd h (not_lt.2 (mul_nonneg hσ.le (by linarith))))
      (fun y hy => by simp [hgz y hy, dot]) (fun y hy => by simp [hgz y hy, dot])
      (fun y hy hyO => by
        rw [hconst y (hG y hyO.1 hy)]
        simp only [dot, re_ofReal_mul, im_ofReal_mul]; ring), (hη _).1,
    setIntegral_congr_local (O := O') m2 m4 (g := fun y => dot (u : ℂ) (grad η y))
      (fun y hy => by
        simp only [mem_ofPred_eq, hyn y hy]
        constructor
        · intro h; exact mul_pos hσ (by linarith)
        · intro h; have := (pos_iff_pos_of_mul_pos h).1 hσ; linarith)
      (fun y hy => by simp [hgz y hy, dot]) (fun y hy => by simp [hgz y hy, dot])
      (fun y _ _ => by rw [one_mul]), (hη _).2] at e
  have e2 : dens γ u ‖q‖ * dot w q - dot w u = 0 := by
    have h1 : d * σ * (dens γ u ‖q‖ * dot w q - dot w u) = 0 := by
      rw [hn', hn'] at e
      have : dot w (dens γ u ‖q‖ * q) = dens γ u ‖q‖ * dot w q := by
        simp only [dot, re_ofReal_mul, im_ofReal_mul]; ring
      rw [this] at e
      linarith
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hd hσ0)
  refine ⟨hq, (isShockState_iff hγ hu hq).2 ?_⟩
  have hns : ‖q‖ ^ 2 = q.re * q.re + q.im * q.im := by rw [Complex.sq_norm, normSq_apply]
  simp only [hwdef, dot, sub_re, sub_im, ofReal_re, ofReal_im] at e2
  rw [hns]
  linarith

end WedgeShock
