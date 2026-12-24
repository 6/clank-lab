import WedgeShock.Interior
import WedgeShock.Pieces

/-! # Passage to the limit in the weak equation at the boundary pieces (Step 2)

The weak equation is rescaled by a change of variables; the limit is taken by dominated
convergence, off the limit graph (a null set). No convergence of gradients up to the shock or the
wedge is used. -/

open Set Filter Topology Complex MeasureTheory

namespace WedgeShock

variable {γ u : ℝ}

theorem abs_dot_le_mul (a b : ℂ) : |dot a b| ≤ ‖a‖ * ‖b‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [dot]
  nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]

/-- The graph of a continuous function over a wedge direction is a null set. -/
theorem graph_null (θ : ℝ) {H : ℝ → ℝ} (hH : Continuous H) :
    volume {y : ℂ | dot y (nuV θ) = H (dot y (tauV θ))} = 0 := by
  have hf := (isFrame_upper θ).facts
  have hν : ‖nuV θ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_frame θ, hf.2.1, hf.2.2.2.1]; norm_num
  have hc : IsClosed {y : ℂ | dot y (nuV θ) = H (dot y (tauV θ))} :=
    isClosed_eq (Zoom.continuous_dot_left _) (hH.comp (Zoom.continuous_dot_left _))
  refine Measure.addHaar_eq_zero_of_disjoint_translates volume
    (u := fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * nuV θ) ?_ ?_ hc.measurableSet
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, norm_mul, hν, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Nat.one_div_pos_of_nat]
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    simp only [singleton_add, mem_image, mem_ofPred_eq] at hz1 hz2
    obtain ⟨a, ha, rfl⟩ := hz1
    obtain ⟨b, hb, hab⟩ := hz2
    have hsub : ∀ (t : ℝ) (a w : ℂ), dot (t * nuV θ + a) w = t * dot (nuV θ) w + dot a w :=
      fun t a w => by simp only [dot, add_re, add_im, re_ofReal_mul, im_ofReal_mul]; ring
    have h1 := congrArg (fun z => dot z (tauV θ)) hab
    have h2 := congrArg (fun z => dot z (nuV θ)) hab
    simp only [hsub, hf.2.2.2.1, hf.2.1, mul_zero, zero_add, mul_one, ha, hb] at h1 h2
    rw [h1] at h2
    have h3 : 1 / ((n : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by linarith
    apply hmn
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hn.ne' hm.ne'] at h3
    have : (m : ℝ) = n := by linarith
    exact_mod_cast this

/-- Change of variables `x = a + R y` in the plane. -/
theorem integral_affine (f : ℂ → ℝ) (a : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫ y : ℂ, f (a + R * y) = (R ^ 2)⁻¹ * ∫ x, f x := by
  have h1 := Measure.integral_comp_smul (volume : Measure ℂ) (fun z => f (a + z)) R
  rw [integral_add_left_eq_self, Complex.finrank_real_complex, smul_eq_mul,
    abs_of_pos (by positivity)] at h1
  simpa [real_smul] using h1

/-- A set integral of a function supported in a ball only sees the set inside the ball. -/
theorem setIntegral_ball {S B : Set ℂ} (hB : MeasurableSet B) (hSB : MeasurableSet (S ∩ B))
    {f : ℂ → ℝ} (hf : ∀ x ∉ B, f x = 0) : ∫ x in S, f x = ∫ x, (S ∩ B).indicator f x := by
  have h1 : f = B.indicator f := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hf x hx]
  conv_lhs => rw [h1]
  rw [integral_indicator hB, Measure.restrict_restrict hB, integral_indicator hSB, inter_comm]

namespace ZoomPDE

variable {θ δ μ : ℝ} {K L : NNReal} {F : ℕ → Flow} {g : ℕ → ℝ → ℝ} {x : ℕ → ℂ}

theorem isOpen_region_ball (h : ZoomPDE γ u θ δ μ K L F g x) (n : ℕ) :
    IsOpen (region (F n) ∩ Metric.ball 0 δ) := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨h1, h2⟩
  exact inter_mem (h.zoom.region_mem_nhds n h1 (mem_ball_zero_iff.1 h2))
    (Metric.isOpen_ball.mem_nhds h2)

theorem measurable_outer_ball (h : ZoomPDE γ u θ δ μ K L F g x) (n : ℕ) :
    MeasurableSet (outer (F n) ∩ Metric.ball 0 δ) := by
  have e1 : outer (F n) ∩ Metric.ball 0 δ =
      ({x | 0 < coordS (F n).θ x} ∩ Metric.ball 0 δ) \ (region (F n) ∩ Metric.ball 0 δ) := by
    ext a; simp only [outer, mem_inter_iff, Set.mem_sdiff]; tauto
  rw [e1]
  have cS : Continuous (coordS (F n).θ) := by unfold coordS; fun_prop
  exact ((isOpen_lt continuous_const cS).inter Metric.isOpen_ball).measurableSet.diff
    (h.isOpen_region_ball n).measurableSet

/-- The two integrands of the rescaled weak equation. -/
noncomputable def inner (γ u : ℝ) (F : ℕ → Flow) (x : ℕ → ℂ) (η : ℂ → ℝ) (n : ℕ) (y : ℂ) : ℝ :=
  pseudoDens γ u ‖grad (F n).φ (zoomPt F x n y)‖ ((F n).φ (zoomPt F x n y)) *
    (dot (grad (F n).φ (zoomPt F x n y)) (grad η y) - 2 * clearance (F n) (x n) * η y)

noncomputable def upper (u : ℝ) (F : ℕ → Flow) (x : ℕ → ℂ) (η : ℂ → ℝ) (n : ℕ) (y : ℂ) : ℝ :=
  dot ((u : ℂ) - zoomPt F x n y) (grad η y) - 2 * clearance (F n) (x n) * η y

theorem zoom_ball (h : ZoomPDE γ u θ δ μ K L F g x) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ y, ‖y‖ ≤ M → ‖zoomPt F x n y‖ < δ := by
  have h1 := h.zoom.tendsto.norm.add (h.zoom.clearance_tendsto.mul_const M)
  rw [norm_zero, zero_mul, add_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds h.zoom.δ_pos)] with n hn y hy
  have hR := h.zoom.clearance_pos n
  refine lt_of_le_of_lt ?_ hn
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  gcongr

/-- The weak equation in the rescaled variables. -/
theorem weak_zoom (h : ZoomPDE γ u θ δ μ K L F g x) {η : ℂ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hc : HasCompactSupport η) : ∀ᶠ n in atTop,
    (∫ y, (zoomPt F x n ⁻¹' (region (F n) ∩ Metric.ball 0 δ)).indicator (inner γ u F x η n) y) +
      ∫ y, (zoomPt F x n ⁻¹' (outer (F n) ∩ Metric.ball 0 δ)).indicator (upper u F x η n) y
      = 0 := by
  obtain ⟨M, hM⟩ := hc.isBounded.exists_norm_le
  filter_upwards [h.zoom_ball M] with n hn
  have hR := h.zoom.clearance_pos n
  set R := clearance (F n) (x n) with hRdef
  have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  -- the transported test function
  let ζ : ℂ → ℝ := fun a => η (((-(R⁻¹ : ℝ) : ℝ) : ℂ) * x n + (R⁻¹ : ℝ) * a)
  have hback : ∀ y, ((-(R⁻¹ : ℝ) : ℝ) : ℂ) * x n + (R⁻¹ : ℝ) * zoomPt F x n y = y := by
    intro y
    simp only [zoomPt, ← hRdef, ofReal_neg, ofReal_inv]; field_simp; ring
  have hforw : ∀ a, zoomPt F x n (((-(R⁻¹ : ℝ) : ℝ) : ℂ) * x n + (R⁻¹ : ℝ) * a) = a := by
    intro a
    simp only [zoomPt, ← hRdef, ofReal_neg, ofReal_inv]; field_simp; ring
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ :=
    hη.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hζη : ∀ y, ζ (zoomPt F x n y) = η y := fun y => by simp only [ζ, hback]
  have hζg : ∀ y, grad ζ (zoomPt F x n y) = (R⁻¹ : ℝ) * grad η y := by
    intro y
    have h1 : fderiv ℝ ζ (zoomPt F x n y) = R⁻¹ • fderiv ℝ η y := by
      have := fderiv_comp_affine η (((-(R⁻¹ : ℝ) : ℝ) : ℂ) * x n) R⁻¹ (zoomPt F x n y)
      rwa [hback] at this
    apply Complex.ext <;> simp only [grad, h1, smul_apply, smul_eq_mul, re_ofReal_mul,
      im_ofReal_mul]
  have hsupp : tsupport ζ ⊆ zoomPt F x n '' tsupport η := by
    refine closure_minimal ?_ (hc.isCompact.image
      (contDiff_zoomPt F x n (k := 0)).continuous).isClosed
    intro a ha
    exact ⟨_, subset_closure (show _ ∈ Function.support η from ha), hforw a⟩
  have hζc : HasCompactSupport ζ := (hc.isCompact.image
    (contDiff_zoomPt F x n (k := 0)).continuous).of_isClosed_subset (isClosed_tsupport _) hsupp
  have hζb : tsupport ζ ⊆ Metric.ball 0 δ := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := hsupp ha
    exact mem_ball_zero_iff.2 (hn y (hM y hy))
  have h0 := h.weak n ζ hζ hζc hζb
  have hz1 : ∀ a ∉ Metric.ball (0 : ℂ) δ, ζ a = 0 := fun a ha =>
    image_eq_zero_of_notMem_tsupport fun h => ha (hζb h)
  have hz2 : ∀ a ∉ Metric.ball (0 : ℂ) δ, grad ζ a = 0 := fun a ha =>
    grad_eq_zero_of_notMem fun h => ha (hζb h)
  rw [setIntegral_ball measurableSet_ball (h.isOpen_region_ball n).measurableSet
      (fun a ha => by simp [hz1 a ha, hz2 a ha, dot]),
    setIntegral_ball measurableSet_ball (h.measurable_outer_ball n)
      (fun a ha => by simp [hz1 a ha, hz2 a ha, dot])] at h0
  have hdot : ∀ (w v : ℂ) (t : ℝ), dot w (t * v) = t * dot w v := fun w v t => by
    simp only [dot, re_ofReal_mul, im_ofReal_mul]; ring
  have key : ∀ (S : Set ℂ) (f f' : ℂ → ℝ), (∀ y, f (zoomPt F x n y) = R⁻¹ * f' y) →
      ∫ a, S.indicator f a = R * ∫ y, (zoomPt F x n ⁻¹' S).indicator f' y := by
    intro S f f' hff
    have h1 := integral_affine (S.indicator f) (x n) hR
    have h2 : ∀ y, S.indicator f (x n + R * y) =
        R⁻¹ * (zoomPt F x n ⁻¹' S).indicator f' y := by
      intro y
      by_cases hy : zoomPt F x n y ∈ S
      · rw [indicator_of_mem (show y ∈ zoomPt F x n ⁻¹' S from hy), ← hff]
        exact indicator_of_mem hy f
      · rw [indicator_of_notMem (show y ∉ zoomPt F x n ⁻¹' S from hy), mul_zero]
        exact indicator_of_notMem hy f
    simp only [h2, integral_const_mul] at h1
    field_simp at h1
    linarith
  have k1 := key (region (F n) ∩ Metric.ball 0 δ) (fun a => pseudoDens γ u ‖grad (F n).φ a‖
      ((F n).φ a) * (dot (grad (F n).φ a) (grad ζ a) - 2 * ζ a)) (inner γ u F x η n) (fun y => by
    simp only [hζη, hζg, hdot, inner, ← hRdef]; field_simp)
  have k2 := key (outer (F n) ∩ Metric.ball 0 δ)
      (fun a => dot ((u : ℂ) - a) (grad ζ a) - 2 * ζ a) (upper u F x η n) (fun y => by
    simp only [hζη, hζg, hdot, upper, ← hRdef]; field_simp)
  rw [k1, k2, ← mul_add] at h0
  exact (mul_eq_zero.1 h0).resolve_left hR.ne'

/-- Uniform bounds on bounded sets of rescaled points. -/
theorem bounds_eventually (hγ : 1 < γ) (h : ZoomPDE γ u θ δ μ K L F g x) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ y, ‖y‖ ≤ M → zoomPt F x n y ∈ region (F n) →
      0 ≤ pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y)‖ ((F n).φ (zoomPt F x n y)) ∧
      pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y)‖ ((F n).φ (zoomPt F x n y)) ≤
        2 + (γ - 1) / 2 * u ^ 2 ∧
      ‖grad (F n).φ (zoomPt F x n y)‖ ≤ 2 + (γ - 1) / 2 * u ^ 2 := by
  have hγ' : 0 < γ - 1 := by linarith
  have hsm : ∀ᶠ n in atTop,
      (γ - 1) * (|(F n).φ (x n)| + clearance (F n) (x n) * (L * M)) < 1 / 2 := by
    have h1 := ((h.phi_zero.abs.add (h.zoom.clearance_tendsto.mul_const (L * M))).const_mul (γ - 1))
    simp only [abs_zero, zero_mul, add_zero, mul_zero] at h1
    exact h1.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h.zoom_ball M, hsm] with n hn hsn y hy hyr
  have hR := h.zoom.clearance_pos n
  obtain ⟨e1, e2⟩ := h.ell n _ hyr (hn y hy)
  have h2 := h.abs_psi_le n (y := y) (y' := 0) (subset_closure hyr) (hn y hy)
    (subset_closure (by simpa [zoomPt] using h.zoom.mem n)) (by simpa [zoomPt] using h.x_lt n)
  rw [psi_zero, sub_zero, sub_zero] at h2
  have h3 : |psi F x n y| ≤ L * M := h2.trans (by gcongr)
  have h5 : |(F n).φ (zoomPt F x n y)| ≤
      |(F n).φ (x n)| + clearance (F n) (x n) * (L * M) := by
    rw [phi_eq_psi hR]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hR]
    gcongr
  obtain ⟨-, s2, s3⟩ := sound_bounds hγ h.μ_pos h.μ_lt
    ((mul_le_mul_of_nonneg_left h5 hγ'.le).trans hsn.le) e1 e2
  refine ⟨e1, s2, ?_⟩
  have : 0 ≤ (γ - 1) / 2 * u ^ 2 := by positivity
  nlinarith [norm_nonneg (grad (F n).φ (zoomPt F x n y))]

theorem continuous_grad {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) : Continuous (grad η) := by
  have e1 : grad η = fun y => (fderiv ℝ η y 1 : ℂ) + (fderiv ℝ η y I : ℂ) * I := by
    funext y; apply Complex.ext <;> simp [grad]
  rw [e1]
  have h1 := continuous_fderiv_apply hη 1
  have h2 := continuous_fderiv_apply hη I
  fun_prop

theorem continuousAt_grad {φ : ℂ → ℝ} {a : ℂ} (h : ContDiffAt ℝ 2 φ a) :
    ContinuousAt (grad φ) a := by
  have e1 : grad φ = fun y => (fderiv ℝ φ y 1 : ℂ) + (fderiv ℝ φ y I : ℂ) * I := by
    funext y; apply Complex.ext <;> simp [grad]
  rw [e1]
  have h1 := (contDiffAt_fderiv_apply h 1).continuousAt
  have h2 := (contDiffAt_fderiv_apply h I).continuousAt
  fun_prop

/-- **The limit of the weak equation.** `O` is split, up to a null set, into a part `P` of the
limit domain, a part `N` that is eventually in the upstream state, and a part that is eventually
in the wedge. -/
theorem weak_limit (hγ : 1 < γ) (hest : InteriorEstimate)
    (h : ZoomPDE γ u θ δ μ K L F g x) {Ψ : ℂ → ℝ}
    (hΨ : ∀ y ∈ Zoom.Dom F x, Tendsto (fun n => psi F x n y) atTop (𝓝 (Ψ y)))
    {O P N : Set ℂ} (hPm : MeasurableSet P) (hNm : MeasurableSet N)
    (hP : ∀ y ∈ O, y ∈ P → y ∈ Zoom.Dom F x)
    (hN : ∀ y ∈ O, y ∈ N → ∀ᶠ n in atTop, zoomPt F x n y ∈ outer (F n))
    (hZ : ∀ᵐ y, y ∈ O → y ∉ P → y ∉ N →
      ∀ᶠ n in atTop, zoomPt F x n y ∉ region (F n) ∧ zoomPt F x n y ∉ outer (F n))
    {η : ℂ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hc : HasCompactSupport η) (hηO : tsupport η ⊆ O) :
    (∫ y in P, dens γ u ‖grad Ψ y‖ * dot (grad Ψ y) (grad η y)) +
      ∫ y in N, 1 * dot (u : ℂ) (grad η y) = 0 := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  have hγ' : 0 < γ - 1 := by linarith
  have hexp : 0 ≤ 1 / (γ - 1) := (one_div_pos.2 hγ').le
  obtain ⟨M, hM⟩ := hc.isBounded.exists_norm_le
  have hη0 : ∀ y ∉ O, η y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hηO h)
  have hg0 : ∀ y ∉ O, grad η y = 0 := fun y hy => grad_eq_zero_of_notMem fun h => hy (hηO h)
  have hηM : ∀ y, ¬ ‖y‖ ≤ M → η y = 0 ∧ grad η y = 0 := fun y hy =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => hy (hM y h),
      grad_eq_zero_of_notMem fun h => hy (hM y h)⟩
  have hcg := continuous_grad hη1
  have hgc : HasCompactSupport (grad η) := by
    refine hc.mono' fun y hy => ?_
    by_contra h
    exact hy (grad_eq_zero_of_notMem h)
  have hzc : ∀ n, Continuous (zoomPt F x n) := fun n =>
    (contDiff_zoomPt F x n (k := 0)).continuous
  set W := 2 + (γ - 1) / 2 * u ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  -- dominating functions
  have hdom : ∀ A B : ℝ, Integrable fun y => A * (‖grad η y‖ * B + 2 * |η y|) := by
    intro A B
    refine (((hcg.norm.integrable_of_hasCompactSupport hgc.norm).mul_const B).add
      ((hη1.continuous.abs.integrable_of_hasCompactSupport ?_).const_mul 2)).const_mul A
    exact hc.comp_left (g := fun t : ℝ => |t|) abs_zero
  have hR1 : ∀ᶠ n in atTop, clearance (F n) (x n) < 1 :=
    h.zoom.clearance_tendsto.eventually (gt_mem_nhds one_pos)
  have hterm : ∀ n, clearance (F n) (x n) < 1 → ∀ (p : ℂ) (B : ℝ) (y : ℂ), ‖p‖ ≤ B →
      |dot p (grad η y) - 2 * clearance (F n) (x n) * η y| ≤ ‖grad η y‖ * B + 2 * |η y| := by
    intro n hn p B y hp
    have hR := h.zoom.clearance_pos n
    have h1 := abs_dot_le_mul p (grad η y)
    have h2 : |2 * clearance (F n) (x n) * η y| ≤ 2 * |η y| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      gcongr; linarith
    calc _ ≤ |dot p (grad η y)| + |2 * clearance (F n) (x n) * η y| := abs_sub _ _
      _ ≤ ‖p‖ * ‖grad η y‖ + 2 * |η y| := add_le_add h1 h2
      _ ≤ _ := by rw [mul_comm]; gcongr
  -- the flow side
  have hI : Tendsto (fun n => ∫ y,
      (zoomPt F x n ⁻¹' (region (F n) ∩ Metric.ball 0 δ)).indicator (inner γ u F x η n) y) atTop
      (𝓝 (∫ y, P.indicator (fun y => dens γ u ‖grad Ψ y‖ * dot (grad Ψ y) (grad η y)) y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => W ^ (1 / (γ - 1)) * (‖grad η y‖ * W + 2 * |η y|)) ?_ ?_ (hdom _ _) ?_
    · refine Eventually.of_forall fun n => ?_
      have ho : IsOpen (zoomPt F x n ⁻¹' (region (F n) ∩ Metric.ball 0 δ)) :=
        (h.isOpen_region_ball n).preimage (hzc n)
      refine (aestronglyMeasurable_indicator_iff ho.measurableSet).2
        (ContinuousOn.aestronglyMeasurable (fun y hy => ?_) ho.measurableSet)
      have hcd := (h.reg n _ hy.1 (mem_ball_zero_iff.1 hy.2)).1
      have c1 : ContinuousAt (fun y => grad (F n).φ (zoomPt F x n y)) y :=
        ContinuousAt.comp (continuousAt_grad hcd) (hzc n).continuousAt
      have c2 : ContinuousAt (fun y => (F n).φ (zoomPt F x n y)) y :=
        ContinuousAt.comp hcd.continuousAt (hzc n).continuousAt
      have c3 : ContinuousAt (fun y => pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y)‖
          ((F n).φ (zoomPt F x n y))) y := by
        unfold pseudoSoundSq soundSq
        fun_prop
      have c4 : ContinuousAt (fun y => dot (grad (F n).φ (zoomPt F x n y)) (grad η y)) y :=
        ContinuousAt.comp (f := fun y => (grad (F n).φ (zoomPt F x n y), grad η y))
          continuous_dot.continuousAt (c1.prodMk hcg.continuousAt)
      exact ((c3.rpow_const (Or.inr hexp)).mul (c4.sub
        (continuousAt_const.mul hη1.continuous.continuousAt))).continuousWithinAt
    · filter_upwards [h.bounds_eventually hγ M, hR1] with n hn hRn
      refine Eventually.of_forall fun y => ?_
      have hnn : 0 ≤ W ^ (1 / (γ - 1)) * (‖grad η y‖ * W + 2 * |η y|) := by positivity
      by_cases hy : y ∈ zoomPt F x n ⁻¹' (region (F n) ∩ Metric.ball 0 δ)
      · rw [indicator_of_mem hy, inner, Real.norm_eq_abs]
        by_cases hyM : ‖y‖ ≤ M
        · obtain ⟨s1, s2, s3⟩ := hn y hyM hy.1
          rw [abs_mul]
          have h1 : |pseudoDens γ u ‖grad (F n).φ (zoomPt F x n y)‖
              ((F n).φ (zoomPt F x n y))| ≤ W ^ (1 / (γ - 1)) := by
            rw [pseudoDens, abs_of_nonneg (Real.rpow_nonneg s1 _)]
            exact Real.rpow_le_rpow s1 s2 hexp
          exact mul_le_mul h1 (hterm n hRn _ _ _ s3) (abs_nonneg _) (by positivity)
        · obtain ⟨z1, z2⟩ := hηM y hyM
          rw [z1, z2]
          simp [dot]
      · rw [indicator_of_notMem hy, norm_zero]; exact hnn
    · filter_upwards [hZ] with y hyZ
      by_cases hyO : y ∈ O
      swap
      · have e1 : ∀ n, (zoomPt F x n ⁻¹' (region (F n) ∩ Metric.ball 0 δ)).indicator
            (inner γ u F x η n) y = 0 := fun n => by
          rw [indicator_apply_eq_zero]; intro _; simp [inner, hη0 y hyO, hg0 y hyO, dot]
        have e2 : P.indicator (fun y => dens γ u ‖grad Ψ y‖ * dot (grad Ψ y) (grad η y)) y = 0 := by
          rw [indicator_apply_eq_zero]; intro _; simp [hg0 y hyO, dot]
        simp only [e1, e2]; exact tendsto_const_nhds
      by_cases hyP : y ∈ P
      · have hD := hP y hyO hyP
        obtain ⟨-, hg, -⟩ := h.interior_limit hγ hest hΨ hD
        have hz : Tendsto (fun n => (F n).φ (zoomPt F x n y)) atTop (𝓝 0) := by
          have h1 := h.phi_zero.add (h.zoom.clearance_tendsto.mul (hΨ y hD))
          simp only [zero_mul, add_zero] at h1
          exact h1.congr fun n => (phi_eq_psi (h.zoom.clearance_pos n) y).symm
        have hS : Tendsto (fun n => pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y)‖
            ((F n).φ (zoomPt F x n y))) atTop (𝓝 (soundSq γ u ‖grad Ψ y‖)) := by
          have hc : Continuous fun q : ℂ => soundSq γ u ‖q‖ := by unfold soundSq; fun_prop
          have h1 := ((hc.tendsto _).comp hg).sub (hz.const_mul (γ - 1))
          rw [mul_zero, sub_zero] at h1
          exact h1
        have hd : Tendsto (fun n => dot (grad (F n).φ (zoomPt F x n y)) (grad η y)) atTop
            (𝓝 (dot (grad Ψ y) (grad η y))) :=
          (continuous_dot.tendsto (grad Ψ y, grad η y)).comp (hg.prodMk_nhds tendsto_const_nhds)
        have hlim := (hS.rpow_const (p := 1 / (γ - 1)) (Or.inr hexp)).mul
          (hd.sub ((h.zoom.clearance_tendsto.const_mul 2).mul_const (η y)))
        rw [mul_zero, zero_mul, sub_zero] at hlim
        rw [indicator_of_mem hyP]
        refine hlim.congr' ?_
        filter_upwards [Zoom.Dom_eventually hD, h.zoom_ball ‖y‖] with n h1 h2
        rw [indicator_of_mem (show y ∈ zoomPt F x n ⁻¹' (region (F n) ∩ Metric.ball 0 δ) from
          ⟨h1, mem_ball_zero_iff.2 (h2 y le_rfl)⟩)]
        rfl
      · rw [indicator_of_notMem hyP]
        have hev : ∀ᶠ n in atTop, zoomPt F x n y ∉ region (F n) := by
          by_cases hyN : y ∈ N
          · exact (hN y hyO hyN).mono fun n hn => hn.2
          · exact (hyZ hyO hyP hyN).mono fun n hn => hn.1
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        rw [indicator_of_notMem fun hh => hn hh.1]
  -- the upstream side
  have hJ : Tendsto (fun n => ∫ y,
      (zoomPt F x n ⁻¹' (outer (F n) ∩ Metric.ball 0 δ)).indicator (upper u F x η n) y) atTop
      (𝓝 (∫ y, N.indicator (fun y => 1 * dot (u : ℂ) (grad η y)) y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => 1 * (‖grad η y‖ * (|u| + δ) + 2 * |η y|)) ?_ ?_ (hdom _ _) ?_
    · refine Eventually.of_forall fun n => ?_
      refine (aestronglyMeasurable_indicator_iff
        ((h.measurable_outer_ball n).preimage (hzc n).measurable)).2
        (Continuous.aestronglyMeasurable ?_)
      have c4 : Continuous fun y => dot ((u : ℂ) - zoomPt F x n y) (grad η y) :=
        continuous_dot.comp ((continuous_const.sub (hzc n)).prodMk hcg)
      exact c4.sub (continuous_const.mul hη1.continuous)
    · filter_upwards [hR1] with n hRn
      refine Eventually.of_forall fun y => ?_
      have hδ := h.zoom.δ_pos
      by_cases hy : y ∈ zoomPt F x n ⁻¹' (outer (F n) ∩ Metric.ball 0 δ)
      · rw [indicator_of_mem hy, upper, Real.norm_eq_abs, one_mul]
        refine hterm n hRn _ _ _ ((norm_sub_le _ _).trans ?_)
        rw [Complex.norm_real, Real.norm_eq_abs]
        have := mem_ball_zero_iff.1 hy.2
        linarith
      · rw [indicator_of_notMem hy, norm_zero]; positivity
    · filter_upwards [hZ] with y hyZ
      by_cases hyO : y ∈ O
      swap
      · have e1 : ∀ n, (zoomPt F x n ⁻¹' (outer (F n) ∩ Metric.ball 0 δ)).indicator
            (upper u F x η n) y = 0 := fun n => by
          rw [indicator_apply_eq_zero]; intro _; simp [upper, hη0 y hyO, hg0 y hyO, dot]
        have e2 : N.indicator (fun y => 1 * dot (u : ℂ) (grad η y)) y = 0 := by
          rw [indicator_apply_eq_zero]; intro _; simp [hg0 y hyO, dot]
        simp only [e1, e2]; exact tendsto_const_nhds
      by_cases hyN : y ∈ N
      · have hz0 : Tendsto (fun n => zoomPt F x n y) atTop (𝓝 0) :=
          (h.zoom.tendsto_zoomPt y).comp (tendsto_id.prodMk tendsto_const_nhds)
        have hd : Tendsto (fun n => dot ((u : ℂ) - zoomPt F x n y) (grad η y)) atTop
            (𝓝 (dot ((u : ℂ) - 0) (grad η y))) :=
          (continuous_dot.tendsto ((u : ℂ) - 0, grad η y)).comp
            ((tendsto_const_nhds.sub hz0).prodMk_nhds tendsto_const_nhds)
        have hlim := hd.sub ((h.zoom.clearance_tendsto.const_mul 2).mul_const (η y))
        rw [mul_zero, zero_mul, sub_zero, sub_zero] at hlim
        rw [indicator_of_mem hyN, one_mul]
        refine hlim.congr' ?_
        filter_upwards [hN y hyO hyN, h.zoom_ball ‖y‖] with n h1 h2
        rw [indicator_of_mem (show y ∈ zoomPt F x n ⁻¹' (outer (F n) ∩ Metric.ball 0 δ) from
          ⟨h1, mem_ball_zero_iff.2 (h2 y le_rfl)⟩)]
        rfl
      · rw [indicator_of_notMem hyN]
        have hev : ∀ᶠ n in atTop, zoomPt F x n y ∉ outer (F n) := by
          by_cases hyP : y ∈ P
          · exact (Zoom.Dom_eventually (hP y hyO hyP)).mono fun n hn hh => hh.2 hn
          · exact (hyZ hyO hyP hyN).mono fun n hn => hn.2
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        rw [indicator_of_notMem fun hh => hn hh.1]
  have h0 := tendsto_nhds_unique ((hI.add hJ).congr' (h.weak_zoom hη hc)) tendsto_const_nhds
  rwa [integral_indicator hPm, integral_indicator hNm] at h0

/-- **Wedge piece.** The weak slip condition passes to the limit. -/
theorem hasWedgePiece (hγ : 1 < γ) (hest : InteriorEstimate)
    (h : ZoomPDE γ u θ δ μ K L F g x) {Ψ : ℂ → ℝ}
    (hΨ : ∀ y ∈ Zoom.Dom F x, Tendsto (fun n => psi F x n y) atTop (𝓝 (Ψ y)))
    {p : ℂ} {O : Set ℂ} (hw : Zoom.HasWedge θ F x p O) :
    HasWedgePiece γ u θ (Zoom.Comp F x) Ψ := by
  refine ⟨tauV θ, nuV θ, p, O, isFrame_upper θ, hw.isOpen, hw.mem, hw.above, fun η h1 h2 h3 => ?_⟩
  have hsub : ∀ y, dot (y - p) (nuV θ) = dot y (nuV θ) - dot p (nuV θ) := fun y => by
    simp only [dot, sub_re, sub_im]; ring
  have hcont : Continuous fun y : ℂ => dot (y - p) (nuV θ) :=
    (Zoom.continuous_dot_left _).comp (continuous_id.sub continuous_const)
  have hnull := graph_null θ (H := fun _ => dot p (nuV θ)) continuous_const
  have := h.weak_limit hγ hest hΨ (O := O) (P := {y | 0 < dot (y - p) (nuV θ)}) (N := ∅)
    (isOpen_lt continuous_const hcont).measurableSet MeasurableSet.empty
    (fun y hy hyP => Zoom.Comp_subset _ _ (hw.above y hy hyP)) (fun _ _ h => h.elim) ?_ h1 h2 h3
  · simpa using this
  · have hae : ∀ᵐ y : ℂ, dot y (nuV θ) ≠ dot p (nuV θ) := measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [hae] with y hy hyO hyP _
    have hneg : dot (y - p) (nuV θ) < 0 := by
      simp only [not_lt] at hyP
      refine lt_of_le_of_ne hyP fun h0 => hy ?_
      rw [hsub] at h0; linarith
    filter_upwards [hw.below y hyO hneg] with n hn
    exact ⟨fun hr => absurd hr.1 (not_lt.2 hn.le), fun hr => absurd hr.1 (not_lt.2 hn.le)⟩

/-- Points of the shock are limits of points of the flow region. -/
theorem shock_mem_closure {F : ℕ → Flow} (n : ℕ) {a : ℂ}
    (him : 0 < a.im) (h1 : 0 < coordS (F n).θ a) (h2 : -footT (F n) < coordT (F n).θ a)
    (h3 : coordS (F n).θ a = (F n).f (coordT (F n).θ a)) : a ∈ closure (region (F n)) := by
  have hf := (isFrame_upper (F n).θ).facts
  have hcurve : Tendsto (fun t : ℝ => a + (t : ℂ) * nuV (F n).θ) (𝓝[<] 0) (𝓝 a) := by
    have : Continuous fun t : ℝ => a + (t : ℂ) * nuV (F n).θ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hcurve ?_
  have ht0 : ∀ᶠ t : ℝ in 𝓝[<] 0, -coordS (F n).θ a < t :=
    nhdsWithin_le_nhds (lt_mem_nhds (by linarith))
  filter_upwards [hcurve.eventually (continuous_im.continuousAt.eventually (lt_mem_nhds him)),
    self_mem_nhdsWithin, ht0] with t t1 t2 t3
  have t2' : t < 0 := t2
  rw [coordS_eq him.le] at h1 h3 t3
  rw [coordT_eq him.le] at h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [coordS_eq t1.le, dot_add_mul, hf.2.1]; linarith
  · rw [coordT_eq t1.le, dot_add_mul, hf.2.2.2.1]; unfold footT at h2; linarith
  · rw [coordS_eq t1.le, coordT_eq t1.le, dot_add_mul, dot_add_mul, hf.2.1, hf.2.2.2.1, mul_zero,
      add_zero, ← h3]; linarith

/-- **Shock piece.** The limit potential matches the linear upstream potential along the limit
graph, and the weak equation across it passes to the limit. -/
theorem hasShockPiece (hγ : 1 < γ) (hest : InteriorEstimate)
    (h : ZoomPDE γ u θ δ μ K L F g x) {Ψe : ℕ → ℂ → ℝ} {Ψ : ℂ → ℝ}
    (hL : ∀ n, LipschitzWith L (Ψe n)) (hΨc : Continuous Ψ)
    (he : ∀ n y, zoomPt F x n y ∈ closure (region (F n)) → ‖zoomPt F x n y‖ < δ →
      psi F x n y = Ψe n y)
    (hlim : ∀ y, Tendsto (fun n => Ψe n y) atTop (𝓝 (Ψ y)))
    (hΨ : ∀ y ∈ Zoom.Dom F x, Tendsto (fun n => psi F x n y) atTop (𝓝 (Ψ y)))
    {H : ℝ → ℝ} {O : Set ℂ} (hw : Zoom.HasShock θ F x H O) :
    HasShockPiece γ u θ (Zoom.Comp F x) Ψ := by
  -- the constant of the linear potential
  let κ : ℕ → ℝ := fun n =>
    (u * (x n).re - ‖x n‖ ^ 2 / 2 - (F n).φ (x n)) / clearance (F n) (x n)
  have hκ : ∀ y ∈ O, dot y (nuV θ) = H (dot y (tauV θ)) →
      Tendsto κ atTop (𝓝 (Ψ y - u * y.re)) := by
    intro y hy hyH
    obtain ⟨w, hwy, hev⟩ := hw.on y hy hyH
    have h1 : Tendsto (fun n => Ψe n (w n)) atTop (𝓝 (Ψ y)) :=
      tendsto_comp_lipschitz hL (hlim y) hwy
    have hre : Tendsto (fun n => (w n).re) atTop (𝓝 y.re) := (continuous_re.tendsto y).comp hwy
    have h2 : Tendsto (fun n => dot (x n) (w n)) atTop (𝓝 0) := by
      have := (continuous_dot.tendsto (0, y)).comp (h.zoom.tendsto.prodMk_nhds hwy)
      simpa [dot, Function.comp_def] using this
    have h3 : Tendsto (fun n => clearance (F n) (x n) * (‖w n‖ ^ 2 / 2)) atTop (𝓝 0) := by
      have := h.zoom.clearance_tendsto.mul ((hwy.norm.pow 2).div_const 2)
      rwa [zero_mul] at this
    have h4 := ((h1.sub (hre.const_mul u)).add h2).add h3
    rw [add_zero, add_zero] at h4
    refine h4.congr' ?_
    have hjoint : Tendsto (fun n => (n, w n)) atTop (atTop ×ˢ 𝓝 y) := tendsto_id.prodMk hwy
    filter_upwards [hev, hjoint.eventually (h.zoom.zoom_small y)] with n hn hnδ
    obtain ⟨a1, a2, a3, a4⟩ := hn
    have hR := h.zoom.clearance_pos n
    have htr := h.trace n (zoomPt F x n (w n)) ⟨a3, a4⟩ hnδ
    rw [← he n (w n) (shock_mem_closure n a1 a2 a3 a4) hnδ, psi, htr]
    simp only [κ]
    have e1 : ‖zoomPt F x n (w n)‖ ^ 2 = ‖x n‖ ^ 2 +
        2 * clearance (F n) (x n) * dot (x n) (w n) +
        clearance (F n) (x n) ^ 2 * ‖w n‖ ^ 2 := by
      simp only [Complex.sq_norm, normSq_apply, zoomPt, dot, add_re, add_im, re_ofReal_mul,
        im_ofReal_mul]
      ring
    have e2 : (zoomPt F x n (w n)).re = (x n).re + clearance (F n) (x n) * (w n).re := by
      simp only [zoomPt, add_re, re_ofReal_mul]
    rw [e1, e2]
    field_simp
    ring
  obtain ⟨f1, f2⟩ := dot_frame θ 0 (H 0)
  set y₁ : ℂ := (0 : ℝ) * tauV θ + H 0 * nuV θ with hy₁
  have hκ₁ := hκ y₁ hw.mem (by rw [f1, f2])
  refine ⟨tauV θ, nuV θ, H, 0, Ψ y₁ - u * y₁.re, O, isFrame_upper θ, hw.cont, hw.isOpen, hw.mem,
    hw.below, fun y hy hyH => ?_, fun η h1 h2 h3 => ?_⟩
  · have h1 := tendsto_nhds_unique hκ₁ (hκ y hy hyH)
    have h2 : Ψ y₁ - u * y₁.re + u * y.re = Ψ y := by rw [h1]; ring
    rw [h2]
    exact (hΨc.tendsto y).mono_left nhdsWithin_le_nhds
  · have cS := Zoom.continuous_dot_left (nuV θ)
    have cT := hw.cont.comp (Zoom.continuous_dot_left (tauV θ))
    refine h.weak_limit hγ hest hΨ (O := O) (isOpen_lt cS cT).measurableSet
      (isOpen_lt cT cS).measurableSet
      (fun y hy hyP => Zoom.Comp_subset _ _ (hw.below y hy hyP))
      (fun y hy hyN => (hw.above y hy hyN).mono fun n hn => ⟨hn.2, hn.1⟩) ?_ h1 h2 h3
    have hae : ∀ᵐ y : ℂ, dot y (nuV θ) ≠ H (dot y (tauV θ)) :=
      measure_eq_zero_iff_ae_notMem.1 (graph_null θ hw.cont)
    filter_upwards [hae] with y hy _ hyP hyN
    simp only [not_lt] at hyP hyN
    exact absurd (le_antisymm hyN hyP) hy

end ZoomPDE

end WedgeShock
