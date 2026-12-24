import WedgeShock.Geometry
import WedgeShock.Equation
import WedgeShock.Estimate
import WedgeShock.Compact

/-! # The interior limit (Step 1)

The rescaled potentials solve quasilinear equations with uniformly controlled coefficients. The
cited interior estimate bounds them in `C^{2,1/2}` on small balls, so their pointwise limit is
`C²`, solves the steady equation, and the gradients converge at every point. -/

open Set Filter Topology Complex

namespace WedgeShock

variable {γ u : ℝ}

/-! ### Rescaled potentials -/

/-- The blow-up `ψⁿ(y) = (φⁿ(xⁿ + Rⁿ y) - φⁿ(xⁿ)) / Rⁿ`. -/
noncomputable def psi (F : ℕ → Flow) (x : ℕ → ℂ) (n : ℕ) (y : ℂ) : ℝ :=
  ((F n).φ (zoomPt F x n y) - (F n).φ (x n)) / clearance (F n) (x n)

theorem fderiv_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (a : ℂ) (R : ℝ) (y : ℂ) :
    fderiv ℝ (fun y : ℂ => f (a + R * y)) y = R • fderiv ℝ f (a + R * y) := by
  have h := fderiv_comp_smul (𝕜 := ℝ) (f := fun z => f (a + z)) (x := y) R
  simp only [real_smul] at h
  rw [h, fderiv_comp_add_left]

theorem fderiv_psi {F : ℕ → Flow} {x : ℕ → ℂ} {n : ℕ} (hR : 0 < clearance (F n) (x n)) (y : ℂ) :
    fderiv ℝ (psi F x n) y = fderiv ℝ (F n).φ (zoomPt F x n y) := by
  set R := clearance (F n) (x n) with hRd
  have e1 : psi F x n = R⁻¹ • fun y => (F n).φ (x n + R * y) - (F n).φ (x n) := by
    funext y; simp only [psi, zoomPt, Pi.smul_apply, smul_eq_mul, ← hRd]; field_simp
  rw [e1, fderiv_const_smul_field, Pi.smul_apply, fderiv_sub_const, fderiv_comp_affine, smul_smul,
    inv_mul_cancel₀ hR.ne', one_smul]
  rfl

theorem grad_psi {F : ℕ → Flow} {x : ℕ → ℂ} {n : ℕ} (hR : 0 < clearance (F n) (x n)) (y : ℂ) :
    grad (psi F x n) y = grad (F n).φ (zoomPt F x n y) := by
  simp only [grad, fderiv_psi hR]

theorem fderiv2_psi {F : ℕ → Flow} {x : ℕ → ℂ} {n : ℕ} (hR : 0 < clearance (F n) (x n)) (y : ℂ) :
    fderiv ℝ (fderiv ℝ (psi F x n)) y =
      clearance (F n) (x n) • fderiv ℝ (fderiv ℝ (F n).φ) (zoomPt F x n y) := by
  have e1 : fderiv ℝ (psi F x n) = fun y => fderiv ℝ (F n).φ (x n + clearance (F n) (x n) * y) :=
    funext fun y => fderiv_psi hR y
  rw [e1, fderiv_comp_affine]
  rfl

theorem hess_psi {F : ℕ → Flow} {x : ℕ → ℂ} {n : ℕ} (hR : 0 < clearance (F n) (x n)) (y : ℂ)
    (j k : Fin 2) : hess (psi F x n) y j k =
      clearance (F n) (x n) * hess (F n).φ (zoomPt F x n y) j k := by
  simp only [hess, fderiv2_psi hR, smul_apply, smul_eq_mul]

theorem contDiff_zoomPt (F : ℕ → Flow) (x : ℕ → ℂ) (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (zoomPt F x n) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem contDiffAt_psi {F : ℕ → Flow} {x : ℕ → ℂ} {n : ℕ} {y : ℂ}
    (h : ContDiffAt ℝ 2 (F n).φ (zoomPt F x n y)) : ContDiffAt ℝ 2 (psi F x n) y :=
  ((h.comp y (contDiff_zoomPt F x n).contDiffAt).sub contDiffAt_const).div_const _

theorem phi_eq_psi {F : ℕ → Flow} {x : ℕ → ℂ} {n : ℕ} (hR : 0 < clearance (F n) (x n)) (y : ℂ) :
    (F n).φ (zoomPt F x n y) = (F n).φ (x n) + clearance (F n) (x n) * psi F x n y := by
  rw [psi]; field_simp; ring

/-! ### The data of a blow-up with its uniform estimates -/

/-- `Zoom` together with the uniform estimates and the equation for each flow. -/
structure ZoomPDE (γ u θ δ μ : ℝ) (K L : NNReal) (F : ℕ → Flow) (g : ℕ → ℝ → ℝ) (x : ℕ → ℂ) :
    Prop where
  zoom : Zoom θ δ K F g x
  μ_pos : 0 < μ
  μ_lt : μ < 1
  lip : ∀ n, ∀ a ∈ closure (region (F n)), ‖a‖ < δ → ∀ b ∈ closure (region (F n)), ‖b‖ < δ →
    |(F n).φ a - (F n).φ b| ≤ L * ‖a - b‖
  ell : ∀ n, ∀ a ∈ region (F n), ‖a‖ < δ →
    0 ≤ pseudoSoundSq γ u ‖grad (F n).φ a‖ ((F n).φ a) ∧
    ‖grad (F n).φ a‖ ^ 2 ≤ (1 - μ) ^ 2 * pseudoSoundSq γ u ‖grad (F n).φ a‖ ((F n).φ a)
  reg : ∀ n, ∀ a ∈ region (F n), ‖a‖ < δ → ContDiffAt ℝ 2 (F n).φ a ∧
    ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (fderiv ℝ (fderiv ℝ (F n).φ)) U
  weak : ∀ n, WeakAt γ u δ (F n)
  trace : ∀ n, TraceAt u δ (F n)
  phi_zero : Tendsto (fun n => (F n).φ (x n)) atTop (𝓝 0)

/-- Bounds for the sound speed where the flow is subsonic and `φ` is small. -/
theorem sound_bounds (hγ : 1 < γ) {μ p z : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (hz : (γ - 1) * |z| ≤ 1 / 2) (hw : 0 ≤ pseudoSoundSq γ u p z)
    (hp : p ^ 2 ≤ (1 - μ) ^ 2 * pseudoSoundSq γ u p z) :
    1 / (γ + 1) ≤ pseudoSoundSq γ u p z ∧
      pseudoSoundSq γ u p z ≤ 2 + (γ - 1) / 2 * u ^ 2 ∧
      p ^ 2 ≤ 2 + (γ - 1) / 2 * u ^ 2 := by
  have hγ' : 0 < γ - 1 := by linarith
  have hμ : (1 - μ) ^ 2 ≤ 1 := by nlinarith
  have h2 : p ^ 2 ≤ pseudoSoundSq γ u p z := hp.trans (mul_le_of_le_one_left hw hμ)
  have h3 : |(γ - 1) * z| ≤ 1 / 2 := by rwa [abs_mul, abs_of_pos hγ']
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  have e : pseudoSoundSq γ u p z =
    1 + (γ - 1) / 2 * u ^ 2 - (γ - 1) / 2 * p ^ 2 - (γ - 1) * z := by
    unfold pseudoSoundSq soundSq; ring
  have h6 : 0 ≤ (γ - 1) / 2 * u ^ 2 := by positivity
  have h7 : 0 ≤ (γ - 1) / 2 * p ^ 2 := by positivity
  have h8 : pseudoSoundSq γ u p z ≤ 2 + (γ - 1) / 2 * u ^ 2 := by linarith
  refine ⟨?_, h8, h2.trans h8⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hγ'.le]

namespace ZoomPDE

variable {θ δ μ : ℝ} {K L : NNReal} {F : ℕ → Flow} {g : ℕ → ℝ → ℝ} {x : ℕ → ℂ}

theorem comp (h : ZoomPDE γ u θ δ μ K L F g x) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ZoomPDE γ u θ δ μ K L (F ∘ k) (g ∘ k) (x ∘ k) where
  zoom := h.zoom.comp hk
  μ_pos := h.μ_pos
  μ_lt := h.μ_lt
  lip _ := h.lip _
  ell _ := h.ell _
  reg _ := h.reg _
  weak _ := h.weak _
  trace _ := h.trace _
  phi_zero := h.phi_zero.comp hk

theorem x_lt (h : ZoomPDE γ u θ δ μ K L F g x) (n : ℕ) : ‖x n‖ < δ :=
  (h.zoom.small n).trans (by linarith [h.zoom.δ_pos])

theorem abs_psi_le (h : ZoomPDE γ u θ δ μ K L F g x) (n : ℕ) {y y' : ℂ}
    (hy : zoomPt F x n y ∈ closure (region (F n))) (hyδ : ‖zoomPt F x n y‖ < δ)
    (hy' : zoomPt F x n y' ∈ closure (region (F n))) (hyδ' : ‖zoomPt F x n y'‖ < δ) :
    |psi F x n y - psi F x n y'| ≤ L * ‖y - y'‖ := by
  have hR := h.zoom.clearance_pos n
  have h1 := h.lip n _ hy hyδ _ hy' hyδ'
  have e1 : zoomPt F x n y - zoomPt F x n y' = (clearance (F n) (x n) : ℝ) * (y - y') := by
    simp only [zoomPt]; ring
  rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at h1
  rw [psi, psi, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hR, div_le_iff₀ hR]
  linarith

theorem psi_zero (F : ℕ → Flow) (x : ℕ → ℂ) (n : ℕ) : psi F x n 0 = 0 := by
  simp [psi, zoomPt]

/-- The rescaled potentials extend to equi-Lipschitz functions on the plane. -/
theorem exists_ext (h : ZoomPDE γ u θ δ μ K L F g x) (n : ℕ) :
    ∃ Ψ : ℂ → ℝ, LipschitzWith L Ψ ∧ Ψ 0 = 0 ∧ ∀ y, zoomPt F x n y ∈ closure (region (F n)) →
      ‖zoomPt F x n y‖ < δ → psi F x n y = Ψ y := by
  let S : Set ℂ := {y | zoomPt F x n y ∈ closure (region (F n)) ∧ ‖zoomPt F x n y‖ < δ}
  have hS : LipschitzOnWith L (psi F x n) S := LipschitzOnWith.of_dist_le_mul
    fun y hy y' hy' => by
      rw [Real.dist_eq, dist_eq_norm]; exact h.abs_psi_le n hy.1 hy.2 hy'.1 hy'.2
  obtain ⟨Ψ, hΨ, he⟩ := hS.extend_real
  refine ⟨Ψ, hΨ, ?_, fun y h1 h2 => he ⟨h1, h2⟩⟩
  rw [← psi_zero F x n]
  refine (he ⟨subset_closure ?_, ?_⟩).symm
  · simpa [zoomPt] using h.zoom.mem n
  · simpa [zoomPt] using h.x_lt n

end ZoomPDE

/-! ### Coefficients with a smooth cutoff -/

/-- The sound speed squared as a function of `(m, R, p, z)`: `φ = m + R z`. -/
noncomputable def polyS (γ u : ℝ) (q : ℝ × ℝ × (ℂ × ℝ)) : ℝ :=
  1 + (γ - 1) / 2 * (u ^ 2 - (q.2.2.1.re ^ 2 + q.2.2.1.im ^ 2)) - (γ - 1) * (q.1 + q.2.1 * q.2.2.2)

/-- `c² δ_jk - p_j p_k`. -/
noncomputable def polyA (γ u : ℝ) (j k : Fin 2) (q : ℝ × ℝ × (ℂ × ℝ)) : ℝ :=
  !![polyS γ u q - q.2.2.1.re * q.2.2.1.re, -(q.2.2.1.re * q.2.2.1.im);
    -(q.2.2.1.re * q.2.2.1.im), polyS γ u q - q.2.2.1.im * q.2.2.1.im] j k

/-- The lower order term `R (2c² - |p|²)`. -/
noncomputable def polyE (γ u : ℝ) (q : ℝ × ℝ × (ℂ × ℝ)) : ℝ :=
  q.2.1 * (2 * polyS γ u q - (q.2.2.1.re ^ 2 + q.2.2.1.im ^ 2))

theorem contDiff_polyS : ContDiff ℝ 1 (polyS γ u) := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × ℝ × (ℂ × ℝ) => q.2.2.1.re :=
    reCLM.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have h2 : ContDiff ℝ 1 fun q : ℝ × ℝ × (ℂ × ℝ) => q.2.2.1.im :=
    imCLM.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  unfold polyS; fun_prop

theorem contDiff_polyA (j k : Fin 2) : ContDiff ℝ 1 (polyA γ u j k) := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × ℝ × (ℂ × ℝ) => q.2.2.1.re :=
    reCLM.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have h2 : ContDiff ℝ 1 fun q : ℝ × ℝ × (ℂ × ℝ) => q.2.2.1.im :=
    imCLM.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have h3 := contDiff_polyS (γ := γ) (u := u)
  fin_cases j <;> fin_cases k
  · exact h3.sub (h1.mul h1)
  · exact (h1.mul h2).neg
  · exact (h1.mul h2).neg
  · exact h3.sub (h2.mul h2)

theorem contDiff_polyE : ContDiff ℝ 1 (polyE γ u) := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × ℝ × (ℂ × ℝ) => q.2.2.1.re :=
    reCLM.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have h2 : ContDiff ℝ 1 fun q : ℝ × ℝ × (ℂ × ℝ) => q.2.2.1.im :=
    imCLM.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have h3 := contDiff_polyS (γ := γ) (u := u)
  unfold polyE; fun_prop

theorem polyA_symm (j k : Fin 2) (q : ℝ × ℝ × (ℂ × ℝ)) : polyA γ u j k q = polyA γ u k j q := by
  fin_cases j <;> fin_cases k <;> rfl

theorem polyS_eq (φ : ℂ → ℝ) (a : ℂ) (m R z : ℝ) (h : φ a = m + R * z) :
    polyS γ u (m, R, grad φ a, z) = pseudoSoundSq γ u ‖grad φ a‖ (φ a) := by
  rw [pseudoSoundSq_grad, h]; rfl

theorem sum_polyA (c : ℝ) (q : ℝ × ℝ × (ℂ × ℝ)) (H : Fin 2 → Fin 2 → ℝ) :
    ∑ j, ∑ k, c * polyA γ u j k q * H j k = c * (polyS γ u q * (H 0 0 + H 1 1) -
      (q.2.2.1.re * q.2.2.1.re * H 0 0 + q.2.2.1.re * q.2.2.1.im * H 0 1 +
        q.2.2.1.im * q.2.2.1.re * H 1 0 + q.2.2.1.im * q.2.2.1.im * H 1 1)) := by
  simp only [Fin.sum_univ_two, polyA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem norm_smul_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (a b : E) :
    ‖c • a - c • b‖ = |c| * ‖a - b‖ := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]

theorem norm_sub_le_of_tendsto {E : Type*} [NormedAddCommGroup E] {a b : ℕ → E} {A B : E} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (h : ∀ᶠ n in atTop, ‖a n - b n‖ ≤ c) : ‖A - B‖ ≤ c := le_of_tendsto (ha.sub hb).norm h

theorem continuousOn_of_holder {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {s : Set ℂ}
    {C α : ℝ} (hα : 0 < α) (h : ∀ y ∈ s, ∀ y' ∈ s, ‖f y - f y'‖ ≤ C * ‖y - y'‖ ^ α) :
    ContinuousOn f s := by
  intro y hy
  have h0 : Tendsto (fun y' : ℂ => C * ‖y' - y‖ ^ α) (𝓝[s] y) (𝓝 0) := by
    have h1 : Tendsto (fun y' : ℂ => ‖y' - y‖) (𝓝 y) (𝓝 0) := by
      have : Continuous fun y' : ℂ => ‖y' - y‖ := by fun_prop
      simpa using this.tendsto y
    have h2 := (h1.rpow_const (p := α) (Or.inr hα.le)).const_mul C
    rw [Real.zero_rpow hα.ne', mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ h0)
  filter_upwards [self_mem_nhdsWithin] with y' hy' using h y' hy' y hy

/-- A function with locally Lipschitz second derivative near a closed ball is of class
`C^{2,1/2}` on the open ball. -/
theorem exists_C2HolderLE {v : ℂ → ℝ} {y₀ : ℂ} {r : ℝ} (hr1 : r ≤ 1)
    (hC2 : ∀ y ∈ Metric.closedBall y₀ (2 * r), ContDiffAt ℝ 2 v y)
    (hll : ∀ y ∈ Metric.closedBall y₀ (2 * r), ∃ K : NNReal, ∃ U ∈ 𝓝 y,
      LipschitzOnWith K (fderiv ℝ (fderiv ℝ v)) U) :
    ∃ N, C2HolderLE (1 / 2) (Metric.ball y₀ (2 * r)) v N := by
  have hcomp : IsCompact (Metric.closedBall y₀ (2 * r)) := isCompact_closedBall _ _
  have hD1c : ContinuousOn (fderiv ℝ v) (Metric.closedBall y₀ (2 * r)) :=
    fun y hy => (((hC2 y hy).fderiv_right (m := 1)
      (by norm_num)).continuousAt).continuousWithinAt
  obtain ⟨b₀, hb₀⟩ := hcomp.exists_bound_of_continuousOn
    (fun y hy => (hC2 y hy).continuousAt.continuousWithinAt)
  obtain ⟨b₁, hb₁⟩ := hcomp.exists_bound_of_continuousOn hD1c
  have hll' : LocallyLipschitzOn (Metric.closedBall y₀ (2 * r)) (fderiv ℝ (fderiv ℝ v)) := by
    intro y hy
    obtain ⟨K, U, hU, hKU⟩ := hll y hy
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hKU⟩
  obtain ⟨b₂, hb₂⟩ := IsCompact.exists_bound_of_continuousOn (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) hcomp
    hll'.continuousOn
  obtain ⟨K', hK'⟩ := hll'.exists_lipschitzOnWith_of_compact hcomp
  have hsb' : Metric.ball y₀ (2 * r) ⊆ Metric.closedBall y₀ (2 * r) :=
    Metric.ball_subset_closedBall
  refine ⟨|b₀| + |b₁| + (|b₂| + K' * 2),
    fun y hy => (hC2 y (hsb' hy)).contDiffWithinAt, |b₀|, |b₁|,
    |b₂| + K' * 2, abs_nonneg _, abs_nonneg _, le_rfl,
    fun y hy => (hb₀ y (hsb' hy)).trans (le_abs_self _),
    fun y hy => (hb₁ y (hsb' hy)).trans (le_abs_self _), |b₂|, K' * 2, abs_nonneg _,
    by positivity, le_rfl, fun y hy => (hb₂ y (hsb' hy)).trans (le_abs_self _),
    fun y hy y' hy' => ?_⟩
  have h1 := hK'.dist_le_mul y (hsb' hy) y' (hsb' hy')
  rw [dist_eq_norm, dist_eq_norm] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  gcongr
  -- `d ≤ 2 √d` for `d ≤ 4`
  have h4 : ‖y - y'‖ ≤ 4 := by
    have a1 := Metric.mem_ball.1 hy
    have a2 := Metric.mem_ball.1 hy'
    have a3 := dist_triangle_right y y' y₀
    rw [← dist_eq_norm]; linarith
  rw [← Real.sqrt_eq_rpow]
  have h5 := Real.sq_sqrt (norm_nonneg (y - y'))
  have h6 : √‖y - y'‖ ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h4
  nlinarith [Real.sqrt_nonneg ‖y - y'‖]

/-- Uniform `C¹` bounds for the cut-off coefficients. -/
theorem exists_coeffs (γ u B : ℝ) (hB : 0 < B) : ∃ (χ : ℝ × ℝ × (ℂ × ℝ) → ℝ) (N : ℝ),
    (∀ q, ‖q‖ ≤ B → χ q = 1) ∧
    (∀ j k m R, ContDiff ℝ 1 (fun q => χ (m, R, q) * polyA γ u j k (m, R, q)) ∧
      ∀ q, |χ (m, R, q) * polyA γ u j k (m, R, q)| ≤ N ∧
        ‖fderiv ℝ (fun q => χ (m, R, q) * polyA γ u j k (m, R, q)) q‖ ≤ N) ∧
    (∀ m R, ContDiff ℝ 1 (fun q => χ (m, R, q) * polyE γ u (m, R, q)) ∧
      ∀ q, |χ (m, R, q) * polyE γ u (m, R, q)| ≤ N ∧
        ‖fderiv ℝ (fun q => χ (m, R, q) * polyE γ u (m, R, q)) q‖ ≤ N) := by
  let χ : ContDiffBump (0 : ℝ × ℝ × (ℂ × ℝ)) := ⟨B, B + 1, hB, by linarith⟩
  have hc : ∀ P : ℝ × ℝ × (ℂ × ℝ) → ℝ, HasCompactSupport fun q => χ q * P q := fun P =>
    χ.hasCompactSupport.mul_right
  choose N₁ h₁ using fun j k => slice_bound (χ.contDiff.mul (contDiff_polyA (γ := γ) (u := u) j k))
    (hc _)
  obtain ⟨N₂, h₂⟩ := slice_bound (χ.contDiff.mul (contDiff_polyE (γ := γ) (u := u))) (hc _)
  set N := |N₂| + ∑ j, ∑ k, |N₁ j k| with hN
  have hN2 : N₂ ≤ N := (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  have hN1 : ∀ j k, N₁ j k ≤ N := by
    intro j k
    refine (le_abs_self _).trans ?_
    have a1 : |N₁ j k| ≤ ∑ k, |N₁ j k| :=
      Finset.single_le_sum (f := fun k => |N₁ j k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have a2 : ∑ k, |N₁ j k| ≤ ∑ j, ∑ k, |N₁ j k| :=
      Finset.single_le_sum (f := fun j => ∑ k, |N₁ j k|) (fun _ _ => by positivity)
        (Finset.mem_univ j)
    linarith [abs_nonneg N₂]
  exact ⟨χ, N, fun q hq => χ.one_of_mem_closedBall (by simpa using hq),
    fun j k m R => ⟨(h₁ j k m R).1, fun q => ⟨((h₁ j k m R).2 q).1.trans (hN1 j k),
      ((h₁ j k m R).2 q).2.trans (hN1 j k)⟩⟩,
    fun m R => ⟨(h₂ m R).1, fun q => ⟨((h₂ m R).2 q).1.trans hN2,
      ((h₂ m R).2 q).2.trans hN2⟩⟩⟩

namespace ZoomPDE

variable {θ δ μ : ℝ} {K L : NNReal} {F : ℕ → Flow} {g : ℕ → ℝ → ℝ} {x : ℕ → ℂ}

theorem lip_D2 (h : ZoomPDE γ u θ δ μ K L F g x) (n : ℕ) {y : ℂ}
    (hy : zoomPt F x n y ∈ region (F n)) (hyδ : ‖zoomPt F x n y‖ < δ) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 y, LipschitzOnWith K (fderiv ℝ (fderiv ℝ (psi F x n))) U := by
  have hR := h.zoom.clearance_pos n
  set R := clearance (F n) (x n) with hRdef
  obtain ⟨K', U, hU, hKU⟩ := (h.reg n _ hy hyδ).2
  refine ⟨‖R‖₊ * (K' * ‖R‖₊), zoomPt F x n ⁻¹' U,
    (contDiff_zoomPt F x n (k := 0)).continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  have h1 := hKU.dist_le_mul _ ha _ hb
  have h2 : dist (zoomPt F x n a) (zoomPt F x n b) = ‖R‖ * dist a b := by
    rw [dist_eq_norm, dist_eq_norm, zoomPt, zoomPt, add_sub_add_left_eq_sub, ← mul_sub,
      norm_mul, Complex.norm_real]
  rw [h2, dist_eq_norm] at h1
  rw [fderiv2_psi hR, fderiv2_psi hR, dist_eq_norm]
  refine (norm_smul_sub_smul (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) R _ _).le.trans ?_
  simp only [NNReal.coe_mul, coe_nnnorm]
  rw [← Real.norm_eq_abs, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- The rescaled potentials satisfy the pointwise equation near each point of the limit domain,
for large `n`. -/
theorem eqn_eventually (hγ : 1 < γ) (h : ZoomPDE γ u θ δ μ K L F g x) {y₀ : ℂ}
    (hy₀ : y₀ ∈ Zoom.Dom F x) : ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ Metric.ball y₀ r,
      eqn γ u (F n).φ (zoomPt F x n y) = 0 := by
  have hγ' : 0 < γ - 1 := by linarith
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1
    ((show ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y₀, zoomPt F x z.1 z.2 ∈ region (F z.1) from hy₀).and
      (h.zoom.zoom_small y₀))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hb
  set M := (L : ℝ) * (‖y₀‖ + r) with hM
  have hsm : ∀ᶠ n in atTop, (γ - 1) * (|(F n).φ (x n)| + clearance (F n) (x n) * M) < 1 / 2 := by
    have h1 := ((h.phi_zero.abs.add (h.zoom.clearance_tendsto.mul_const M)).const_mul (γ - 1))
    simp only [abs_zero, zero_mul, add_zero, mul_zero] at h1
    exact h1.eventually (gt_mem_nhds (by norm_num))
  refine ⟨r, hr, ?_⟩
  filter_upwards [ha, hsm] with n hn hsn y₁ hy₁
  have hR := h.zoom.clearance_pos n
  set R := clearance (F n) (x n) with hRdef
  have hin : ∀ y ∈ Metric.ball y₀ r, zoomPt F x n y ∈ region (F n) ∧ ‖zoomPt F x n y‖ < δ :=
    fun y hy => hab hn (hball y hy)
  let U : Set ℂ := (fun a : ℂ => ((R⁻¹ : ℝ) : ℂ) * (a - x n)) ⁻¹' Metric.ball y₀ r
  have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have hUz : ∀ a ∈ U, ∃ y ∈ Metric.ball y₀ r, zoomPt F x n y = a := fun a ha =>
    ⟨_, ha, by simp only [zoomPt, ← hRdef, ofReal_inv]; field_simp; ring⟩
  refine eqn_zero hγ (h.weak n) (U := U) (Metric.isOpen_ball.preimage (by fun_prop))
    ?_ ?_ ?_ ?_ (x₀ := zoomPt F x n y₁) ?_
  · intro a ha; obtain ⟨y, hy, rfl⟩ := hUz a ha; exact (hin y hy).1
  · intro a ha; obtain ⟨y, hy, rfl⟩ := hUz a ha; exact (hin y hy).2
  · intro a ha; obtain ⟨y, hy, rfl⟩ := hUz a ha
    exact (h.reg n _ (hin y hy).1 (hin y hy).2).1
  · intro a ha; obtain ⟨y, hy, rfl⟩ := hUz a ha
    obtain ⟨e1, e2⟩ := h.ell n _ (hin y hy).1 (hin y hy).2
    have h2 := h.abs_psi_le n (y := y) (y' := 0) (subset_closure (hin y hy).1) (hin y hy).2
      (subset_closure (by simpa [zoomPt] using h.zoom.mem n)) (by simpa [zoomPt] using h.x_lt n)
    rw [psi_zero, sub_zero, sub_zero] at h2
    have h3 : |psi F x n y| ≤ M := by
      refine h2.trans ?_
      have h3 : ‖y - y₀‖ < r := by rwa [← dist_eq_norm]
      have h4 := norm_le_norm_add_norm_sub' y y₀
      rw [hM]; gcongr; linarith
    have h5 : |(F n).φ (zoomPt F x n y)| ≤ |(F n).φ (x n)| + R * M := by
      rw [phi_eq_psi hR]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hR]
      gcongr
    refine lt_of_lt_of_le ?_ (sound_bounds hγ h.μ_pos h.μ_lt
      ((mul_le_mul_of_nonneg_left h5 hγ'.le).trans hsn.le) e1 e2).1
    apply one_div_pos.2; linarith
  · have : ((R⁻¹ : ℝ) : ℂ) * (zoomPt F x n y₁ - x n) = y₁ := by
      simp only [zoomPt, ← hRdef, ofReal_inv, add_sub_cancel_left]; field_simp
    show ((R⁻¹ : ℝ) : ℂ) * (zoomPt F x n y₁ - x n) ∈ Metric.ball y₀ r
    rwa [this]

/-- **Uniform `C^{2,1/2}` bounds** near each point of the limit domain, from the cited
estimate. -/
theorem interior_bounds (hγ : 1 < γ) (hest : InteriorEstimate)
    (h : ZoomPDE γ u θ δ μ K L F g x) {y₀ : ℂ} (hy₀ : y₀ ∈ Zoom.Dom F x) :
    ∃ r > 0, ∃ C, ∀ᶠ n in atTop, (∀ y ∈ Metric.ball y₀ r, zoomPt F x n y ∈ region (F n) ∧
        ‖zoomPt F x n y‖ < δ) ∧ C2HolderLE (1 / 2) (Metric.ball y₀ r) (psi F x n) C := by
  have hγ' : 0 < γ - 1 := by linarith
  -- a ball that stays inside the regions
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1
    ((show ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 y₀, zoomPt F x z.1 z.2 ∈ region (F z.1) from hy₀).and
      (h.zoom.zoom_small y₀))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hb
  obtain ⟨r₁, hr₁, hEqn⟩ := h.eqn_eventually hγ hy₀
  set r := min (min (r₀ / 4) (r₁ / 2)) 1 with hr
  have hr0 : 0 < r := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrm := min_le_left (min (r₀ / 4) (r₁ / 2)) 1
  have hr4 : 2 * r < r₀ := by linarith [min_le_left (r₀ / 4) (r₁ / 2)]
  have hr5 : 2 * r ≤ r₁ := by linarith [min_le_right (r₀ / 4) (r₁ / 2)]
  -- constants
  set M₁ := (L : ℝ) * (‖y₀‖ + 2) with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  set W := 2 + (γ - 1) / 2 * u ^ 2 with hW
  have hW2 : 2 ≤ W := by rw [hW]; linarith [show 0 ≤ (γ - 1) / 2 * u ^ 2 by positivity]
  set B := max W M₁ with hBdef
  have hBW : W ≤ B := le_max_left _ _
  have hBM : M₁ ≤ B := le_max_right _ _
  obtain ⟨χ, N, hχ, hA, hE⟩ := exists_coeffs γ u B (by linarith)
  have hκ : 0 < 1 - (1 - μ) ^ 2 := by nlinarith [h.μ_pos, h.μ_lt]
  set lam := min ((1 - (1 - μ) ^ 2) * (1 / (γ + 1))) (min W⁻¹ (max N 1)⁻¹) with hlam
  have hN1 : 0 < max N 1 := lt_max_of_lt_right one_pos
  have hγ1 : 0 < 1 / (γ + 1) := by apply one_div_pos.2; linarith
  have hlam0 : 0 < lam :=
    lt_min (mul_pos hκ hγ1) (lt_min (inv_pos.2 (by linarith)) (inv_pos.2 hN1))
  have hlamW : W ≤ lam⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hlam0]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hlamN : N ≤ lam⁻¹ := by
    refine (le_max_left N 1).trans ?_
    rw [le_inv_comm₀ hN1 hlam0]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C, -, hC⟩ := hest lam (M₁ + N) (1 / 2) r hlam0 (by norm_num) (by norm_num) hr0 hr1
  refine ⟨r, hr0, C / r ^ (2 + (1 / 2 : ℝ)) * (M₁ + r ^ 2 * N), ?_⟩
  -- smallness of the potential
  have hsm : ∀ᶠ n in atTop, (γ - 1) * (|(F n).φ (x n)| + clearance (F n) (x n) * M₁) < 1 / 2 := by
    have h1 := ((h.phi_zero.abs.add (h.zoom.clearance_tendsto.mul_const M₁)).const_mul (γ - 1))
    simp only [abs_zero, zero_mul, add_zero, mul_zero] at h1
    exact h1.eventually (gt_mem_nhds (by norm_num))
  have h1n : ∀ᶠ n in atTop, |(F n).φ (x n)| < 1 := by
    have h1 := h.phi_zero.abs
    rw [abs_zero] at h1
    exact h1.eventually (gt_mem_nhds one_pos)
  filter_upwards [ha, hsm, h1n, h.zoom.clearance_tendsto.eventually (gt_mem_nhds one_pos), hEqn]
    with n hn hsn h1n hRn hEqn'
  have hEq := fun y hy => hEqn' y (Metric.ball_subset_ball hr5 hy)
  have hR := h.zoom.clearance_pos n
  set m := (F n).φ (x n) with hm
  set R := clearance (F n) (x n) with hRdef
  have hin : ∀ y ∈ Metric.closedBall y₀ (2 * r), zoomPt F x n y ∈ region (F n) ∧
      ‖zoomPt F x n y‖ < δ := fun y hy =>
    hab hn (hball y (Metric.closedBall_subset_ball hr4 hy))
  have hinb : ∀ y ∈ Metric.ball y₀ (2 * r), zoomPt F x n y ∈ region (F n) ∧
      ‖zoomPt F x n y‖ < δ := fun y hy => hin y (Metric.ball_subset_closedBall hy)
  have hsub : Metric.ball y₀ r ⊆ Metric.ball y₀ (2 * r) := Metric.ball_subset_ball (by linarith)
  refine ⟨fun y hy => hinb y (hsub hy), ?_⟩
  -- bounds on the solution
  have hpsi : ∀ y ∈ Metric.ball y₀ (2 * r), |psi F x n y| ≤ M₁ := by
    intro y hy
    have h2 := h.abs_psi_le n (y := y) (y' := 0) (subset_closure (hinb y hy).1) (hinb y hy).2
      (subset_closure (by simpa [zoomPt] using h.zoom.mem n)) (by simpa [zoomPt] using h.x_lt n)
    rw [psi_zero, sub_zero, sub_zero] at h2
    refine h2.trans ?_
    have h3 : ‖y - y₀‖ < 2 * r := by rwa [← dist_eq_norm]
    have h4 := norm_le_norm_add_norm_sub' y y₀
    rw [hM₁]; gcongr; linarith
  have hφ : ∀ y, (F n).φ (zoomPt F x n y) = m + R * psi F x n y := fun y => phi_eq_psi hR y
  have hsb : ∀ y ∈ Metric.ball y₀ (2 * r),
      1 / (γ + 1) ≤ pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y)‖ ((F n).φ (zoomPt F x n y)) ∧
      pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y)‖ ((F n).φ (zoomPt F x n y)) ≤ W ∧
      ‖grad (F n).φ (zoomPt F x n y)‖ ^ 2 ≤ W := by
    intro y hy
    obtain ⟨e1, e2⟩ := h.ell n _ (hinb y hy).1 (hinb y hy).2
    refine sound_bounds hγ h.μ_pos h.μ_lt ?_ e1 e2
    have h3 : |(F n).φ (zoomPt F x n y)| ≤ |m| + R * M₁ := by
      rw [hφ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hR]
      have := hpsi y hy
      gcongr
    exact (mul_le_mul_of_nonneg_left h3 hγ'.le).trans hsn.le
  have hone : ∀ y ∈ Metric.ball y₀ (2 * r), χ (m, R, grad (psi F x n) y, psi F x n y) = 1 := by
    intro y hy
    apply hχ
    have h2 : ‖grad (psi F x n) y‖ ≤ B := by
      rw [grad_psi hR]
      have h3 := (hsb y hy).2.2
      refine le_trans ?_ hBW
      nlinarith [norm_nonneg (grad (F n).φ (zoomPt F x n y))]
    have h4 := (hpsi y hy).trans hBM
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hR]
    exact max_le (by linarith) (max_le (by linarith) (max_le h2 h4))
  have hpS : ∀ y, polyS γ u (m, R, grad (F n).φ (zoomPt F x n y), psi F x n y) =
      pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y)‖ ((F n).φ (zoomPt F x n y)) :=
    fun y => polyS_eq _ _ _ _ _ (hφ y)
  -- the solution is qualitatively `C^{2,1/2}` up to the boundary of the ball
  have hC2 : ∀ y ∈ Metric.closedBall y₀ (2 * r), ContDiffAt ℝ 2 (psi F x n) y := fun y hy =>
    contDiffAt_psi (h.reg n _ (hin y hy).1 (hin y hy).2).1
  have hqual : ∃ N', C2HolderLE (1 / 2) (Metric.ball y₀ (2 * r)) (psi F x n) N' :=
    exists_C2HolderLE hr1 hC2 fun y hy => h.lip_D2 n (hin y hy).1 (hin y hy).2
  -- apply the estimate
  refine hC (fun j k q _ => χ (m, R, q) * polyA γ u j k (m, R, q))
    (fun q _ => χ (m, R, q) * polyE γ u (m, R, q) - χ (m, R, 0) * polyE γ u (m, R, 0))
    (fun _ => -(χ (m, R, 0) * polyE γ u (m, R, 0))) (psi F x n) y₀ M₁ N
    (fun j k q _ => by rw [polyA_symm]) (fun j k _ _ => (hA j k m R).1)
    (fun _ _ => (hE m R).1.sub contDiff_const) ?_
    (fun j k q => holderLE_const _ _ _ ((((hA j k m R).2 q).1).trans hlamN))
    (fun q => holderLE_const _ _ _ (by
      rw [fderiv_sub_const]; exact (((hE m R).2 q).2).trans hlamN))
    (fun j k q _ _ => (((hA j k m R).2 q).2).trans hlamN) (fun _ _ => sub_self _) hqual ?_ hpsi
    (holderLE_const _ _ _ (by rw [norm_neg]; exact ((hE m R).2 0).1)) le_rfl
  · intro y hy ξ
    obtain ⟨e1, e2⟩ := h.ell n _ (hinb y hy).1 (hinb y hy).2
    obtain ⟨s1, s2, s3⟩ := hsb y hy
    have hns := norm_grad_sq (F n).φ (zoomPt F x n y)
    have hform : ∑ j, ∑ k, χ (m, R, grad (psi F x n) y, psi F x n y) *
        polyA γ u j k (m, R, grad (psi F x n) y, psi F x n y) * ξ j * ξ k =
        pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y)‖ ((F n).φ (zoomPt F x n y)) *
          (ξ 0 ^ 2 + ξ 1 ^ 2) - (fderiv ℝ (F n).φ (zoomPt F x n y) 1 * ξ 0 +
            fderiv ℝ (F n).φ (zoomPt F x n y) I * ξ 1) ^ 2 := by
      have h1 := sum_polyA (γ := γ) (u := u) 1 (m, R, grad (psi F x n) y, psi F x n y)
        fun j k => ξ j * ξ k
      simp only [grad_psi hR, hpS, one_mul] at h1
      rw [hone y hy]
      simp only [one_mul, grad_psi hR, mul_assoc] at h1 ⊢
      rw [h1]
      simp only [grad]
      ring
    rw [hform]
    set w := pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y)‖ ((F n).φ (zoomPt F x n y))
    set p₁ := fderiv ℝ (F n).φ (zoomPt F x n y) 1
    set p₂ := fderiv ℝ (F n).φ (zoomPt F x n y) I
    have hq : 0 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by positivity
    have hcs : (p₁ * ξ 0 + p₂ * ξ 1) ^ 2 ≤ (p₁ ^ 2 + p₂ ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
      nlinarith [sq_nonneg (p₁ * ξ 1 - p₂ * ξ 0)]
    rw [hns] at e2
    constructor
    · have h1 : lam ≤ (1 - (1 - μ) ^ 2) * w :=
        (min_le_left _ _).trans (mul_le_mul_of_nonneg_left s1 hκ.le)
      have h2 : lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (1 - (1 - μ) ^ 2) * w * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
        gcongr
      have h3 : (p₁ ^ 2 + p₂ ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤
          (1 - μ) ^ 2 * w * (ξ 0 ^ 2 + ξ 1 ^ 2) := by gcongr
      linarith
    · have h1 : w * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ lam⁻¹ * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
        gcongr; exact s2.trans hlamW
      linarith [sq_nonneg (p₁ * ξ 0 + p₂ * ξ 1)]
  · intro y hy
    have heq := hEq y hy
    rw [sum_polyA, hone y hy]
    simp only [polyE, grad_psi hR, hess_psi hR, ← hRdef, hpS]
    rw [eqn, norm_grad_sq] at heq
    generalize pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y)‖ ((F n).φ (zoomPt F x n y)) = w
      at heq ⊢
    simp only [grad]
    linear_combination R * heq

/-- **The interior limit.** If the rescaled potentials converge pointwise to `Ψ` on the limit
domain, then `Ψ` is `C²` there, the first and second derivatives converge at every point, and `Ψ`
solves the steady potential flow equation. -/
theorem interior_limit (hγ : 1 < γ) (hest : InteriorEstimate)
    (h : ZoomPDE γ u θ δ μ K L F g x) {Ψ : ℂ → ℝ}
    (hΨ : ∀ y ∈ Zoom.Dom F x, Tendsto (fun n => psi F x n y) atTop (𝓝 (Ψ y)))
    {y₀ : ℂ} (hy₀ : y₀ ∈ Zoom.Dom F x) :
    ContDiffAt ℝ 2 Ψ y₀ ∧
    Tendsto (fun n => grad (F n).φ (zoomPt F x n y₀)) atTop (𝓝 (grad Ψ y₀)) ∧
    ∑ j, ∑ k, coef γ u (grad Ψ y₀) j k * hess Ψ y₀ j k = 0 := by
  obtain ⟨r₁, hr₁, C, hC⟩ := h.interior_bounds hγ hest hy₀
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 (Zoom.isOpen_Dom F x) y₀ hy₀
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hs1 : Metric.ball y₀ r ⊆ Metric.ball y₀ r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hs2 : Metric.ball y₀ r ⊆ Zoom.Dom F x :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
  have hy₀b : y₀ ∈ Metric.ball y₀ r := Metric.mem_ball_self hr0
  -- unpack the uniform bounds
  have hB : ∀ᶠ n in atTop, (∀ y ∈ Metric.ball y₀ r, ContDiffAt ℝ 2 (psi F x n) y) ∧
      (∀ y ∈ Metric.ball y₀ r, ‖fderiv ℝ (psi F x n) y‖ ≤ C) ∧
      (∀ y ∈ Metric.ball y₀ r, ‖fderiv ℝ (fderiv ℝ (psi F x n)) y‖ ≤ C) ∧
      ∀ y ∈ Metric.ball y₀ r, ∀ y' ∈ Metric.ball y₀ r,
        ‖fderiv ℝ (fderiv ℝ (psi F x n)) y - fderiv ℝ (fderiv ℝ (psi F x n)) y'‖ ≤
          C * ‖y - y'‖ ^ (1 / 2 : ℝ) := by
    filter_upwards [hC] with n hn
    obtain ⟨-, hcd, a, b, c, ha, hb, habc, -, h1, a', b', ha', hb', hab', h2, h3⟩ := hn
    refine ⟨fun y hy => (hcd y (hs1 hy)).contDiffAt (Metric.isOpen_ball.mem_nhds (hs1 hy)),
      fun y hy => (h1 y (hs1 hy)).trans (by linarith),
      fun y hy => (h2 y (hs1 hy)).trans (by linarith),
      fun y hy y' hy' => (h3 y (hs1 hy) y' (hs1 hy')).trans ?_⟩
    gcongr
    linarith
  have hd1 : ∀ᶠ n in atTop, ∀ y ∈ Metric.ball y₀ r,
      HasFDerivAt (psi F x n) (fderiv ℝ (psi F x n) y) y := hB.mono fun n hn y hy =>
    ((hn.1 y hy).differentiableAt (by norm_num)).hasFDerivAt
  have hd2 : ∀ᶠ n in atTop, ∀ y ∈ Metric.ball y₀ r,
      HasFDerivAt (fderiv ℝ (psi F x n)) (fderiv ℝ (fderiv ℝ (psi F x n)) y) y :=
    hB.mono fun n hn y hy => (((hn.1 y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hh1 : ∀ᶠ n in atTop, ∀ y ∈ Metric.ball y₀ r, ∀ y' ∈ Metric.ball y₀ r,
      ‖fderiv ℝ (psi F x n) y - fderiv ℝ (psi F x n) y'‖ ≤ C * ‖y - y'‖ ^ (1 : ℝ) := by
    filter_upwards [hB, hd2] with n hn hd y hy y' hy'
    rw [Real.rpow_one]
    exact (convex_ball y₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd z hz).hasFDerivWithinAt) hn.2.2.1 hy' hy
  -- first derivatives
  have hlim1 : ∀ y ∈ Metric.ball y₀ r, HasFDerivAt Ψ (fderiv ℝ Ψ y) y ∧
      Tendsto (fun n => fderiv ℝ (psi F x n) y) atTop (𝓝 (fderiv ℝ Ψ y)) := by
    intro y hy
    obtain ⟨T, hT, hTt⟩ := hasFDerivAt_of_tendsto one_pos hd1 (hB.mono fun n hn => hn.2.1) hh1
      (fun y hy => hΨ y (hs2 hy)) hy
    rw [hT.fderiv]
    exact ⟨hT, hTt⟩
  -- second derivatives
  have hlim2 : ∀ y ∈ Metric.ball y₀ r, HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) y) y ∧
      Tendsto (fun n => fderiv ℝ (fderiv ℝ (psi F x n)) y) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ Ψ) y)) := by
    intro y hy
    obtain ⟨T, hT, hTt⟩ := hasFDerivAt_of_tendsto (by norm_num : (0 : ℝ) < 1 / 2) hd2
      (hB.mono fun n hn => hn.2.2.1) (hB.mono fun n hn => hn.2.2.2)
      (fun y hy => (hlim1 y hy).2) hy
    rw [hT.fderiv]
    exact ⟨hT, hTt⟩
  have hD2c : ContinuousOn (fderiv ℝ (fderiv ℝ Ψ)) (Metric.ball y₀ r) :=
    continuousOn_of_holder (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
      fun y hy y' hy' => norm_sub_le_of_tendsto (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
        (hlim2 y hy).2 (hlim2 y' hy').2 (hB.mono fun n hn => hn.2.2.2 y hy y' hy')
  have hcd : ContDiffAt ℝ 2 Ψ y₀ := by
    have h1 : ContDiffOn ℝ (0 + 1) (fderiv ℝ Ψ) (Metric.ball y₀ r) :=
      (contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball).2
        ⟨fun y hy => (hlim2 y hy).1.differentiableAt.differentiableWithinAt, by simp,
          contDiffOn_zero.2 hD2c⟩
    have h2 : ContDiffOn ℝ (1 + 1) Ψ (Metric.ball y₀ r) :=
      (contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball).2
        ⟨fun y hy => (hlim1 y hy).1.differentiableAt.differentiableWithinAt, by simp,
          by simpa using h1⟩
    have h3 := h2.contDiffAt (Metric.isOpen_ball.mem_nhds hy₀b)
    rwa [one_add_one_eq_two] at h3
  have hR := fun n => h.zoom.clearance_pos n
  have hp : ∀ v, Tendsto (fun n => fderiv ℝ (F n).φ (zoomPt F x n y₀) v) atTop
      (𝓝 (fderiv ℝ Ψ y₀ v)) := by
    intro v
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp (hlim1 y₀ hy₀b).2
    refine h1.congr fun n => ?_
    simp only [Function.comp, ContinuousLinearMap.apply_apply, fderiv_psi (hR n)]
  have hgrad : Tendsto (fun n => grad (F n).φ (zoomPt F x n y₀)) atTop (𝓝 (grad Ψ y₀)) := by
    have h1 := ((continuous_ofReal.tendsto _).comp (hp 1)).add
      (((continuous_ofReal.tendsto _).comp (hp I)).mul_const I)
    have e1 : ∀ φ : ℂ → ℝ, ∀ a, grad φ a = (fderiv ℝ φ a 1 : ℂ) + (fderiv ℝ φ a I : ℂ) * I :=
      fun φ a => by apply Complex.ext <;> simp [grad]
    rw [e1]
    exact h1.congr fun n => (e1 _ _).symm
  refine ⟨hcd, hgrad, ?_⟩
  -- the equation
  have hH : ∀ j k, Tendsto (fun n => clearance (F n) (x n) * hess (F n).φ (zoomPt F x n y₀) j k)
      atTop (𝓝 (hess Ψ y₀ j k)) := by
    intro j k
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ (e k)).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) (e j)).continuous.tendsto _).comp
        (hlim2 y₀ hy₀b).2)
    refine h1.congr fun n => ?_
    simp only [Function.comp, ContinuousLinearMap.apply_apply, ← hess_psi (hR n)]
    rfl
  have hz : Tendsto (fun n => (F n).φ (zoomPt F x n y₀)) atTop (𝓝 0) := by
    have h1 := h.phi_zero.add (h.zoom.clearance_tendsto.mul (hΨ y₀ hy₀))
    simp only [zero_mul, add_zero] at h1
    exact h1.congr fun n => (phi_eq_psi (hR n) y₀).symm
  have hS : Tendsto (fun n => pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y₀)‖
      ((F n).φ (zoomPt F x n y₀))) atTop (𝓝 (soundSq γ u ‖grad Ψ y₀‖)) := by
    have hc : Continuous fun q : ℂ => soundSq γ u ‖q‖ := by unfold soundSq; fun_prop
    have h1 := ((hc.tendsto _).comp hgrad).sub (hz.const_mul (γ - 1))
    rw [mul_zero, sub_zero] at h1
    exact h1
  have hrhs : Tendsto (fun n => clearance (F n) (x n) *
      (2 * pseudoSoundSq γ u ‖grad (F n).φ (zoomPt F x n y₀)‖ ((F n).φ (zoomPt F x n y₀)) -
        ‖grad (F n).φ (zoomPt F x n y₀)‖ ^ 2)) atTop (𝓝 0) := by
    have h1 := h.zoom.clearance_tendsto.mul ((hS.const_mul 2).sub (hgrad.norm.pow 2))
    rwa [zero_mul] at h1
  have hmain := ((hS.mul ((hH 0 0).add (hH 1 1))).sub
    (((((hp 1).mul (hp 1)).mul (hH 0 0)).add (((hp 1).mul (hp I)).mul (hH 0 1))).add
      (((hp I).mul (hp 1)).mul (hH 1 0)) |>.add (((hp I).mul (hp I)).mul (hH 1 1)))).add hrhs
  have hzero : ∀ᶠ n in atTop, eqn γ u (F n).φ (zoomPt F x n y₀) = 0 :=
    let ⟨r, hr, hev⟩ := h.eqn_eventually hγ hy₀
    hev.mono fun n hn => hn y₀ (Metric.mem_ball_self hr)
  have h0 := tendsto_nhds_unique (hmain.congr' (f₂ := fun _ => 0) ?_) tendsto_const_nhds
  · simp only [Fin.sum_univ_two, coef, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [grad] at h0 ⊢
    linear_combination h0
  · filter_upwards [hzero] with n hn
    rw [eqn] at hn
    linear_combination clearance (F n) (x n) * hn

end ZoomPDE

end WedgeShock
