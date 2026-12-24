import Mathlib

/-! # Part D: the sign of `det D²ψ` and quasiregularity of the gradient map (Step 2) -/

open Set Filter Topology Complex

namespace WedgeShock

/-- The coordinate directions of the plane. -/
def e (j : Fin 2) : ℂ := ![1, I] j

/-- Second partial derivatives. -/
noncomputable def hess (ψ : ℂ → ℝ) (x : ℂ) (j k : Fin 2) : ℝ :=
  fderiv ℝ (fderiv ℝ ψ) x (e j) (e k)

/-- The gradient, as a complex number `ψ₁ + i ψ₂`. -/
noncomputable def grad (ψ : ℂ → ℝ) (x : ℂ) : ℂ := ⟨fderiv ℝ ψ x 1, fderiv ℝ ψ x I⟩

/-- `det D²ψ`. -/
noncomputable def detHess (ψ : ℂ → ℝ) (x : ℂ) : ℝ :=
  hess ψ x 0 0 * hess ψ x 1 1 - hess ψ x 0 1 * hess ψ x 1 0

/-- The linear algebra: if `a` is positive definite and `tr (a h) = 0`, then `det h ≤ 0`,
with equality only for `h = 0`. -/
theorem det_nonpos_of_trace {a b c h11 h12 h22 : ℝ} (ha : 0 < a) (hd : 0 < a * c - b ^ 2)
    (h : a * h11 + 2 * b * h12 + c * h22 = 0) :
    h11 * h22 - h12 ^ 2 ≤ 0 ∧ (h11 * h22 - h12 ^ 2 = 0 → h11 = 0 ∧ h12 = 0 ∧ h22 = 0) := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have key : a * c * (h11 * h22 - h12 ^ 2) =
      -((a * h11 + b * h12) ^ 2 + (a * c - b ^ 2) * h12 ^ 2) := by
    linear_combination a * h11 * h
  have hac : 0 < a * c := mul_pos ha hc
  constructor
  · by_contra hcon
    push Not at hcon
    have := mul_pos hac hcon
    nlinarith [sq_nonneg (a * h11 + b * h12), mul_nonneg hd.le (sq_nonneg h12)]
  · intro h0
    rw [h0, mul_zero] at key
    have h1 : (a * c - b ^ 2) * h12 ^ 2 = 0 := by
      nlinarith [sq_nonneg (a * h11 + b * h12), mul_nonneg hd.le (sq_nonneg h12)]
    have h12z : h12 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    subst h12z
    have h2 : (a * h11) ^ 2 = 0 := by nlinarith
    have h11z : h11 = 0 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
      exact (mul_eq_zero.1 this).resolve_left ha.ne'
    subst h11z
    refine ⟨rfl, rfl, ?_⟩
    have : c * h22 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hc.ne'

/-- The quantitative form: with `m |ξ|² ≤ a ξ·ξ` and trace at most `M`,
`m |h|² ≤ M (-det h)`. -/
theorem norm_sq_le_det {a b c m M h11 h12 h22 : ℝ}
    (hm : ∀ x y : ℝ, m * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2)
    (hM : a + c ≤ M) (hdet : h11 * h22 - h12 ^ 2 ≤ 0)
    (h : a * h11 + 2 * b * h12 + c * h22 = 0) :
    m * (h11 ^ 2 + 2 * h12 ^ 2 + h22 ^ 2) ≤ M * (h12 ^ 2 - h11 * h22) := by
  have h1 := hm h11 h12
  have h2 := hm h12 h22
  have key : (a + c) * (h12 ^ 2 - h11 * h22) =
      (a * h11 ^ 2 + 2 * b * h11 * h12 + c * h12 ^ 2)
        + (a * h12 ^ 2 + 2 * b * h12 * h22 + c * h22 ^ 2) := by
    linear_combination (-(h11 + h22)) * h
  nlinarith [mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ h12 ^ 2 - h11 * h22)]

theorem hess_symm {ψ : ℂ → ℝ} {G : Set ℂ} (hG : IsOpen G) (hψ : ContDiffOn ℝ 2 ψ G) {x : ℂ}
    (hx : x ∈ G) (j k : Fin 2) : hess ψ x j k = hess ψ x k j :=
  ((hψ.contDiffAt (hG.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq _ _

/-- **Part D.** If `ψ` is `C²` on an open set `G` and `∑ a_jk ψ_jk = 0` there, with `(a_jk(x))`
symmetric positive definite, then `det D²ψ ≤ 0` on `G`, with equality only where `D²ψ = 0`.
(Continuity of `a` and connectedness of `G` are not needed.) -/
theorem detHess_nonpos {ψ : ℂ → ℝ} {G : Set ℂ} (hG : IsOpen G) (hψ : ContDiffOn ℝ 2 ψ G)
    {a : ℂ → Matrix (Fin 2) (Fin 2) ℝ} (ha : ∀ x ∈ G, (a x).PosDef)
    (heq : ∀ x ∈ G, ∑ j, ∑ k, a x j k * hess ψ x j k = 0) {x : ℂ} (hx : x ∈ G) :
    detHess ψ x ≤ 0 ∧ (detHess ψ x = 0 → fderiv ℝ (fderiv ℝ ψ) x = 0) := by
  have hs := hess_symm hG hψ hx 1 0
  have has : a x 1 0 = a x 0 1 := by simpa using (ha x hx).isHermitian.apply 0 1
  have h00 : 0 < a x 0 0 := (ha x hx).diag_pos
  have hdet : 0 < a x 0 0 * a x 1 1 - a x 0 1 ^ 2 := by
    have := (ha x hx).det_pos
    rw [Matrix.det_fin_two, has] at this
    linarith
  have h := heq x hx
  simp only [Fin.sum_univ_two, hs, has] at h
  obtain ⟨h1, h2⟩ := det_nonpos_of_trace h00 hdet
    (h11 := hess ψ x 0 0) (h12 := hess ψ x 0 1) (h22 := hess ψ x 1 1) (by linarith)
  have e1 : detHess ψ x = hess ψ x 0 0 * hess ψ x 1 1 - hess ψ x 0 1 ^ 2 := by
    rw [detHess, hs]; ring
  rw [e1]
  refine ⟨h1, fun h0 => ?_⟩
  obtain ⟨z1, z2, z3⟩ := h2 h0
  rw [z2] at hs
  simp only [hess, e, Matrix.cons_val_zero, Matrix.cons_val_one] at z1 z2 z3 hs
  ext v w
  have hv : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.re_add_im]
  have hw : w = w.re • (1 : ℂ) + w.im • I := by simp [Complex.re_add_im]
  rw [hv, hw]
  simp only [map_add, map_smul, add_apply, smul_apply,
    z1, z2, z3, hs]
  simp

/-- The orientation-reversed gradient `ψ₁ - i ψ₂`. -/
noncomputable def cgrad (ψ : ℂ → ℝ) (x : ℂ) : ℂ := (starRingEnd ℂ) (grad ψ x)

/-- The real-linear map `T ↦ T 1 - i T I` on covectors, so `cgrad ψ x = toC (fderiv ℝ ψ x)`. -/
noncomputable def toC : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) -
    (I • ofRealCLM).comp (ContinuousLinearMap.apply ℝ ℝ I)

theorem toC_apply (T : ℂ →L[ℝ] ℝ) : toC T = ⟨T 1, -T I⟩ := by
  apply Complex.ext <;> simp [toC]

theorem cgrad_eq (ψ : ℂ → ℝ) : cgrad ψ = fun x => toC (fderiv ℝ ψ x) := by
  funext x
  rw [toC_apply]
  apply Complex.ext <;> simp [cgrad, grad]

theorem contDiffOn_cgrad {ψ : ℂ → ℝ} {G : Set ℂ} (hG : IsOpen G) (hψ : ContDiffOn ℝ 2 ψ G) :
    ContDiffOn ℝ 1 (cgrad ψ) G := by
  rw [cgrad_eq]
  exact toC.contDiff.comp_contDiffOn (hψ.fderiv_of_isOpen hG (by norm_num))

theorem fderiv_cgrad {ψ : ℂ → ℝ} {G : Set ℂ} (hG : IsOpen G) (hψ : ContDiffOn ℝ 2 ψ G) {x : ℂ}
    (hx : x ∈ G) : fderiv ℝ (cgrad ψ) x = toC.comp (fderiv ℝ (fderiv ℝ ψ) x) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    ((hψ.fderiv_of_isOpen hG (m := 1) (by norm_num)).contDiffAt (hG.mem_nhds hx)).differentiableAt
      (by norm_num)
  rw [cgrad_eq]
  exact (toC.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

theorem det_eq (T : ℂ →L[ℝ] ℂ) : T.det = (T 1).re * (T I).im - (T I).re * (T 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem norm_sq_le (T : ℂ →L[ℝ] ℂ) : ‖T‖ ^ 2 ≤ ‖T 1‖ ^ 2 + ‖T I‖ ^ 2 := by
  have h : ‖T‖ ≤ √(‖T 1‖ ^ 2 + ‖T I‖ ^ 2) := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
    have hv : T v = v.re • T 1 + v.im • T I := by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by simp [Complex.re_add_im]]
      simp only [map_add, map_smul]
    have h1 : ‖T v‖ ≤ |v.re| * ‖T 1‖ + |v.im| * ‖T I‖ := by
      rw [hv]
      exact (norm_add_le _ _).trans (by simp)
    refine h1.trans ?_
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [Complex.sq_norm v, normSq_apply, ← abs_mul_abs_self v.re, ← abs_mul_abs_self v.im]
    nlinarith [sq_nonneg (|v.re| * ‖T I‖ - |v.im| * ‖T 1‖)]
  calc ‖T‖ ^ 2 ≤ √(‖T 1‖ ^ 2 + ‖T I‖ ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (by positivity)

/-- **Quasiregularity of `ψ₁ - i ψ₂`.** If moreover the lowest eigenvalue of `a` is at least
`m > 0` and the trace at most `M`, the map satisfies the dilatation inequality with `K = M/m`. -/
theorem cgrad_quasiregular {ψ : ℂ → ℝ} {G : Set ℂ} (hG : IsOpen G) (hψ : ContDiffOn ℝ 2 ψ G)
    {a : ℂ → Matrix (Fin 2) (Fin 2) ℝ} (ha : ∀ x ∈ G, (a x).PosDef) {m M : ℝ} (hm0 : 0 < m)
    (hm : ∀ x ∈ G, ∀ s t : ℝ,
      m * (s ^ 2 + t ^ 2) ≤ a x 0 0 * s ^ 2 + 2 * a x 0 1 * s * t + a x 1 1 * t ^ 2)
    (hM : ∀ x ∈ G, a x 0 0 + a x 1 1 ≤ M)
    (heq : ∀ x ∈ G, ∑ j, ∑ k, a x j k * hess ψ x j k = 0) {x : ℂ} (hx : x ∈ G) :
    ‖fderiv ℝ (cgrad ψ) x‖ ^ 2 ≤ M / m * (fderiv ℝ (cgrad ψ) x).det := by
  have hs := hess_symm hG hψ hx 1 0
  have has : a x 1 0 = a x 0 1 := by simpa using (ha x hx).isHermitian.apply 0 1
  have h := heq x hx
  simp only [Fin.sum_univ_two, hs, has] at h
  have hdet := (detHess_nonpos hG hψ ha heq hx).1
  rw [detHess, hs] at hdet
  have h1 := norm_sq_le_det (hm x hx) (hM x hx)
    (h11 := hess ψ x 0 0) (h12 := hess ψ x 0 1) (h22 := hess ψ x 1 1) (by linarith) (by linarith)
  have hT1 : fderiv ℝ (cgrad ψ) x 1 = ⟨hess ψ x 0 0, -hess ψ x 0 1⟩ := by
    rw [fderiv_cgrad hG hψ hx, ContinuousLinearMap.comp_apply, toC_apply]; rfl
  have hTI : fderiv ℝ (cgrad ψ) x I = ⟨hess ψ x 0 1, -hess ψ x 1 1⟩ := by
    rw [fderiv_cgrad hG hψ hx, ContinuousLinearMap.comp_apply, toC_apply, ← hs]; rfl
  have h2 := norm_sq_le (fderiv ℝ (cgrad ψ) x)
  rw [hT1, hTI, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply] at h2
  rw [det_eq, hT1, hTI, div_mul_eq_mul_div, le_div_iff₀ hm0]
  simp only at h2 ⊢
  nlinarith

/-- **Cited input (quasiregular maps).** Reshetnyak's theorem in the plane, for `C¹` maps: on a
connected open set, a map with `‖Df‖² ≤ K det Df` is constant or open.
`K` is any real number here; `CriticalAngle/Quasi.lean` derives this from the theorem as quoted, with `K ≥ 1`. It stands for the words "`Dψ` is quasiregular after reversing
orientation", hence "constant or an open map", in Step 2 of the proof. -/
def QuasiregularConstOrOpen : Prop :=
  ∀ (G : Set ℂ) (f : ℂ → ℂ) (K : ℝ), IsOpen G → IsConnected G → ContDiffOn ℝ 1 f G →
    (∀ x ∈ G, ‖fderiv ℝ f x‖ ^ 2 ≤ K * (fderiv ℝ f x).det) →
    (∃ c, ∀ x ∈ G, f x = c) ∨ ∀ U ⊆ G, IsOpen U → IsOpen (f '' U)

end WedgeShock
