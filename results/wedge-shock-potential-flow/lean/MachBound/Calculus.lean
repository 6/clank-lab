import WedgeShock.Equation
import MachBound.Algebra

/-! # From a maximum point to the one-point data

`g` is a smooth function near `x₀` (a local extension of the potential), `Phi` is
`|Dg|² - β c²` for `β = m₀ - ε (1 - |x|²/R²)`: `Phi ≤ 0` says `M² + ε (1 - |x|²/R²) ≤ m₀`. -/

open Set Filter Topology Complex WedgeShock

namespace MachBound

/-- One-sided second derivative test. -/
theorem second_deriv_nonpos {h h' : ℝ → ℝ} {h2 : ℝ} (h1 : ∀ᶠ s in 𝓝 0, HasDerivAt h (h' s) s)
    (hd : HasDerivAt h' h2 0) (h0 : h' 0 = 0) (hle : ∀ᶠ s in 𝓝[>] 0, h s ≤ h 0) : h2 ≤ 0 := by
  by_contra hc
  push Not at hc
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < h' s := by
    have := hd.tendsto_slope
    have := (this.mono_left (nhdsWithin_mono 0 (fun s (hs : 0 < s) => ne_of_gt hs))).eventually
      (lt_mem_nhds hc)
    filter_upwards [this, self_mem_nhdsWithin] with s hs hs0
    have hs0' : (0 : ℝ) < s := hs0
    rw [slope_def_field, h0, sub_zero, sub_zero] at hs
    exact (div_pos_iff_of_pos_right hs0').1 hs
  obtain ⟨η₁, hη₁, H1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨η₂, hη₂, H2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hpos.and hle)
  have hη₂' : (0 : ℝ) < η₂ := hη₂
  set r := min (η₁ / 2) (η₂ / 2) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have r1 : r < η₁ := (min_le_left _ _).trans_lt (by linarith)
  have r2 : r < η₂ := (min_le_right _ _).trans_lt (by linarith)
  have hder : ∀ s ∈ Icc 0 r, HasDerivAt h (h' s) s := fun s hs => H1 (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hs.2.trans_lt r1)
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 r)
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt) (fun s hs => by
      rw [interior_Icc] at hs
      rw [(hder s ⟨hs.1.le, hs.2.le⟩).deriv]
      exact (H2 ⟨hs.1, hs.2.trans r2⟩).1)
  have := hmono ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0
  exact absurd (H2 ⟨hr0, r2⟩).2 (not_le.2 this)

/-- A `C¹` function that vanishes on an open set has zero derivative on its closure. -/
theorem fderiv_zero_of_closure {E : ℂ → ℝ} {S : Set ℂ} {x₀ : ℂ} (hE : ContDiffAt ℝ 1 E x₀)
    (hS : IsOpen S) (hx : x₀ ∈ closure S) (h0 : ∀ᶠ y in 𝓝[S] x₀, E y = 0) :
    E x₀ = 0 ∧ fderiv ℝ E x₀ = 0 := by
  have : (𝓝[S] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h1 : ∀ᶠ y in 𝓝[S] x₀, fderiv ℝ E y = 0 := by
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y hy hyS
    rw [hS.nhdsWithin_eq hyS] at hy
    have : E =ᶠ[𝓝 y] fun _ => 0 := hy
    rw [this.fderiv_eq]; simp
  constructor
  · exact tendsto_nhds_unique (hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h0.mono fun y hy => hy.symm))
  · have hc : ContinuousAt (fderiv ℝ E) x₀ :=
      (hE.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h1.mono fun y hy => hy.symm))

/-- First, second and third directional derivatives. -/
noncomputable def D1 (g : ℂ → ℝ) (v x : ℂ) : ℝ := fderiv ℝ g x v
noncomputable def D2 (g : ℂ → ℝ) (v w x : ℂ) : ℝ := fderiv ℝ (fderiv ℝ g) x v w
noncomputable def D3 (g : ℂ → ℝ) (u v w x : ℂ) : ℝ := fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x u v w

theorem apply_const {f : ℂ → ℂ →L[ℝ] ℝ} {f' : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {x : ℂ}
    (h : HasFDerivAt f f' x) (w : ℂ) : HasFDerivAt (fun y => f y w) (f'.flip w) x := by
  convert h.clm_apply (hasFDerivAt_const w x) using 1
  ext; simp

theorem apply_const₂ {f : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {f' : ℂ →L[ℝ] ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {x : ℂ}
    (h : HasFDerivAt f f' x) (v w : ℂ) :
    HasFDerivAt (fun y => f y v w) ((f'.flip v).flip w) x := by
  convert (h.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x) using 1
  ext; simp

theorem hasDerivAt_line (x v : ℂ) (s : ℝ) : HasDerivAt (fun s : ℝ => x + (s : ℂ) * v) v s := by
  simpa using ((hasDerivAt_id s).ofReal_comp.mul_const v).const_add x

theorem hasFDerivAt_D1 {g : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 2 g x) (w : ℂ) :
    HasFDerivAt (D1 g w) ((fderiv ℝ (fderiv ℝ g) x).flip w) x := by
  have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  exact apply_const h1 w

theorem hasFDerivAt_D2 {g : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 3 g x) (v w : ℂ) :
    HasFDerivAt (D2 g v w) (((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x).flip v).flip w) x := by
  have h1 : HasFDerivAt (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) x :=
    (((h.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  exact apply_const₂ h1 v w

theorem D2_symm {g : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 2 g x) (v w : ℂ) :
    D2 g v w x = D2 g w v x :=
  (h.isSymmSndFDerivAt (by simp)) v w

theorem line_zero (x v : ℂ) : x + ((0 : ℝ) : ℂ) * v = x := by simp

theorem line_g {g : ℂ → ℝ} {x v : ℂ} {s : ℝ} (h : ContDiffAt ℝ 1 g (x + s * v)) :
    HasDerivAt (fun s : ℝ => g (x + s * v)) (D1 g v (x + s * v)) s :=
  (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line x v s)

theorem line_D1 {g : ℂ → ℝ} {x v : ℂ} {s : ℝ} (h : ContDiffAt ℝ 2 g (x + s * v)) (w : ℂ) :
    HasDerivAt (fun s : ℝ => D1 g w (x + s * v)) (D2 g v w (x + s * v)) s := by
  have h2 := hasFDerivAt_D1 h w
  exact h2.comp_hasDerivAt s (hasDerivAt_line x v s)

theorem line_D2 {g : ℂ → ℝ} {x v : ℂ} (h : ContDiffAt ℝ 3 g x) (a b : ℂ) :
    HasDerivAt (fun s : ℝ => D2 g a b (x + s * v)) (D3 g v a b x) 0 := by
  have h' : HasFDerivAt (D2 g a b) (((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x).flip a).flip b)
    (x + ((0 : ℝ) : ℂ) * v) := by rw [line_zero]; exact hasFDerivAt_D2 h a b
  exact h'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x v 0)

/-- `D3 e₁ e₂ e₂ = D3 e₂ e₂ e₁`. -/
theorem D3_symm {g : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ 3 g x) (v w : ℂ) :
    D3 g v w w x = D3 g w w v x := by
  have h1 : D3 g v w w x = D3 g w v w x := by
    have := ((h.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)) v w
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L w) this
  have h2 : D3 g w v w x = D3 g w w v x := by
    have hev : D2 g v w =ᶠ[𝓝 x] D2 g w v := by
      filter_upwards [(h.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by simp)] with y hy
      exact D2_symm hy v w
    have e1 := (hasFDerivAt_D2 h v w).unique ((hasFDerivAt_D2 h w v).congr_of_eventuallyEq hev)
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L w) e1
  rw [h1, h2]

/-- An orthonormal frame. -/
structure Frame (e₁ e₂ : ℂ) : Prop where
  unit : e₁.re ^ 2 + e₁.im ^ 2 = 1
  re₂ : e₂.re = -e₁.im
  im₂ : e₂.im = e₁.re

theorem clm_expand {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (L : ℂ →L[ℝ] X) (v : ℂ) : L v = v.re • L 1 + v.im • L I := by
  have : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
  conv_lhs => rw [this, map_add, map_smul, map_smul]

theorem Frame.sq_sum {e₁ e₂ : ℂ} (hf : Frame e₁ e₂) (g : ℂ → ℝ) (x : ℂ) :
    D1 g e₁ x ^ 2 + D1 g e₂ x ^ 2 = fderiv ℝ g x 1 ^ 2 + fderiv ℝ g x I ^ 2 := by
  rw [D1, D1, clm_expand _ e₁, clm_expand _ e₂, hf.re₂, hf.im₂]
  simp only [smul_eq_mul]
  linear_combination (fderiv ℝ g x 1 ^ 2 + fderiv ℝ g x I ^ 2) * hf.unit

/-- Square of the sound speed for the potential `g`. -/
noncomputable def cs (γ u : ℝ) (g : ℂ → ℝ) (x : ℂ) : ℝ := pseudoSoundSq γ u ‖grad g x‖ (g x)

theorem Frame.cs_eq {e₁ e₂ : ℂ} (hf : Frame e₁ e₂) (γ u : ℝ) (g : ℂ → ℝ) (x : ℂ) :
    cs γ u g x = 1 + (γ - 1) / 2 * u ^ 2 - (γ - 1) / 2 * (D1 g e₁ x ^ 2 + D1 g e₂ x ^ 2) -
      (γ - 1) * g x := by
  rw [cs, pseudoSoundSq_grad, hf.sq_sum]; ring

/-- The equation in a frame. -/
noncomputable def eqF (γ u : ℝ) (e₁ e₂ : ℂ) (g : ℂ → ℝ) (x : ℂ) : ℝ :=
  (1 + (γ - 1) / 2 * u ^ 2 - (γ - 1) / 2 * (D1 g e₁ x ^ 2 + D1 g e₂ x ^ 2) - (γ - 1) * g x) *
    (D2 g e₁ e₁ x + D2 g e₂ e₂ x + 2) -
    (D1 g e₁ x ^ 2 * D2 g e₁ e₁ x + 2 * (D1 g e₁ x * D1 g e₂ x * D2 g e₁ e₂ x) +
      D1 g e₂ x ^ 2 * D2 g e₂ e₂ x) - (D1 g e₁ x ^ 2 + D1 g e₂ x ^ 2)

theorem Frame.eqF_eq {e₁ e₂ : ℂ} (hf : Frame e₁ e₂) {γ u : ℝ} {g : ℂ → ℝ} {x : ℂ}
    (h : ContDiffAt ℝ 2 g x) : eqF γ u e₁ e₂ g x = eqn γ u g x := by
  have hs : hess g x 1 0 = hess g x 0 1 := D2_symm h I 1
  have e2 : ∀ v w : ℂ, D2 g v w x = v.re * w.re * hess g x 0 0 +
      (v.re * w.im + v.im * w.re) * hess g x 0 1 + v.im * w.im * hess g x 1 1 := by
    intro v w
    have hs' : hess g x 1 0 = hess g x 0 1 := hs
    rw [D2, clm_expand _ v]
    simp only [_root_.add_apply, _root_.smul_apply]
    rw [clm_expand (fderiv ℝ (fderiv ℝ g) x 1) w, clm_expand (fderiv ℝ (fderiv ℝ g) x I) w]
    simp only [hess, e, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hs' ⊢
    linear_combination (v.im * w.re) * hs'
  have e1 : ∀ v : ℂ, D1 g v x = v.re * fderiv ℝ g x 1 + v.im * fderiv ℝ g x I := fun v => by
    rw [D1, clm_expand _ v]; simp
  rw [eqF, eqn, pseudoSoundSq_grad, norm_grad_sq, hs]
  have hsq := hf.sq_sum g x
  rw [hsq]
  have p1 : D2 g e₁ e₁ x + D2 g e₂ e₂ x = hess g x 0 0 + hess g x 1 1 := by
    rw [e2, e2, hf.re₂, hf.im₂]
    linear_combination (hess g x 0 0 + hess g x 1 1) * hf.unit
  have p2 : D1 g e₁ x ^ 2 * D2 g e₁ e₁ x + 2 * (D1 g e₁ x * D1 g e₂ x * D2 g e₁ e₂ x) +
      D1 g e₂ x ^ 2 * D2 g e₂ e₂ x = fderiv ℝ g x 1 ^ 2 * hess g x 0 0 +
      2 * (fderiv ℝ g x 1 * fderiv ℝ g x I * hess g x 0 1) + fderiv ℝ g x I ^ 2 * hess g x 1 1 := by
    -- `Dg = D₁ e₁ + D₂ e₂`
    have q1 : D1 g e₁ x * e₁.re + D1 g e₂ x * e₂.re = fderiv ℝ g x 1 := by
      rw [e1, e1, hf.re₂, hf.im₂]; linear_combination (fderiv ℝ g x 1) * hf.unit
    have q2 : D1 g e₁ x * e₁.im + D1 g e₂ x * e₂.im = fderiv ℝ g x I := by
      rw [e1, e1, hf.re₂, hf.im₂]; linear_combination (fderiv ℝ g x I) * hf.unit
    rw [← q1, ← q2, e2, e2, e2]; ring
  rw [p1, p2]; ring

end MachBound
