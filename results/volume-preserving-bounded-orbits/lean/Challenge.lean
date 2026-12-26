import Scottish110.Claim

/-!
The statements of the paper, written with Mathlib's own definitions only.

`EuclideanSpace ℝ (Fin 3)` is `ℝ³` with the Euclidean distance `dist`, `fderiv ℝ V p` is the
derivative of `V` at `p`, and its trace is the divergence of `V` at `p`.
-/

open scoped ContDiff

namespace Challenge

/-- Theorem 1: a `C^∞`, nowhere zero, divergence-free vector field on `ℝ³` with an orbit through
every point that is defined for all time, all of whose orbits have diameter at most one constant. -/
theorem uniformly_bounded_orbits :
    ∃ V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ V ∧ (∀ p, V p ≠ 0) ∧
      (∀ p, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ V p).toLinearMap = 0) ∧
      (∀ p, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = p ∧ ∀ t, HasDerivAt γ (V (γ t)) t) ∧
      ∃ K : ℝ, ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t, HasDerivAt γ (V (γ t)) t) →
        ∀ s t, dist (γ s) (γ t) ≤ K :=
  Scottish110.claim

/-- The remark after Theorem 1: by a change of scale, the constant can be any positive number. -/
theorem arbitrarily_small_orbits (ε : ℝ) (hε : 0 < ε) :
    ∃ V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ V ∧ (∀ p, V p ≠ 0) ∧
      (∀ p, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ V p).toLinearMap = 0) ∧
      (∀ p, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = p ∧ ∀ t, HasDerivAt γ (V (γ t)) t) ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t, HasDerivAt γ (V (γ t)) t) →
        ∀ s t, dist (γ s) (γ t) ≤ ε := by
  obtain ⟨V, hs, h0, hd, he, K, hK⟩ := uniformly_bounded_orbits
  set r : ℝ := ε / (|K| + 1) with hr
  have hK1 : 0 < |K| + 1 := by positivity
  have r0 : 0 < r := by positivity
  have hrK : r * K ≤ ε := by
    rw [hr, div_mul_eq_mul_div, div_le_iff₀ hK1]
    nlinarith [le_abs_self K]
  refine ⟨fun p => V (r⁻¹ • p), hs.comp (contDiff_const_smul _), fun p => h0 _, fun p => ?_,
    fun p => ?_, fun γ hγ s t => ?_⟩
  · have h1 : HasFDerivAt (fun p => V (r⁻¹ • p)) (r⁻¹ • fderiv ℝ V (r⁻¹ • p)) p := by
      have h2 := ((hs.differentiable (by simp)) (r⁻¹ • p)).hasFDerivAt.comp p
        ((hasFDerivAt_id p).const_smul r⁻¹)
      refine h2.congr_fderiv ?_
      ext v; simp
    rw [h1.fderiv, ContinuousLinearMap.toLinearMap_smul, map_smul, hd, smul_zero]
  · obtain ⟨γ, g0, g1⟩ := he (r⁻¹ • p)
    refine ⟨fun t => r • γ (r⁻¹ * t), by simp [g0, smul_smul, r0.ne'], fun t => ?_⟩
    have h1 : HasDerivAt (fun t : ℝ => r⁻¹ * t) r⁻¹ t := by
      simpa using (hasDerivAt_id t).const_mul r⁻¹
    refine HasDerivAt.congr_deriv (((g1 (r⁻¹ * t)).scomp t h1).const_smul r) ?_
    simp [smul_smul, r0.ne']
  · have h1 : ∀ t, HasDerivAt (fun t => r⁻¹ • γ (r * t)) (V (r⁻¹ • γ (r * t))) t := fun t => by
      have h2 : HasDerivAt (fun t : ℝ => r * t) r t := by
        simpa using (hasDerivAt_id t).const_mul r
      refine HasDerivAt.congr_deriv (((hγ (r * t)).scomp t h2).const_smul r⁻¹) ?_
      simp [smul_smul, r0.ne']
    have h2 := hK _ h1 (r⁻¹ * s) (r⁻¹ * t)
    simp only [← mul_assoc, mul_inv_cancel₀ r0.ne', one_mul, dist_smul₀, norm_inv,
      Real.norm_of_nonneg r0.le] at h2
    rw [inv_mul_le_iff₀ r0] at h2
    exact h2.trans hrK

end Challenge

/-- info: 'Challenge.uniformly_bounded_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.uniformly_bounded_orbits

/-- info: 'Challenge.arbitrarily_small_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.arbitrarily_small_orbits
