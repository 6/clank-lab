import Scottish110.Orbits
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The claim about `ℝ³`: a smooth, divergence-free, nowhere zero field with uniformly bounded orbits. -/

open scoped ContDiff

namespace Scottish110

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- There is a smooth, nowhere zero, divergence-free field on `ℝ³` through every point of which
there is an orbit defined for all time, and whose orbits all have diameter at most one
constant. -/
def Claim : Prop :=
  ∃ V : E3 → E3, ContDiff ℝ ∞ V ∧ (∀ p, V p ≠ 0) ∧
    (∀ p, LinearMap.trace ℝ E3 (fderiv ℝ V p : E3 →ₗ[ℝ] E3) = 0) ∧
    (∀ p, ∃ γ : ℝ → E3, γ 0 = p ∧ ∀ t, HasDerivAt γ (V (γ t)) t) ∧
    ∃ K : ℝ, ∀ γ : ℝ → E3, (∀ t, HasDerivAt γ (V (γ t)) t) → ∀ s t, dist (γ s) (γ t) ≤ K

/-- Offsets `±2/100`, alternating with the layer. -/
noncomputable def offs (k : ℤ) : ℝ := if Even k then 2 / 100 else -(2 / 100)

lemma offs_isOffset : IsOffset offs := by
  constructor
  · intro k; unfold offs; split_ifs <;> norm_num [abs_le]
  · intro k
    unfold offs
    by_cases h : Even k
    · have h' : ¬ Even (k + 1) := by rw [Int.not_even_iff_odd]; exact h.add_one
      rw [ite_eq_left h, ite_eq_right h']; norm_num [abs_of_pos]
    · have h' : Even (k + 1) := (Int.not_even_iff_odd.1 h).add_one
      rw [ite_eq_right h, ite_eq_left h']; norm_num [abs_of_neg]

/-- Euclidean coordinates to nested pairs. -/
noncomputable def toP : E3 ≃L[ℝ] P :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p 0, p 1, p 2)
      invFun := fun z => !₂[z.1, z.2.1, z.2.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }

lemma toP_apply (p : E3) : toP p = (p 0, p 1, p 2) := rfl
lemma toP_symm_apply (z : P) : toP.symm z = !₂[z.1, z.2.1, z.2.2] := rfl

/-- The answer to Kuperberg's question. -/
theorem claim : Claim := by
  obtain ⟨Y, hY⟩ := exists_plug
  have ho := offs_isOffset
  set U := X Y offs with hU
  have hs : ContDiff ℝ ∞ U := X_contDiff hY ho
  refine ⟨fun p => toP.symm (U (toP p)), ?_, ?_, ?_, ?_, ?_⟩
  · exact toP.symm.contDiff.comp (hs.comp toP.contDiff)
  · intro p hp
    exact X_ne_zero hY ho (toP p) (by simpa using hp)
  · intro p
    have h1 : HasFDerivAt (fun p => toP.symm (U (toP p)))
        ((toP.symm : P →L[ℝ] E3).comp ((fderiv ℝ U (toP p)).comp (toP : E3 →L[ℝ] P))) p :=
      toP.symm.hasFDerivAt.comp p
        ((((hs.differentiable (by simp)) (toP p)).hasFDerivAt).comp p toP.hasFDerivAt)
    rw [h1.fderiv, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ),
      Fin.sum_univ_three]
    have h2 := X_div hY ho (toP p)
    have b0 : toP (EuclideanSpace.single 0 1) = (1, 0, 0) := by simp [toP_apply]
    have b1 : toP (EuclideanSpace.single 1 1) = (0, 1, 0) := by simp [toP_apply]
    have b2 : toP (EuclideanSpace.single 2 1) = (0, 0, 1) := by simp [toP_apply]
    rw [div] at h2
    simpa [EuclideanSpace.inner_single_left, b0, b1, b2, toP_symm_apply] using h2
  · intro p
    obtain ⟨M, hM⟩ := X_bounded hY ho
    obtain ⟨γ, h0, h1⟩ := exists_orbit hs hM (toP p)
    exact ⟨fun t => toP.symm (γ t), by simp [h0], fun t => by
      have h2 : HasDerivAt (fun t => toP.symm (γ t)) (toP.symm (U (γ t))) t :=
        toP.symm.hasFDerivAt.comp_hasDerivAt t (h1 t)
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using h2⟩
  · refine ⟨‖(toP.symm : P →L[ℝ] E3)‖ * 117, fun γ hγ s t => ?_⟩
    have h1 : ∀ t, HasDerivAt (fun t => toP (γ t)) (U (toP (γ t))) t := fun t => by
      have h2 : HasDerivAt (fun t => toP (γ t)) (toP (toP.symm (U (toP (γ t))))) t :=
        toP.hasFDerivAt.comp_hasDerivAt t (hγ t)
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using h2
    have h2 := orbit_bounded hY ho h1 s t
    have h3 := (toP.symm : P →L[ℝ] E3).lipschitzWith.dist_le_mul (toP (γ s)) (toP (γ t))
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      coe_nnnorm] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

end Scottish110
