import Scottish115.Crossings
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.TietzeExtension

noncomputable section
open Set Topology
open scoped ContDiff
namespace Scottish115.Ribbon
open Hopf

/-- Factor a loop through the scalar circle, extend to the plane
and approximate on that circle. -/
theorem smoothLoop (f : unitInterval → V) (hf : Continuous f) (he : f 0 = f 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → V, ContDiff ℝ ∞ g ∧ ∀ t : unitInterval, dist (g (phase t)) (f t) < ε := by
  let K := Metric.sphere (0:ℂ) 1
  let π : unitInterval → K := fun t => ⟨phase t, by simp [K]⟩
  have hc : Continuous π := (phase_cont.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective π := by
    intro z
    obtain ⟨s,hs⟩ := phase_onto (z := z.val) (by simp)
    obtain ⟨t,ht,hm⟩ := modulo_rep zero_lt_one s 0
    exact ⟨⟨t,by simpa using ht⟩,Subtype.ext ((phase_mod hm).symm.trans hs)⟩
  have hi {s t : unitInterval} (h : π s = π t) : f s = f t := by
    obtain ⟨j,hj⟩ := phase_diff (s := s) (t := t) (congrArg Subtype.val h)
    have hm : Modulo 1 s t := ⟨j, by simpa using hj⟩
    rcases hm.trichotomy zero_lt_one with e|e|e
    · rw [Subtype.ext e]
    · have h₀ : s = 0 := Subtype.ext (show s.val = 0 by linarith [s.prop.1, t.prop.2])
      have h₁ : t = 1 := Subtype.ext (show t.val = 1 by linarith [s.prop.1, t.prop.2])
      rwa [h₀,h₁]
    · have h₁ : s = 1 := Subtype.ext (show s.val = 1 by linarith [s.prop.2, t.prop.1])
      have h₀ : t = 0 := Subtype.ext (show t.val = 0 by linarith [s.prop.2, t.prop.1])
      rw [h₁,h₀,he]
  let u := f ∘ Function.surjInv hs
  have hu (t : unitInterval) : u (π t) = f t := hi (Function.surjInv_eq hs _)
  have huc : Continuous u := (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.mpr
    (show Continuous (u ∘ π) by rw [show u ∘ π = f from funext hu]; exact hf)
  let _ : TietzeExtension.{0} V := TietzeExtension.of_homeo
    (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv.toHomeomorph
  obtain ⟨v,hv⟩ := ContinuousMap.exists_restrict_eq (s := K) Metric.isClosed_sphere ⟨u,huc⟩
  have h := ContinuousMap.dense_setOfPred_contDiff (E := ℂ) (F := V) v
  rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity)] at h
  obtain ⟨g,hg,hv'⟩ := h (K,ε) ⟨isCompact_sphere _ _,hε⟩
  refine ⟨g,hg,fun t => ?_⟩
  have hv₁ : v (phase t) = u (π t) := DFunLike.congr_fun hv (π t)
  rw [← hu t, ← hv₁]
  exact hv' _ (π t).prop


variable {p q : S3} {T : S3 ≃ₜ S3} {Q : ℕ}
variable (B : Base p q T Q)

/-- Remove the linear phase to close the path. Correct the smoothed loop
at its initial point by a single constant, then restore the phase. -/
theorem smoothTwist (x : S3) (c : Path x (T x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℝ → V, ContDiff ℝ ∞ F ∧
      (∀ t (j : ℤ), F (t+j) = phase (B.θ*j) • F t) ∧
      F 0 = (B.H.symm x).val ∧
      ∀ t : unitInterval, dist (F t) (B.H.symm (c t)).val < ε := by
  let f : unitInterval → V := fun t => phase (-(B.θ*t)) • (B.H.symm (c t)).val
  have hfc : Continuous f :=
    (phase_cont.comp (continuous_const.mul continuous_subtype_val).neg).smul
      (continuous_subtype_val.comp (B.H.symm.continuous.comp c.continuous))
  have h₀ : f 0 = (B.H.symm x).val := by simp [f]
  have he : f 0 = f 1 := by
    rw [h₀]
    simp [f, B.law, rot_val, smul_smul, ← phase_add]
  obtain ⟨g,hg,h⟩ := smoothLoop f hfc he (half_pos hε)
  let u := f 0 - g 1
  have hu : ‖u‖ < ε/2 := by
    have := h 0
    rw [dist_comm, dist_eq_norm, show (0:unitInterval).val = 0 from rfl, phase_zero] at this
    exact this
  refine ⟨fun t => phase (B.θ*t) • (g (phase t) + u), ?_, ?_, ?_, ?_⟩
  · have := smooth_phase
    fun_prop
  · intro t j
    dsimp only
    rw [phase_add, phase_int, mul_one, mul_add, phase_add, mul_comm (phase _), mul_smul]
  · simp [u,h₀]
  · intro t
    have e : (B.H.symm (c t)).val = phase (B.θ*t) • f t := by
      simp [f, smul_smul, ← phase_add]
    rw [e, dist_eq_norm, ← smul_sub, norm_smul, phase_norm, one_mul,
      add_sub_right_comm]
    have h₁ := h t
    rw [dist_eq_norm] at h₁
    apply (norm_add_le _ _).trans_lt
    linarith

end Scottish115.Ribbon
