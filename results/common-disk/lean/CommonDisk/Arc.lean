import Mathlib
open Real Set MeasureTheory

/-- Angles with `p < cos θ`, over one period. -/
lemma arc_zero (p : ℝ) :
    volume ({θ : ℝ | p < cos θ} ∩ Ioc (-π) π) = ENNReal.ofReal (2 * arccos p) := by
  have hp := pi_pos
  rcases le_or_gt 1 p with h | h
  · have : {θ : ℝ | p < cos θ} = ∅ := by
      ext θ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (cos_le_one θ).trans h
    rw [this, arccos_of_one_le h]; simp
  rcases lt_or_ge p (-1) with h' | h'
  · have : {θ : ℝ | p < cos θ} = univ := by
      ext θ; simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact h'.trans_le (neg_one_le_cos θ)
    rw [this, univ_inter, volume_Ioc, arccos_of_le_neg_one h'.le]; congr 1; ring
  · have hc : cos (arccos p) = p := cos_arccos h' h.le
    have : {θ : ℝ | p < cos θ} ∩ Ioc (-π) π = Ioo (-(arccos p)) (arccos p) := by
      ext θ
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rw [← abs_lt]
        by_contra h4; push Not at h4
        have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg p) (abs_le.2 ⟨h2.le, h3⟩) h4
        rw [cos_abs, hc] at this; linarith
      · rintro ⟨h1, h2⟩
        have h5 := arccos_le_pi p
        refine ⟨?_, by linarith, by linarith⟩
        have := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) h5 (abs_lt.2 ⟨h1, h2⟩)
        rwa [cos_abs, hc] at this
    rw [this, volume_Ioo]; congr 1; ring

lemma arc (p ψ : ℝ) :
    volume ({θ : ℝ | p < cos (θ - ψ)} ∩ Ioo (-π) π) = ENNReal.ofReal (2 * arccos p) := by
  have hp := pi_pos
  have e1 : volume ({θ : ℝ | p < cos (θ - ψ)} ∩ Ioo (-π) π)
      = volume ({θ : ℝ | p < cos (θ - ψ)} ∩ Ioc (-π) π) :=
    measure_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _) Ioo_ae_eq_Ioc)
  have hm : MeasurableSet {θ : ℝ | p < cos (θ - ψ)} :=
    measurableSet_lt measurable_const (by fun_prop)
  have f1 := isAddFundamentalDomain_Ioc (T := 2*π) (by positivity) (-π) volume
  have f2 := isAddFundamentalDomain_Ioc (T := 2*π) (by positivity) (-π+ψ) volume
  have e2 : volume ({θ : ℝ | p < cos (θ - ψ)} ∩ Ioc (-π) (-π+2*π))
      = volume ({θ : ℝ | p < cos (θ - ψ)} ∩ Ioc (-π+ψ) (-π+ψ+2*π)) := by
    refine f1.measure_set_eq f2 hm ?_
    rintro ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
    ext θ
    simp only [mem_preimage, mem_ofPred_eq, AddSubgroup.mk_vadd, vadd_eq_add, zsmul_eq_mul]
    have : (n:ℝ) * (2*π) + θ - ψ = (θ - ψ) + n * (2*π) := by ring
    rw [this, cos_add_int_mul_two_pi]
  have e3 : {θ : ℝ | p < cos (θ - ψ)} ∩ Ioc (-π+ψ) (-π+ψ+2*π)
      = (fun θ => θ + (-ψ)) ⁻¹' ({θ : ℝ | p < cos θ} ∩ Ioc (-π) π) := by
    ext θ
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_preimage, ← sub_eq_add_neg]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  have e4 : -π + 2*π = π := by ring
  rw [e4] at e2
  rw [e1, e2, e3, measure_preimage_add_right, arc_zero]
