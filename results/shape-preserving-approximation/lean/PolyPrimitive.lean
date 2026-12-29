import Primitives

noncomputable section
open Set MeasureTheory Polynomial
namespace KLPS

lemma exists_antiderivative (p : Poly) :
    ∃ P : Poly, P.natDegree ≤ p.natDegree+1 ∧ derivative P = p := by
  let P : Poly := ∑ i ∈ Finset.range (p.natDegree+1),
    monomial (i+1) (p.coeff i / (i+1 : ℝ))
  have h (i : ℕ) : P.coeff (i+1) = p.coeff i / (i+1 : ℝ) := by
    simp only [P, finsetSum_coeff, coeff_monomial, Nat.succ.injEq,
      Finset.sum_ite_eq', Finset.mem_range]
    split
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i), zero_div]
  refine ⟨P,natDegree_le_iff_coeff_eq_zero.mpr ?_,?_⟩
  · rintro (_|i) hi
    · omega
    rw [h, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  ext i
  rw [coeff_derivative, h, div_mul_cancel₀ _ (by positivity)]

lemma poly_prim (p : Poly) (q : ℕ) :
    ∃ P : Poly, P.natDegree ≤ p.natDegree+q ∧ val P = prim q (val p) := by
  induction q with
  | zero => exact ⟨p,le_rfl,rfl⟩
  | succ q ih =>
    obtain ⟨Q,hQ,e⟩ := ih
    obtain ⟨P,hP,hd⟩ := exists_antiderivative Q
    refine ⟨P - Polynomial.C (val P (-1)), (natDegree_sub_le _ _).trans
      (max_le (by omega) (by simp)), ?_⟩
    rw [prim_succ, ← e]
    ext x
    rw [J, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := val P) (by
      intro y _
      rw [← hd]
      exact P.hasDerivAt y) ((global_val Q).continuous.intervalIntegrable _ _)]
    simp [val]

end KLPS

#print axioms KLPS.poly_prim
