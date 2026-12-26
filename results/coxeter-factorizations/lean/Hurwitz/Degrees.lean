import Hurwitz.Main

/-! Lemma 2 of the paper in one statement: the Coxeter number, the degrees and the eigenvalues
of a Coxeter element. -/

open Complex

namespace CaseFree

namespace Dat

variable {n : ℕ} (S : Dat n)

/-- **Lemma 2.** The number `h` is an integer and `2 ≤ dᵢ ≤ h`. The eigenvalues of `c`, with
multiplicity, are the numbers `ζ ^ (1 - dᵢ)` for `ζ = exp (2πi/h)`, and `1` is not one of them. -/
theorem degrees_eigenvalues : ∃ h : ℕ, coxeterNumber S.W = h ∧ (∀ i, 2 ≤ S.d i ∧ S.d i ≤ h) ∧
    S.c.toLinearMap.charpoly = ∏ i, (Polynomial.X -
      Polynomial.C (exp (2 * Real.pi * I / coxeterNumber S.W) ^ (1 - (S.d i : ℤ)))) ∧
    ¬ Module.End.HasEigenvalue S.c.toLinearMap 1 := by
  obtain ⟨h, hh, hdh, -⟩ := S.exists_h
  refine ⟨h, hh, fun i => ⟨S.two_le i, hdh i⟩, ?_, fun k => ?_⟩
  · set ζ := exp (2 * Real.pi * I / coxeterNumber S.W) with hζ
    have hζ0 : ζ ≠ 0 := exp_ne_zero _
    set J := Matrix.of fun i j => MvPolynomial.eval S.v (MvPolynomial.pderiv j (S.f i)) with hJ
    have hu : IsUnit J.det := isUnit_iff_ne_zero.2 ((S.jac _).2 S.reg)
    have hdv : ∀ i y, dv (S.f i) S.v y = J.mulVec y i := fun i y => rfl
    set A := LinearMap.toMatrix' S.c.toLinearMap with hA
    -- the rows of `J` are eigenvectors of the transpose of `A`
    have hJA : J * A = Matrix.diagonal (fun i => ζ ^ (1 - (S.d i : ℤ))) * J := by
      refine Matrix.toLin'.injective (LinearMap.ext fun y => funext fun i => ?_)
      have e : ζ ^ (S.d i - 1) * dv (S.f i) S.v (S.c y) = dv (S.f i) S.v y := by
        rw [← dv_smul_left (S.hom i), ← S.hcv, dv_invariant (S.f_inv i) S.hc]
      have e1 : ζ ^ (1 - (S.d i : ℤ)) * ζ ^ (S.d i - 1) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hζ0, Nat.cast_sub (S.dpos i)]
        simp
      have e2 : A.mulVec y = S.c y := by rw [hA, LinearMap.toMatrix'_mulVec]; rfl
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, e2,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, ← hdv, ← hdv, ← e, ← mul_assoc, e1, one_mul]
    have hc : A = J⁻¹ * (Matrix.diagonal (fun i => ζ ^ (1 - (S.d i : ℤ))) * J) := by
      rw [← hJA, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
    rw [← LinearMap.charpoly_toMatrix S.c.toLinearMap (Pi.basisFun ℂ (Fin n))]
    change A.charpoly = _
    rw [hc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one,
      Matrix.charpoly_diagonal]
  · obtain ⟨x, hx⟩ := k.exists_hasEigenvector
    exact hx.2 (S.c_fixed (by simpa using hx.apply_eq_smul))

end Dat

end CaseFree
