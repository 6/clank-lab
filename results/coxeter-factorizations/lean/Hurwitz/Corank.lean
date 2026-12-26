import Hurwitz.Dat

/-! The stabilizer of a point over a simple root fixes a hyperplane. -/

open MvPolynomial

namespace CaseFree

/-- If two independent combinations of the rows vanish at `z₀`, the determinant has a double
root. -/
lemma sq_dvd_det {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℂ)) {z₀ : ℂ} {u u' : Fin n → ℂ}
    {k : Fin n} (hk : u k ≠ 0) (hu : ∀ j, ∑ i, u i * (A i j).eval z₀ = 0) (hu0 : u' ≠ 0)
    (hk' : u' k = 0) (hu' : ∀ j, ∑ i, u' i * (A i j).eval z₀ = 0) :
    (Polynomial.X - Polynomial.C z₀) * (Polynomial.X - Polynomial.C z₀) ∣ A.det := by
  classical
  have h1 : ∀ j, (Polynomial.X - Polynomial.C z₀) ∣ ∑ i, Polynomial.C (u i) * A i j := fun j => by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_finsetSum]
    simpa using hu j
  choose r hr using h1
  -- the row `k` replaced by the combination, and by the quotient
  have h2 : (A.updateRow k (∑ i, Polynomial.C (u i) • A i)).det = Polynomial.C (u k) * A.det := by
    rw [Matrix.det_updateRow_sum, smul_eq_mul]
  have h3 : (∑ i, Polynomial.C (u i) • A i) = (Polynomial.X - Polynomial.C z₀) • r := by
    funext j
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hr j]; rfl
  rw [h3, Matrix.det_updateRow_smul] at h2
  have h4 : (Polynomial.X - Polynomial.C z₀) ∣ (A.updateRow k r).det := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    change Polynomial.evalRingHom z₀ _ = 0
    rw [RingHom.map_det]
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨u', hu0, funext fun j => ?_⟩
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← hu' j]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = k
    · subst hi; rw [hk', zero_mul, zero_mul]
    · simp [Matrix.updateRow_ne hi]
  have h5 : A.det = Polynomial.C (u k)⁻¹ * ((Polynomial.X - Polynomial.C z₀) * (A.updateRow k r).det) := by
    rw [h2, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hk, Polynomial.C_1, one_mul]
  rw [h5]
  exact Dvd.dvd.mul_left (mul_dvd_mul_left _ h4) _

namespace Dat

variable {n : ℕ} (S : Dat n)

theorem fixed_of_simple {D : MvPolynomial (Fin n) ℂ}
    (hD : ∀ x, eval (fun i => eval x (S.f i)) D = eval x S.P) {a b : Fin n → ℂ} {z₀ : ℂ}
    {p : Polynomial ℂ} (hp : ∀ z, p.eval z = eval (fun i => a i + z * b i) D) (hsep : p.Separable)
    {y : Fin n → ℂ} (hy : ∀ i, eval y (S.f i) = a i + z₀ * b i) {w : GLn n} (hw : w ∈ S.W)
    (hwy : w y = y) : n ≤ Module.finrank ℂ (fixedSpace w) + 1 := by
  classical
  by_contra hcon
  -- `df_i(X_j)` as polynomials in the invariants
  have h1 : ∀ i j, ∃ N, aeval S.f N = S.M i j := fun i j => by
    have := (S.gen _).1 (S.M_inv i j)
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose N hN using h1
  have hdet : (Matrix.of N).det = D := by
    refine S.ai ?_
    have h2 : aeval S.f (Matrix.of N).det = S.P := by
      rw [Dat.P, AlgHom.map_det]
      exact congrArg Matrix.det (Matrix.ext fun i j => hN i j)
    change aeval S.f _ = aeval S.f _
    rw [h2]
    refine MvPolynomial.funext fun x => ?_
    rw [eval_subst, hD]
  -- the matrix along the line
  let A : Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun i j =>
    aeval (fun k => Polynomial.C (a k) + Polynomial.X * Polynomial.C (b k)) (N i j)
  have hev : ∀ (z : ℂ) (q : MvPolynomial (Fin n) ℂ),
      (aeval (fun k => Polynomial.C (a k) + Polynomial.X * Polynomial.C (b k)) q :
        Polynomial ℂ).eval z = eval (fun k => a k + z * b k) q := by
    intro z q
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp, aeval_X, map_mul, eval_X]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hAp : A.det = p := by
    refine Polynomial.funext fun z => ?_
    rw [hp, ← hdet]
    change Polynomial.evalRingHom z _ = _
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j : 2
    exact hev z (N i j)
  have hA0 : ∀ i j, (A i j).eval z₀ = dv (S.f i) y (S.Xv j y) := fun i j => by
    change (aeval _ (N i j) : Polynomial ℂ).eval z₀ = _
    rw [hev, ← eval_M, ← hN, eval_subst]
    exact congrArg (fun a => eval a (N i j)) (funext fun k => (hy k).symm)
  -- the values of the fields lie in the fixed space
  have hX : ∀ j, S.Xv j y ∈ fixedSpace w := fun j => by
    have h : S.Xv j (w y) = w (S.Xv j y) := S.Xeq j w hw y
    rw [hwy] at h
    change w (S.Xv j y) - S.Xv j y = 0
    rw [← h, sub_self]
  -- functionals killing them
  let Φ : (Fin n → ℂ) →ₗ[ℂ] (fixedSpace w →ₗ[ℂ] ℂ) :=
    { toFun := fun u =>
        { toFun := fun x => ∑ i, u i * dv (S.f i) y x
          map_add' := fun x x' => by
            simp only [dv, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            simp only [Submodule.coe_smul, dv_smul_right, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun u u' => LinearMap.ext fun x => by
        change ∑ i, (u + u') i * dv (S.f i) y x = ∑ i, u i * dv (S.f i) y x + ∑ i, u' i * dv (S.f i) y x
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u => LinearMap.ext fun x => by
        change ∑ i, (r • u) i * dv (S.f i) y x = r * ∑ i, u i * dv (S.f i) y x
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hΦ : ∀ u, Φ u = 0 → ∀ j, ∑ i, u i * (A i j).eval z₀ = 0 := fun u hu j => by
    have := congrArg (fun φ : fixedSpace w →ₗ[ℂ] ℂ => φ ⟨S.Xv j y, hX j⟩) hu
    simp only [hA0]; exact this
  have hdual : Module.finrank ℂ (fixedSpace w →ₗ[ℂ] ℂ) = Module.finrank ℂ (fixedSpace w) :=
    Subspace.dual_finrank_eq
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) (by
    rw [hdual, Module.finrank_fin_fun]; omega))
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu0
  obtain ⟨u', hu', hu0'⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := Φ.prod (LinearMap.proj k : (Fin n → ℂ) →ₗ[ℂ] ℂ)) (by
      rw [Module.finrank_prod, hdual, Module.finrank_fin_fun, Module.finrank_self]; omega))
  have h6 : (Φ u', u' k) = (0, 0) := hu'
  have h7 := sq_dvd_det A hk (hΦ u hu) hu0' (Prod.ext_iff.1 h6).2 (hΦ u' (Prod.ext_iff.1 h6).1)
  rw [hAp] at h7
  exact Polynomial.not_isUnit_X_sub_C z₀ (hsep.squarefree _ h7)

end Dat

end CaseFree
