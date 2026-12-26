import Hurwitz.Statement

/-! Algebra from the two classical inputs: polynomial calculus, the matrix `df_i(X_j)`, the
degrees, the discriminant, and orbits as fibres of the invariants. -/

open MvPolynomial Complex

namespace CaseFree

variable {n : ℕ}

/-- Homogeneous polynomials scale. -/
lemma eval_smul_of_hom {p : MvPolynomial (Fin n) ℂ} {k : ℕ} (hp : p.IsHomogeneous k) (t : ℂ)
    (x : Fin n → ℂ) : eval (t • x) p = t ^ k * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : ∑ i ∈ s.support, s i = k := by
    have := hp (mem_support_iff.1 hs)
    have e : s.degree = k := by rw [Finsupp.degree_eq_weight_one]; exact this
    exact e
  have h2 : ∏ i ∈ s.support, (t • x) i ^ s i = t ^ k * ∏ i ∈ s.support, x i ^ s i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum, h1]
  rw [h2]; ring

/-- The `j`-th coordinate. -/
noncomputable def crd (j : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j

/-- The derivative of a polynomial function. -/
lemma hasFDerivAt_eval (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    HasFDerivAt (fun y => eval y p)
      (∑ j, eval x (pderiv j p) • crd j) x := by
  have key : ∃ L : (Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => eval y p) L x ∧
      ∀ y, L y = ∑ j, eval x (pderiv j p) * y j := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, ?_, fun y => by simp⟩
      simp only [eval_C]
      exact hasFDerivAt_const a x
    | add p q hp hq =>
      obtain ⟨L, h1, h2⟩ := hp
      obtain ⟨L', h1', h2'⟩ := hq
      refine ⟨L + L', ?_, fun y => ?_⟩
      · have e : (fun y => eval y (p + q)) = (fun y => eval y p) + fun y => eval y q := by
          funext y; simp
        rw [e]; exact h1.add h1'
      · change L y + L' y = _
        rw [h2, h2', ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_add]; ring
    | mul_X p i hp =>
      obtain ⟨L, h1, h2⟩ := hp
      refine ⟨eval x p • crd i + x i • L, ?_, fun y => ?_⟩
      · have e : (fun y => eval y (p * X i)) = (fun y => eval y p) * fun y => y i := by
          funext y; simp
        rw [e]
        exact h1.mul (show HasFDerivAt (fun y : Fin n → ℂ => y i) (crd i) x from
          hasFDerivAt_apply (𝕜 := ℂ) i x)
      · change eval x p * y i + x i * L y = _
        have e2 : ∀ j, eval x (pderiv j (p * X i)) =
            (if j = i then eval x p else 0) + x i * eval x (pderiv j p) := fun j => by
          rw [Derivation.leibniz, pderiv_X]
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj, Ne.symm hj]
        rw [h2, Finset.mul_sum]
        simp only [e2, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
        simp [mul_assoc]
  obtain ⟨L, h1, h2⟩ := key
  refine h1.congr_fderiv ?_
  ext1 y
  rw [h2]
  simp [crd]

/-- `df_x(y)`. -/
noncomputable def dv (p : MvPolynomial (Fin n) ℂ) (x y : Fin n → ℂ) : ℂ :=
  ∑ j, eval x (pderiv j p) * y j

lemma dv_eq (p : MvPolynomial (Fin n) ℂ) (x y : Fin n → ℂ) :
    fderiv ℂ (fun z => eval z p) x y = dv p x y := by
  rw [(hasFDerivAt_eval p x).fderiv]
  simp [dv, crd]

lemma dv_invariant {W : Subgroup (GLn n)} {p : MvPolynomial (Fin n) ℂ} (hp : IsInvariant W p)
    {w : GLn n} (hw : w ∈ W) (x y : Fin n → ℂ) : dv p (w x) (w y) = dv p x y := by
  have h1 : HasFDerivAt (fun z => eval (w z) p)
      ((fderiv ℂ (fun z => eval z p) (w x)).comp w.toContinuousLinearEquiv.toContinuousLinearMap)
      x := by
    have := (hasFDerivAt_eval p (w x)).differentiableAt.hasFDerivAt
    exact HasFDerivAt.comp x this w.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have h2 : (fun z => eval (w z) p) = fun z => eval z p := funext fun z => hp w hw z
  rw [h2] at h1
  rw [← dv_eq, ← dv_eq, h1.fderiv]
  rfl

lemma dv_smul_left {p : MvPolynomial (Fin n) ℂ} {k : ℕ} (hp : p.IsHomogeneous k) (t : ℂ)
    (x y : Fin n → ℂ) : dv p (t • x) y = t ^ (k - 1) * dv p x y := by
  simp only [dv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [eval_smul_of_hom hp.pderiv]; ring

lemma dv_smul_right (p : MvPolynomial (Fin n) ℂ) (t : ℂ) (x y : Fin n → ℂ) :
    dv p x (t • y) = t * dv p x y := by
  simp only [dv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp; ring

/-- A matrix with nonzero determinant has a nonzero diagonal after a permutation. -/
lemma exists_perm {M : Matrix (Fin n) (Fin n) ℂ} (h : M.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, M (σ i) i ≠ 0 := by
  rw [Matrix.det_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, fun i hi => hσ ?_⟩
  rw [Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ i) hi, smul_zero]

/-- Evaluating a substituted polynomial. -/
lemma eval_subst (g : Fin n → MvPolynomial (Fin n) ℂ) (Q : MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) : eval x (aeval g Q) = eval (fun i => eval x (g i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

/-- A linear form as a polynomial. -/
lemma exists_poly (φ : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    ∃ p : MvPolynomial (Fin n) ℂ, ∀ z, eval z p = φ z := by
  refine ⟨∑ j, C (φ (Pi.single j 1)) * X j, fun z => ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X]
  conv_rhs => rw [← Finset.univ_sum_single z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (z j) : Fin n → ℂ) = z j • Pi.single j 1 by
    rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]

/-- Invariants separate orbits. -/
lemma orbit_of_invariants {W : Subgroup (GLn n)} [Finite W] {x y : Fin n → ℂ}
    (h : ∀ p, IsInvariant W p → eval x p = eval y p) : ∃ w ∈ W, w x = y := by
  classical
  have := Fintype.ofFinite W
  -- the product of `a·x - a·(w y)` over `w` vanishes for every `a`
  have key : ∀ a : Fin n → ℂ, ∏ w : W, (∑ i, a i * (x i - (w : GLn n) y i)) = 0 := by
    intro a
    let φ : (Fin n → ℂ) →ₗ[ℂ] ℂ := ∑ i, a i • LinearMap.proj i
    have hφ : ∀ z, φ z = ∑ i, a i * z i := fun z => by simp [φ]
    choose p hp using fun w : W => exists_poly (φ.comp (w : GLn n).toLinearMap)
    let N : MvPolynomial (Fin n) ℂ := ∏ w : W, (C (φ x) - p w)
    have hN : ∀ z, eval z N = ∏ w : W, (φ x - φ ((w : GLn n) z)) := fun z => by
      simp only [N, map_prod, map_sub, eval_C, hp]; rfl
    have hinv : IsInvariant W N := by
      intro u hu z
      rw [hN, hN]
      exact Fintype.prod_equiv (Equiv.mulRight (⟨u, hu⟩ : W)) _ _ fun w => rfl
    have h1 := h N hinv
    rw [hN, hN, Finset.prod_eq_zero (Finset.mem_univ (1 : W)) (by simp)] at h1
    rw [h1]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [hφ, hφ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 : ∏ w : W, (∑ i, X i * C (x i - (w : GLn n) y i) : MvPolynomial (Fin n) ℂ) = 0 := by
    refine MvPolynomial.funext fun a => ?_
    simp only [map_prod, map_sum, map_mul, eval_X, eval_C, map_zero]
    exact key a
  obtain ⟨w, -, hw⟩ := Finset.prod_eq_zero_iff.1 h0
  refine ⟨(w : GLn n)⁻¹, W.inv_mem w.2, ?_⟩
  have h2 : x = (w : GLn n) y := by
    funext i
    have := congrArg (eval (Pi.single i 1)) hw
    simp only [map_sum, map_mul, eval_X, eval_C, map_zero] at this
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at this
    simpa [sub_eq_zero] using this
  rw [h2]
  exact (w : GLn n).symm_apply_apply y

end CaseFree
