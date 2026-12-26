import Hurwitz.Dat

/-! The entries generate the group: a reflection subgroup containing the Coxeter element has
degrees at least as large, so it is the whole group. -/

open MvPolynomial Complex

namespace CaseFree

namespace Dat

variable {n : ℕ} (S : Dat n)

/-- Two sets of polynomials invariant under `c`, with `c v = ζ v`, both with independent
derivatives at `v`, have degrees congruent after a permutation. -/
lemma degrees_match {c : GLn n} {v : Fin n → ℂ} {ζ : ℂ} (hv : c v = ζ • v)
    {f f' : Fin n → MvPolynomial (Fin n) ℂ} {d d' : Fin n → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hf' : ∀ i, (f' i).IsHomogeneous (d' i))
    (hinv : ∀ i x y, dv (f i) (c x) (c y) = dv (f i) x y)
    (hinv' : ∀ i x y, dv (f' i) (c x) (c y) = dv (f' i) x y)
    (hJ : (Matrix.of fun i j => eval v (pderiv j (f i))).det ≠ 0)
    (hJ' : (Matrix.of fun i j => eval v (pderiv j (f' i))).det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ζ ^ (d i - 1) = ζ ^ (d' (σ i) - 1) := by
  set J := Matrix.of fun i j => eval v (pderiv j (f i)) with hJdef
  set J' := Matrix.of fun i j => eval v (pderiv j (f' i)) with hJdef'
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  -- `A` expresses the second set of derivatives through the first
  set A := J' * J⁻¹ with hA
  have hAJ : A * J = J' := by rw [hA, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]
  have hAdet : A.det ≠ 0 := by
    intro h; apply hJ'; rw [← hAJ, Matrix.det_mul, h, zero_mul]
  obtain ⟨σ, hσ⟩ := exists_perm hAdet
  have hmul : ∀ i y, dv (f' i) v y = ∑ k, A i k * dv (f k) v y := by
    intro i y
    have h1 : (J'.mulVec y) i = (A.mulVec (J.mulVec y)) i := by
      rw [Matrix.mulVec_mulVec, hAJ]
    exact h1
  have hsurj : ∀ b : Fin n → ℂ, ∃ y, ∀ k, dv (f k) v y = b k := fun b => by
    refine ⟨J⁻¹.mulVec b, fun k => ?_⟩
    have h1 : J.mulVec (J⁻¹.mulVec b) = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    exact congrFun h1 k
  refine ⟨σ, fun k => ?_⟩
  -- compare the values at `y` and `c y`, where `y` is dual to `df_k`
  have e1 : ∀ i y, ζ ^ (d i - 1) * dv (f i) v (c y) = dv (f i) v y := fun i y => by
    rw [← dv_smul_left (hf i), ← hv, hinv]
  have e2 : ∀ i y, ζ ^ (d' i - 1) * dv (f' i) v (c y) = dv (f' i) v y := fun i y => by
    rw [← dv_smul_left (hf' i), ← hv, hinv']
  obtain ⟨z, hz⟩ := hsurj (Pi.single k 1)
  have hcz : c (c.symm z) = z := c.apply_symm_apply z
  have h1 : dv (f' (σ k)) v z = A (σ k) k := by
    rw [hmul, Finset.sum_eq_single k]
    · rw [hz]; simp
    · intro j _ hj; rw [hz]; simp [hj]
    · simp
  have h2 : dv (f' (σ k)) v (c.symm z) = A (σ k) k * ζ ^ (d k - 1) := by
    rw [hmul, Finset.sum_eq_single k]
    · rw [← e1, hcz, hz]; simp
    · intro j _ hj; rw [← e1, hcz, hz]; simp [hj]
    · simp
  have h3 := e2 (σ k) (c.symm z)
  rw [hcz, h1, h2, mul_comm] at h3
  exact (mul_left_cancel₀ (hσ k) h3).symm

/-- A reflection subgroup of `W` containing the Coxeter element is `W`. -/
theorem subgroup_eq (hin : BasicInvariants) {W' : Subgroup (GLn n)} (hle : W' ≤ S.W)
    (hW' : IsReflectionGroup W') (hc : S.c ∈ W') : W' = S.W := by
  have := S.refl.finite
  have hreg : Regular W' S.v := by
    rintro H ⟨s, ⟨hs, hr⟩, rfl⟩
    exact S.reg _ ⟨s, ⟨hle hs, hr⟩, rfl⟩
  obtain ⟨f', d', hom', dpos', -, gen', prodd', -, jac'⟩ := hin n W' hW'
  obtain ⟨h, hh, hdh, -⟩ := S.exists_h
  have hinv' : ∀ i, IsInvariant W' (f' i) := fun i =>
    (gen' _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨σ, hσ⟩ := degrees_match S.hcv S.hom hom'
    (fun i x y => dv_invariant (S.f_inv i) S.hc x y)
    (fun i x y => dv_invariant (hinv' i) hc x y) ((S.jac _).2 S.reg) ((jac' _).2 hreg)
  have h2 : 2 ≤ h := (S.two_le ⟨0, S.npos⟩).trans (hdh _)
  have hprim : IsPrimitiveRoot (exp (2 * Real.pi * I / coxeterNumber S.W)) h := by
    rw [hh]; exact_mod_cast Complex.isPrimitiveRoot_exp h (by omega)
  have hle' : ∀ i, S.d i ≤ d' (σ i) := by
    intro i
    by_contra hlt
    have h3 := hprim.pow_inj (i := S.d i - 1) (j := d' (σ i) - 1)
      (by have := hdh i; have := S.dpos i; omega) (by have := hdh i; have := dpos' (σ i); omega) (hσ i)
    have := dpos' (σ i); have := S.dpos i
    omega
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [← prodd', ← S.prodd, ← Equiv.prod_comp σ d']
  exact Finset.prod_le_prod fun i _ => hle' i

end Dat

end CaseFree
