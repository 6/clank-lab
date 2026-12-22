import Clean.Lift
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

namespace Clean
open Module LinearMap Polynomial
noncomputable section
variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

lemma baerPID {R M : Type*} [CommRing R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] (div : ∀ a : R, a ≠ 0 → ∀ y : M, ∃ x : M, a • x = y) :
    Baer R M := by
  intro I g
  let a := Submodule.IsPrincipal.generator I
  let v : I := ⟨a, Submodule.IsPrincipal.generator_mem I⟩
  obtain ⟨x,hx⟩ : ∃ x : M, a • x = g v := by
    by_cases ha : a = 0
    · have hv : v = 0 := Subtype.ext ha
      exact ⟨0, by rw [smul_zero, hv, map_zero]⟩
    exact div a ha _
  refine ⟨toSpanSingleton R M x, fun y hy => ?_⟩
  have mem : y ∈ Ideal.span {a} := by
    rw [show Ideal.span {a} = I from Submodule.IsPrincipal.span_singleton_generator I]
    exact hy
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp mem
  have hy' : (⟨y,hy⟩ : I) = b • v := Subtype.ext (hb.trans (mul_comm _ _))
  rw [hy',map_smul,← hx,← mul_smul,mul_comm b,← hb]
  rfl

lemma baerLocal (A : End K U) (hs : Function.Surjective A) (hn : LocalNil A) :
    Baer K[X] (AEval' A) := by
  have sur (n : ℕ) (y : AEval' A) : ∃ x : AEval' A, (X : K[X]) ^ n • x = y := by
    induction n generalizing y with
    | zero => exact ⟨y, by simp⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih y
      obtain ⟨u,hu⟩ := hs ((AEval'.of A).symm x)
      refine ⟨AEval'.of A u, ?_⟩
      rw [pow_succ,mul_smul,AEval'.X_smul_of,hu,LinearEquiv.apply_symm_apply,hx]
  apply baerPID
  intro p hp y
  obtain ⟨q,hq,nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero,sub_zero] at hq nd
  obtain ⟨x,hx⟩ := sur (p.rootMultiplicity 0) y
  obtain ⟨n,hn'⟩ := hn ((AEval'.of A).symm x)
  have hz : (X : K[X]) ^ n • x = 0 := by
    apply (AEval'.of A).symm.injective
    rw [← (AEval'.of A).apply_symm_apply x,AEval'.X_pow_smul_of,
        LinearEquiv.symm_apply_apply,map_zero]
    exact hn'
  obtain ⟨a,b,h⟩ := (irreducible_X.coprime_iff_not_dvd.mpr nd).pow_left (m := n)
  have h' := congrArg (fun z : K[X] => z • x) h
  change (a * X^n + b * q) • x = (1 : K[X]) • x at h'
  rw [add_smul,mul_smul,hz,smul_zero,zero_add,one_smul,mul_comm b,mul_smul] at h'
  exact ⟨b • x, by rw [hq,mul_smul,h',hx]⟩

theorem retractLocal (T : End K V) (A : End K U) (i : U →ₗ[K] V)
    (hi : Function.Injective i) (ht : ∀ x, T (i x) = i (A x))
    (hs : Function.Surjective A) (hn : LocalNil A) :
    ∃ b : V →ₗ[K] U, (∀ x, b (i x) = x) ∧ ∀ x, b (T x) = A (b x) := by
  let j : AEval' A →ₗ[K[X]] AEval' T :=
    ofAEval A ((AEval'.of T).toLinearMap.comp i) (by
      intro x
      change AEval'.of T (i (A x)) = X • AEval'.of T (i x)
      rw [AEval'.X_smul_of,ht])
  have hj : Function.Injective j :=
    (AEval'.of T).injective.comp (hi.comp (AEval'.of A).symm.injective)
  obtain ⟨b,hb⟩ := (baerLocal A hs hn).extension_property j hj LinearMap.id
  refine ⟨(AEval'.of A).symm.toLinearMap.comp ((b.restrictScalars K).comp
    (AEval'.of T).toLinearMap), fun x => ?_, fun x => ?_⟩
  · exact congrArg (AEval'.of A).symm (LinearMap.congr_fun hb (AEval'.of A x))
  · change (AEval'.of A).symm (b (AEval'.of T (T x))) =
      A ((AEval'.of A).symm (b (AEval'.of T x)))
    rw [← AEval'.X_smul_of,map_smul,AEval'.of_symm_X_smul]
end
end Clean
