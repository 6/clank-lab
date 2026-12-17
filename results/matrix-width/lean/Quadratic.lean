import Challenge
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Width.Division

open Polynomial Module

/-- Some element outside the scalars has scalar square. -/
def SquareNoncentral (F D : Type) [Field F] [DivisionRing D] [Algebra F D] : Prop :=
  ∃ x : D, x ∉ Set.range (algebraMap F D) ∧ x ^ 2 ∈ Set.range (algebraMap F D)

/-- Some field of degree two over `F` embeds in `D` over `F`. -/
def QuadraticSubfield (F D : Type) [Field F] [DivisionRing D] [Algebra F D] : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra F L),
    finrank F L = 2 ∧ Nonempty (L →ₐ[F] D)

section

variable {F D E : Type} [Field F] [DivisionRing D] [Algebra F D]
  [DivisionRing E] [Algebra F E]

/-- An injective algebra map carries a square-noncentral element to one. -/
theorem squareNoncentral_of_injective (f : E →ₐ[F] D) (hf : Function.Injective f)
    (h : SquareNoncentral F E) : SquareNoncentral F D := by
  obtain ⟨y, hy, r, hr⟩ := h
  refine ⟨f y, ?_, r, ?_⟩
  · rintro ⟨e, he⟩
    apply hy
    refine ⟨e, hf ?_⟩
    rw [AlgHom.commutes, he]
  · rw [← map_pow, ← hr, AlgHom.commutes]

theorem SquareNoncentral.map (f : E →ₐ[F] D) (h : SquareNoncentral F E) :
    SquareNoncentral F D :=
  squareNoncentral_of_injective f f.toRingHom.injective h

theorem QuadraticSubfield.map (f : E →ₐ[F] D) (h : QuadraticSubfield F E) :
    QuadraticSubfield F D := by
  obtain ⟨L, _, _, h2, ⟨g⟩⟩ := h
  exact ⟨L, inferInstance, inferInstance, h2, ⟨f.comp g⟩⟩

/-- Forward direction: `X ^ 2 - a` is irreducible and its root field embeds. -/
theorem quadraticSubfield_of_squareNoncentral (h : SquareNoncentral F D) :
    QuadraticSubfield F D := by
  obtain ⟨x, hx, a, ha⟩ := h
  set p : F[X] := X ^ 2 - C a with hp
  have hdeg : p.natDegree = 2 := natDegree_X_pow_sub_C
  have hirr : Irreducible p := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) ?_
    intro b hb
    have hb' : b ^ 2 = a := by
      have := hb.eq_zero
      simp [hp] at this
      exact sub_eq_zero.mp this
    have hprod : (x - algebraMap F D b) * (x + algebraMap F D b) = 0 := by
      have hc : x * algebraMap F D b = algebraMap F D b * x := (Algebra.commutes b x).symm
      have : (x - algebraMap F D b) * (x + algebraMap F D b)
          = x ^ 2 - algebraMap F D (b ^ 2) := by
        rw [map_pow, sub_mul, mul_add, mul_add, hc, pow_two, pow_two]; abel
      rw [this, hb', ← ha, sub_self]
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact hx ⟨b, (sub_eq_zero.mp h0).symm⟩
    · exact hx ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h0).symm⟩
  have hp0 : p ≠ 0 := hirr.ne_zero
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hfin : finrank F (AdjoinRoot p) = 2 := by
    rw [(AdjoinRoot.powerBasis hp0).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have hker : ∀ q : F[X], q ∈ Ideal.span {p} → aeval x q = 0 := by
    intro q hq
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    have hx2 : aeval x p = 0 := by simp [hp, ← ha]
    rw [map_mul, hx2, mul_zero]
  exact ⟨AdjoinRoot p, inferInstance, inferInstance, hfin,
    ⟨Ideal.Quotient.liftₐ (Ideal.span {p}) (aeval x) hker⟩⟩

/-- Backward direction: complete the square in a degree-two field, then embed. -/
theorem squareNoncentral_of_quadraticSubfield [CharZero F] (h : QuadraticSubfield F D) :
    SquareNoncentral F D := by
  obtain ⟨L, _, _, h2, ⟨φ⟩⟩ := h
  -- an element of `L` outside the scalars
  obtain ⟨z, hz⟩ : ∃ z : L, z ∉ Set.range (algebraMap F L) := by
    by_contra hall
    push Not at hall
    have : finrank F L ≤ 1 := finrank_le_one (1 : L) fun w => by
      obtain ⟨c, hc⟩ := hall w
      exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
    omega
  have hli : LinearIndependent F ![(1 : L), z] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.mp hst).resolve_right one_ne_zero, rfl⟩
    · exfalso
      apply hz
      refine ⟨-(s / t), ?_⟩
      have : z = t⁻¹ • (t • z) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [this, eq_neg_of_add_eq_zero_right hst, smul_neg, smul_smul,
        Algebra.algebraMap_eq_smul_one, neg_smul, div_eq_inv_mul]
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [h2])
  have hsum := b.sum_repr (z ^ 2)
  rw [Fin.sum_univ_two, coe_basisOfLinearIndependentOfCardEqFinrank] at hsum
  set c := b.repr (z ^ 2) 0
  set d := b.repr (z ^ 2) 1
  have hz2 : z ^ 2 = algebraMap F L c + algebraMap F L d * z := by
    rw [← hsum]
    simp [Algebra.algebraMap_eq_smul_one]
  have hd : algebraMap F L d = 2 * algebraMap F L (d / 2) := by
    rw [← map_ofNat (algebraMap F L) 2, ← map_mul, mul_div_cancel₀ d two_ne_zero]
  set y := z - algebraMap F L (d / 2) with hy
  have hy2 : y ^ 2 = algebraMap F L (c + (d / 2) ^ 2) := by
    rw [hy, map_add, map_pow]
    rw [hd] at hz2
    linear_combination hz2
  have hyF : y ∉ Set.range (algebraMap F L) := by
    rintro ⟨e, he⟩
    apply hz
    refine ⟨e + d / 2, ?_⟩
    rw [map_add, he, hy, sub_add_cancel]
  -- push into `D`
  have hφ : Function.Injective φ := φ.toRingHom.injective
  refine ⟨φ y, ?_, c + (d / 2) ^ 2, ?_⟩
  · rintro ⟨e, he⟩
    apply hyF
    refine ⟨e, hφ ?_⟩
    rw [AlgHom.commutes, he]
  · rw [← map_pow, hy2, AlgHom.commutes]

/-- Square-noncentral elements exist exactly when a quadratic subfield does. -/
theorem squareNoncentral_iff_quadraticSubfield [CharZero F] :
    SquareNoncentral F D ↔ QuadraticSubfield F D :=
  ⟨quadraticSubfield_of_squareNoncentral, squareNoncentral_of_quadraticSubfield⟩

/-- info: 'Width.Division.squareNoncentral_iff_quadraticSubfield' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareNoncentral_iff_quadraticSubfield

end

end Width.Division
