import PadicCircuits.GaleFibers
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The integral toric relation and its pairing with a tangent to the coefficient line. -/

noncomputable section
open scoped Classical
namespace LocalFewnomial

open Matrix
variable {p n : ℕ} [Fact p.Prime]

/-- Separate a row of an integer exponent matrix and clear the inverse of the remaining minor. -/
theorem exists_circuit_relation (E : Matrix (Fin (n+1)) (Fin n) ℤ) (t : Fin (n+1))
    (hE : (E.submatrix t.succAbove id).det ≠ 0) :
    ∃ β : Fin (n+1) → ℤ, β t ≠ 0 ∧ β ᵥ* E = 0 := by
  let B := E.submatrix t.succAbove id
  let b := E t ᵥ* B.adjugate
  let β : Fin (n+1) → ℤ := t.insertNth B.det (-b)
  have hb : b ᵥ* B = B.det • E t := by
    rw [show b = E t ᵥ* B.adjugate from rfl, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
  refine ⟨β, ?_, ?_⟩
  · simpa only [β, Fin.insertNth_apply_same] using hE
  · funext j
    rw [vecMul_apply, dotProduct, Fin.sum_univ_succAbove _ t]
    simp only [β, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Pi.neg_apply,
      neg_mul, Finset.sum_neg_distrib, Pi.zero_apply]
    change B.det * E t j + -(b ᵥ* B) j = 0
    rw [hb]
    simp

/-- An integral exponent relation is exactly a multiplicative relation on the torus. -/
theorem product_of_circuit_relation (E : Matrix (Fin (n+1)) (Fin n) ℤ)
    (β : Fin (n+1) → ℤ) (hrel : β ᵥ* E = 0) (x : Fin n → ℚ_[p]) (hx : ∀ j, x j ≠ 0) :
    ∏ i, (monomial (E i) x) ^ β i = 1 := by
  let R : Matrix (Fin 1) (Fin (n+1)) ℤ := fun _ => β
  have hrow : (R * E) 0 = (0 : Fin n → ℤ) := hrel
  have h := monomial_matrix_mul R E x hx 0
  rw [hrow] at h
  simpa only [R, monomial, Pi.zero_apply, zpow_zero, Finset.prod_const_one] using h

/-- The kernel of the nonzero integral relation is the column space over a field. -/
private theorem exists_mulVec_of_relation {K : Type*} [Field K]
    (E : Matrix (Fin (n+1)) (Fin n) K) (t : Fin (n+1))
    (hE : (E.submatrix t.succAbove id).det ≠ 0) (β : Fin (n+1) → K)
    (ht : β t ≠ 0) (hrel : β ᵥ* E = 0) (z : Fin (n+1) → K) (hz : β ⬝ᵥ z = 0) :
    ∃ v, E *ᵥ v = z := by
  let B := E.submatrix t.succAbove id
  have hunit : IsUnit B := (isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hE)
  obtain ⟨v, hv⟩ := (mulVec_surjective_iff_isUnit.mpr hunit) (fun i => z (t.succAbove i))
  have hrow (i : Fin n) : (E *ᵥ v) (t.succAbove i) = z (t.succAbove i) := congrFun hv i
  have hprod : β ⬝ᵥ (E *ᵥ v) = β ⬝ᵥ z := by rw [dotProduct_mulVec, hrel, zero_dotProduct, hz]
  unfold dotProduct at hprod
  rw [Fin.sum_univ_succAbove _ t, Fin.sum_univ_succAbove (fun i => β i * z i) t] at hprod
  simp only [hrow] at hprod
  have hself := mul_left_cancel₀ ht (add_right_cancel hprod)
  exact ⟨v, funext (fun i => Fin.succAboveCases t hself hrow i)⟩

/-- A nonzero direction in the kernel of the coefficient matrix pairs nontrivially
with the toric relation at every nonsingular point. -/
theorem circuit_log_ne_zero (C : Matrix (Fin n) (Fin (n+1)) ℚ_[p])
    (E : Matrix (Fin (n+1)) (Fin n) ℤ) (t : Fin (n+1))
    (hE : (E.submatrix t.succAbove id).det ≠ 0) (β : Fin (n+1) → ℤ)
    (ht : β t ≠ 0) (hrel : β ᵥ* E = 0) (y d : Fin (n+1) → ℚ_[p]) (hy : ∀ i, y i ≠ 0)
    (hd : d ≠ 0) (hCd : C *ᵥ d = 0)
    (hdet : (C * diagonal y * E.map (Int.cast : ℤ → ℚ_[p])).det ≠ 0) :
    ∑ i, (β i : ℚ_[p]) * d i / y i ≠ 0 := by
  let F := E.map (Int.cast : ℤ → ℚ_[p])
  let γ (i : Fin (n+1)) : ℚ_[p] := β i
  let z (i : Fin (n+1)) := d i / y i
  have hF : (F.submatrix t.succAbove id).det ≠ 0 := by
    change ((E.submatrix t.succAbove id).map (Int.cast : ℤ → ℚ_[p])).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hE
  have hγ : γ ᵥ* F = 0 := by
    funext j
    have h := congrFun hrel j
    change ∑ i, β i * E i j = 0 at h
    change ∑ i, (β i : ℚ_[p]) * (E i j : ℚ_[p]) = 0
    exact_mod_cast h
  intro hsum
  have horth : γ ⬝ᵥ z = 0 := by simpa only [dotProduct, γ, z, mul_div_assoc] using hsum
  have ht' : γ t ≠ 0 := by
    change (β t : ℚ_[p]) ≠ 0
    exact_mod_cast ht
  obtain ⟨v, hv⟩ := exists_mulVec_of_relation F t hF γ ht' hγ z horth
  have hyz : diagonal y *ᵥ z = d := by
    funext i
    rw [mulVec_diagonal]
    change y i * (d i / y i) = d i
    field_simp [hy i]
  have hu : IsUnit (C * diagonal y * F) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hv0 : v = 0 := by
    apply mulVec_injective_iff_isUnit.mpr hu
    rw [mulVec_zero, ← mulVec_mulVec, hv, ← mulVec_mulVec, hyz, hCd]
  apply hd
  rw [← hyz, ← hv, hv0, mulVec_zero, mulVec_zero]

end LocalFewnomial
