import PadicCircuits.GaleRelation
import Mathlib.Tactic.LinearCombination

/-! Parameterize the entire fiber of a full-row-rank circuit coefficient matrix. -/

noncomputable section

namespace LocalFewnomial
open Matrix
variable {n : ℕ}

/-- Deleting one invertible column minor leaves one affine parameter on the fiber. -/
theorem exists_coefficient_line {K : Type*} [Field K]
    (C : Matrix (Fin n) (Fin (n+1)) K) (t : Fin (n+1))
    (hC : (C.submatrix id t.succAbove).det ≠ 0) (y₀ : Fin (n+1) → K) :
    ∃ q d : Fin (n+1) → K, d ≠ 0 ∧ C *ᵥ d = 0 ∧
      ∀ y, C *ᵥ y = C *ᵥ y₀ → ∀ i, y i = q i + d i * y t := by
  let B := C.submatrix id t.succAbove
  have hunit : IsUnit B := (isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hC)
  obtain ⟨w, hw⟩ := (mulVec_surjective_iff_isUnit.mpr hunit) (fun i => -C i t)
  let d : Fin (n+1) → K := t.insertNth 1 w
  have hdt : d t = 1 := Fin.insertNth_apply_same ..
  have hCd : C *ᵥ d = 0 := by
    funext i
    rw [mulVec, dotProduct, Fin.sum_univ_succAbove _ t]
    simp only [d, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_one, Pi.zero_apply]
    change C i t + (B *ᵥ w) i = 0
    rw [hw]
    exact add_neg_cancel _
  have hker (z : Fin (n+1) → K) (hz : C *ᵥ z = 0) (hzt : z t = 0) : z = 0 := by
    let z' (j : Fin n) := z (t.succAbove j)
    have hz' : B *ᵥ z' = 0 := by
      funext i
      have h := congrFun hz i
      change ∑ j, C i j * z j = 0 at h
      rw [Fin.sum_univ_succAbove _ t, hzt, mul_zero, zero_add] at h
      exact h
    have hz0 : z' = 0 := (mulVec_injective_iff_isUnit.mpr hunit) (hz'.trans (mulVec_zero B).symm)
    exact funext (fun i => Fin.succAboveCases t hzt (congrFun hz0) i)
  let q (i) := y₀ i - d i * y₀ t
  refine ⟨q, d, ?_, hCd, ?_⟩
  · intro hd
    exact one_ne_zero (hdt.symm.trans (congrFun hd t))
  · intro y hy
    let z := y - y₀ - (y t - y₀ t) • d
    have hz : C *ᵥ z = 0 := by
      rw [show z = y - y₀ - (y t - y₀ t) • d from rfl, mulVec_sub, mulVec_sub, mulVec_smul,
        hy, hCd, smul_zero, sub_self, sub_zero]
    have hzt : z t = 0 := by simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdt, mul_one, sub_self]
    intro i
    have hi := congrFun (hker z hz hzt) i
    change y i - y₀ i - (y t - y₀ t) * d i = 0 at hi
    dsimp only [q]
    linear_combination hi

end LocalFewnomial
