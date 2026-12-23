import DW.Defs

/-! Determinants of coefficient matrices of power series. -/

open Finset PowerSeries

namespace DW

/-- Rows are the coefficients of degrees `0, …, n-1`. -/
noncomputable def cdet (n : ℕ) (u : Fin n → ℚ⟦X⟧) : ℚ :=
  Matrix.det (Matrix.of fun r j : Fin n => coeff (r : ℕ) (u j))

theorem coeff_pred_mul (n : ℕ) (u v : ℚ⟦X⟧) :
    ∑ r : Fin (n + 1), coeff (r : ℕ) u * coeff ((Fin.rev r : Fin (n + 1)) : ℕ) v
      = coeff n (u * v) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range (fun k => coeff k u * coeff (n - k) v)]
  refine sum_congr rfl fun r _ => ?_
  rw [Fin.val_rev]
  congr 3
  omega

/-- The matrix of pairings `[X^n] u_j v_k` has determinant `± cdet u * cdet v`. -/
theorem cdet_mul_cdet (n : ℕ) (u v : Fin (n + 1) → ℚ⟦X⟧) :
    Matrix.det (Matrix.of fun j k => coeff n (u j * v k))
      = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (n + 1))) : ℤ) : ℚ)
        * (cdet (n + 1) u * cdet (n + 1) v) := by
  have h : (Matrix.of fun j k => coeff n (u j * v k))
      = (Matrix.of fun r j : Fin (n + 1) => coeff (r : ℕ) (u j)).transpose
        * (Matrix.of fun r j : Fin (n + 1) => coeff (r : ℕ) (v j)).submatrix Fin.revPerm id := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply,
      id, Fin.revPerm_apply]
    exact (coeff_pred_mul n _ _).symm
  rw [h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permute]
  unfold cdet
  ring

theorem cdet_pair_eq (n : ℕ) (u v u' v' : Fin (n + 1) → ℚ⟦X⟧)
    (h : ∀ j k, coeff n (u j * v k) = coeff n (u' j * v' k)) :
    cdet (n + 1) u * cdet (n + 1) v = cdet (n + 1) u' * cdet (n + 1) v' := by
  have h1 := cdet_mul_cdet n u v
  have h2 := cdet_mul_cdet n u' v'
  have h3 : (Matrix.of fun j k => coeff n (u j * v k))
      = (Matrix.of fun j k => coeff n (u' j * v' k)) := by ext j k; exact h j k
  rw [h3, h2] at h1
  refine (mul_left_cancel₀ ?_ h1).symm
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (n + 1)))) with h | h <;>
    simp [h]

/-- Multiplying all columns by one series multiplies the determinant by a fixed number. -/
theorem cdet_smul (n : ℕ) (w : ℚ⟦X⟧) (u : Fin n → ℚ⟦X⟧) :
    cdet n (fun j => w * u j)
      = Matrix.det (Matrix.of fun r s : Fin n =>
          if (s : ℕ) ≤ r then coeff ((r : ℕ) - s) w else 0) * cdet n u := by
  unfold cdet
  rw [← Matrix.det_mul]
  congr 1
  ext r j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [mul_comm w, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range
      (fun s => (if s ≤ (r : ℕ) then coeff ((r : ℕ) - s) w else 0) * coeff s (u j)) n]
  rw [← sum_subset (range_subset_range.mpr (Nat.succ_le_of_lt r.2))]
  · refine sum_congr rfl fun s hs => ?_
    rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hs)), mul_comm]
  · intro s _ hs
    rw [ite_eq_right (fun h => hs (mem_range.mpr (Nat.lt_succ_of_le h))), zero_mul]

theorem toeplitz_ne (n : ℕ) (w : ℚ⟦X⟧) (hw : constantCoeff w ≠ 0) :
    Matrix.det (Matrix.of fun r s : Fin n =>
      if (s : ℕ) ≤ r then coeff ((r : ℕ) - s) w else 0) ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simpa [prod_const] using pow_ne_zero n hw
  · intro i j hij
    have : (i : ℕ) < j := hij
    simp only [Matrix.of_apply]
    rw [ite_eq_right (by omega)]

/-- Changing the lower right entry by `t`. -/
theorem det_last_add (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (t : ℚ)
    (h : ∀ i j, B i j = A i j + if i = Fin.last n ∧ j = Fin.last n then t else 0) :
    B.det = A.det + t * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row B (Fin.last n), Matrix.det_succ_row A (Fin.last n)]
  have hs : ∀ j : Fin (n + 1), B.submatrix (Fin.last n).succAbove j.succAbove
      = A.submatrix (Fin.last n).succAbove j.succAbove := by
    intro j; ext a b
    simp [h, Fin.succAbove_last]
  simp only [hs, h, true_and, mul_add, add_mul, sum_add_distrib]
  congr 1
  rw [sum_eq_single (Fin.last n)]
  · simp [Fin.succAbove_last, ← two_mul]
  · intro j _ hj; simp [hj]
  · simp

end DW
