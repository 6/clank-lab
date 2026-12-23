import DW.Defs

/-! # Reflection and change of rows -/

open PowerSeries

namespace DW
namespace Refl

/-- Path counts without a ceiling. -/
def U (a : ℤ) : ℕ → ℤ → ℤ
  | 0, y => if y = a then 1 else 0
  | 1, y => U a 0 (y - 1) + U a 0 (y + 1)
  | x + 2, y => U a (x + 1) (y - 1) + U a (x + 1) (y + 1) + U a x y

theorem U_reflect (M a : ℤ) : ∀ (x : ℕ) (y : ℤ), U (2 * M - a) x (2 * M - y) = U a x y
  | 0, y => by simp only [U]; congr 1; simp only [eq_iff_iff]; omega
  | 1, y => by
    have h1 := U_reflect M a 0 (y - 1)
    have h2 := U_reflect M a 0 (y + 1)
    rw [show 2 * M - (y - 1) = 2 * M - y + 1 by ring] at h1
    rw [show 2 * M - (y + 1) = 2 * M - y - 1 by ring] at h2
    rw [U.eq_2, U.eq_2, h1, h2, add_comm]
  | x + 2, y => by
    have h1 := U_reflect M a (x + 1) (y - 1)
    have h2 := U_reflect M a (x + 1) (y + 1)
    have h3 := U_reflect M a x y
    rw [show 2 * M - (y - 1) = 2 * M - y + 1 by ring] at h1
    rw [show 2 * M - (y + 1) = 2 * M - y - 1 by ring] at h2
    rw [U, U, h1, h2, h3]; ring

theorem W_eq (M a : ℤ) (ha : a < M) :
    ∀ (x : ℕ) (y : ℤ), y ≤ M → W M a x y = U a x y - U (2 * M - a) x y
  | 0, y, hy => by
    have : y ≠ 2 * M - a := by omega
    simp [W, U, this]
  | 1, y, hy => by
    rcases hy.lt_or_eq with h | rfl
    · rw [W, ite_eq_left h, W_eq M a ha 0 _ (by omega), W_eq M a ha 0 _ (by omega), U.eq_2, U.eq_2]; ring
    · have := U_reflect y a 1 y
      rw [show 2 * y - y = y by ring] at this
      rw [W, ite_eq_right (lt_irrefl _), this, sub_self]
  | x + 2, y, hy => by
    rcases hy.lt_or_eq with h | rfl
    · rw [W, ite_eq_left h, W_eq M a ha (x + 1) _ (by omega), W_eq M a ha (x + 1) _ (by omega),
        W_eq M a ha x _ hy, U, U]; ring
    · have := U_reflect y a (x + 2) y
      rw [show 2 * y - y = y by ring] at this
      rw [W, ite_eq_right (lt_irrefl _), this, sub_self]

/-- Path-count polynomials, one variable marking down-steps and double steps. -/
noncomputable def P : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 1 + Polynomial.X
  | x + 2 => (1 + Polynomial.X) * P (x + 1) + Polynomial.X * P x

theorem U_coeff (a : ℤ) : ∀ (x : ℕ) (y : ℤ), U a x y =
    if (2 : ℤ) ∣ x - (y - a) ∧ 0 ≤ x - (y - a) then (P x).coeff ((x - (y - a)) / 2).toNat else 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  match x, ih with
  | 0, _ => intro y; simp only [U, P, Polynomial.coeff_one]; split_ifs <;> first | rfl | omega
  | 1, _ =>
    intro y
    simp only [U, P, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
    split_ifs <;> first | rfl | omega
  | x + 2, ih =>
    intro y
    have e1 := ih (x + 1) (by omega) (y - 1)
    have e2 := ih (x + 1) (by omega) (y + 1)
    have e3 := ih x (by omega) y
    by_cases h : (2 : ℤ) ∣ ((x + 2 : ℕ) : ℤ) - (y - a) ∧ 0 ≤ ((x + 2 : ℕ) : ℤ) - (y - a)
    · obtain ⟨⟨m, hm⟩, h0⟩ := h
      lift m to ℕ using by omega
      rw [ite_eq_left ⟨⟨m, hm⟩, h0⟩, P, show (((x + 2 : ℕ) : ℤ) - (y - a)) / 2 = m by omega,
        Int.toNat_natCast, U.eq_3]
      push_cast at hm h0 e1 e2 e3
      rw [ite_eq_left ⟨⟨m, by linarith⟩, by linarith⟩,
        show ((x : ℤ) + 1 - (y - 1 - a)) / 2 = m by omega, Int.toNat_natCast] at e1
      cases m with
      | zero =>
        rw [ite_eq_right (by push_cast at hm; omega)] at e2 e3
        rw [e1, e2, e3]; simp [add_mul]
      | succ m =>
        push_cast at hm
        rw [ite_eq_left ⟨⟨m, by linarith⟩, by linarith⟩,
          show ((x : ℤ) + 1 - (y + 1 - a)) / 2 = m by omega, Int.toNat_natCast] at e2
        rw [ite_eq_left ⟨⟨m, by linarith⟩, by linarith⟩,
          show ((x : ℤ) - (y - a)) / 2 = m by omega, Int.toNat_natCast] at e3
        rw [e1, e2, e3]
        simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul]
    · push_cast at h e1 e2 e3
      rw [ite_eq_right (by omega)] at e1 e2 e3
      rw [ite_eq_right (by push_cast; exact h), U.eq_3, e1, e2, e3]; rfl

/-- The entries of the path determinant are coefficients of `(1 - v^(M-l)) P_l`. -/
theorem entry (M : ℤ) (i l e : ℕ) (hM : M = l + e) (hi : 2 * (i : ℤ) < M) :
    W M (2 * i) l l = ((1 - Polynomial.X ^ e) * P l).coeff i := by
  have h2 := U_reflect M (2 * i) l (2 * M - l)
  rw [show 2 * M - (2 * M - (l : ℤ)) = l by ring] at h2
  rw [W_eq M _ hi l l (by omega), h2, U_coeff, U_coeff, sub_mul, one_mul, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow_mul']
  congr 1
  · rw [ite_eq_left ⟨⟨i, by ring⟩, by omega⟩]
    congr 1; omega
  · by_cases h : e ≤ i
    · rw [ite_eq_left h, ite_eq_left ⟨⟨(i : ℤ) - e, by rw [hM]; ring⟩, by omega⟩]
      congr 1; omega
    · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- Closed form from the roots `y = 1/x` and `-t`. -/
theorem P_closed {x t y : ℚ⟦X⟧} (h1 : x + t = 1 - X) (h2 : x * t = X) (hy : x * y = 1) (l : ℕ) :
    Polynomial.aeval (t * y) (P l) * (y + t) = y ^ (l + 1) - (-t) ^ (l + 1) := by
  have hs : y - t = 1 + t * y := by
    linear_combination (-y) * h1 + (1 : ℚ⟦X⟧) * hy - y * h2 + (t - 1 + 1) * hy
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  match l, ih with
  | 0, _ => simp [P]
  | 1, _ =>
    simp only [P, map_add, map_one, Polynomial.aeval_X]
    rw [← hs]; ring
  | l + 2, ih =>
    have e1 := ih (l + 1) (by omega)
    have e2 := ih l (by omega)
    simp only [P, map_add, map_mul, map_one, Polynomial.aeval_X]
    rw [← hs]
    linear_combination (y - t) * e1 + t * y * e2

/-- Substituting `v` with zero constant term and multiplying by `g` acts on the first `n`
coefficients by a matrix. -/
theorem coeff_subst (n : ℕ) (w g : ℚ⟦X⟧) (r : Fin n) (Q : Polynomial ℤ) :
    coeff (r : ℕ) (Polynomial.aeval (X * w) Q * g) =
      ∑ i : Fin n, coeff (r : ℕ) ((X * w) ^ (i : ℕ) * g) * (Q.coeff i : ℚ) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mul, hp, hq, Polynomial.coeff_add, Int.cast_add, mul_add,
      Finset.sum_add_distrib]
  | monomial m c =>
    have hc : Polynomial.aeval (X * w) (Polynomial.monomial m c) * g
        = C (c : ℚ) * ((X * w) ^ m * g) := by
      rw [Polynomial.aeval_monomial]; simp [mul_assoc]
    rw [hc, coeff_C_mul]
    simp only [Polynomial.coeff_monomial]
    by_cases hm : m < n
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [mul_comm]
      · intro b _ hb
        rw [ite_eq_right (fun h => hb (Fin.ext h.symm))]; simp
      · simp
    · rw [Finset.sum_eq_zero, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega),
        mul_zero]
      intro b _
      rw [ite_eq_right (by omega)]; simp

theorem det_subst (n : ℕ) (w g : ℚ⟦X⟧) (hw : constantCoeff w = 1) (hg : constantCoeff g = 1) :
    Matrix.det (Matrix.of fun r i : Fin n => coeff (r : ℕ) ((X * w) ^ (i : ℕ) * g)) = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp only [Matrix.of_apply]
    rw [mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    simp [hw, hg]
  · intro r i h
    have h : r < i := h
    simp only [Matrix.of_apply]
    rw [mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right (by have := Fin.lt_def.1 h; omega)]

end Refl

open Refl in
theorem reflect_statement : ReflectStatement := by
  rintro x t ⟨h1, h2, hx, ht⟩ n k
  obtain ⟨y, hy⟩ : ∃ y, x * y = 1 := ⟨x⁻¹, PowerSeries.mul_inv_cancel x (by rw [hx]; exact one_ne_zero)⟩
  have hy0 : constantCoeff y = 1 := by
    have := congrArg constantCoeff hy
    simpa [hx] using this
  have hv : t * y = X * (y * y) := by linear_combination (y * y) * h2 - (t * y) * hy
  have hdet := det_subst n (y * y) ((y + t) * x ^ (2 * n + k + 1)) (by simp [hy0])
    (by simp [hy0, ht, hx])
  rw [tilingDet, tileDet, Int.cast_det]
  rw [← one_mul (Matrix.det _), ← hdet, ← Matrix.det_mul]
  congr 1
  ext r j
  rw [Matrix.mul_apply]
  simp only [Matrix.map_apply, Matrix.of_apply]
  obtain ⟨m, hm⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
  have hent : ∀ i : Fin n, W (2 * n + k) (2 * i) (2 * j + 1) (2 * j + 1) =
      ((1 - Polynomial.X ^ (2 * m + k + 1)) * P (2 * j + 1)).coeff i := by
    intro i
    have := entry (2 * n + k) i (2 * j + 1) (2 * m + k + 1) (by push_cast [hm]; omega) (by omega)
    push_cast at this
    exact this
  simp only [hent]
  rw [← coeff_subst, ← hv]
  congr 1
  rw [map_mul, mul_assoc, ← mul_assoc _ (y + t), P_closed h1 h2 hy]
  rw [Fice, show n - 1 - (j : ℕ) = m by omega, show 2 * n + k + 1 = (2 * m + k + 1) + (2 * (j + 1)) by omega,
    ← h2]
  simp only [map_sub, map_one, map_pow, Polynomial.aeval_X]
  rw [show 2 * (j : ℕ) + 1 + 1 = 2 * (j + 1) by ring, (even_two_mul _).neg_pow]
  have a1 : ∀ a, x ^ a * y ^ a = 1 := fun a => by rw [← mul_pow, hy, one_pow]
  rw [mul_pow, mul_pow, pow_add x]
  have b1 := a1 (2 * m + k + 1)
  have b2 := a1 (2 * (j + 1))
  generalize x ^ (2 * m + k + 1) = p at *
  generalize y ^ (2 * m + k + 1) = p' at *
  generalize x ^ (2 * ((j : ℕ) + 1)) = q at *
  generalize y ^ (2 * ((j : ℕ) + 1)) = q' at *
  linear_combination (p - t ^ (2 * m + k + 1) * (p * p')) * b2 + (-t ^ (2 * m + k + 1) * (1 - q * t ^ (2 * ((j : ℕ) + 1)))) * b1

end DW

