import DW.CoreMat

/-! The limit columns and the tiling columns are orthogonal for the alternating pairing. -/

open Finset PowerSeries

namespace DW

noncomputable abbrev tau : ℚ⟦X⟧ := 1 - 4 * X + X ^ 2

/-- `Z^m = P m * Z + Q m`. -/
noncomputable def PQ : ℕ → ℚ⟦X⟧ × ℚ⟦X⟧
  | 0 => (0, 1)
  | m + 1 => (tau * (PQ m).1 + (PQ m).2, -(X ^ 2 * (PQ m).1))

noncomputable abbrev P (m : ℕ) : ℚ⟦X⟧ := (PQ m).1
noncomputable abbrev Q (m : ℕ) : ℚ⟦X⟧ := (PQ m).2

theorem P_zero : P 0 = 0 := rfl
theorem Q_zero : Q 0 = 1 := rfl
theorem P_succ (m : ℕ) : P (m + 1) = tau * P m + Q m := rfl
theorem Q_succ (m : ℕ) : Q (m + 1) = -(X ^ 2 * P m) := rfl

/-- Coefficients with integer index. -/
noncomputable def zc (f : ℚ⟦X⟧) (i : ℤ) : ℚ := if 0 ≤ i then coeff i.toNat f else 0

theorem zc_nat (f : ℚ⟦X⟧) (n : ℕ) : zc f n = coeff n f := by simp [zc]

theorem zc_X_pow (f : ℚ⟦X⟧) (k : ℕ) (i : ℤ) : zc (X ^ k * f) i = zc f (i - k) := by
  unfold zc
  by_cases h : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [ite_eq_left h, Int.toNat_natCast, coeff_X_pow_mul']
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk, ite_eq_left (by omega)]
      congr 2
      omega
    · rw [ite_eq_right hk, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem zc_add (f g : ℚ⟦X⟧) (i : ℤ) : zc (f + g) i = zc f i + zc g i := by
  unfold zc; split_ifs <;> simp

theorem zc_sub (f g : ℚ⟦X⟧) (i : ℤ) : zc (f - g) i = zc f i - zc g i := by
  unfold zc; split_ifs <;> simp

theorem zc_tau (f : ℚ⟦X⟧) (i : ℤ) : zc (tau * f) i = zc f i - 4 * zc f (i - 1) + zc f (i - 2) := by
  have h1 := zc_X_pow f 1 i
  have h2 := zc_X_pow f 2 i
  have h3 : tau * f = f - (X ^ 1 * f + X ^ 1 * f + X ^ 1 * f + X ^ 1 * f) + X ^ 2 * f := by
    unfold tau; ring
  rw [h3, zc_add, zc_sub, zc_add, zc_add, zc_add, h1, h2]
  push_cast
  ring

/-- `P m` is a palindrome of formal degree `2 m - 2`. -/
theorem P_palin (m : ℕ) : ∀ i : ℤ, zc (P m) i = zc (P m) (2 * m - 2 - i) := by
  induction m using Nat.twoStepInduction with
  | zero => intro i; simp [P_zero, zc]
  | one =>
    intro i
    have : P 1 = 1 := by simp [P_succ, P_zero, Q_zero]
    rw [this]
    unfold zc
    simp only [coeff_one]
    push_cast
    split_ifs <;> first | rfl | omega
  | more m h0 h1 =>
    intro i
    have : P (m + 2) = tau * P (m + 1) - X ^ 2 * P m := by rw [P_succ (m + 1), Q_succ]; ring
    rw [this, zc_sub, zc_sub, zc_tau, zc_tau, zc_X_pow, zc_X_pow]
    rw [h1 i, h1 (i - 1), h1 (i - 2), h0 (i - (2 : ℕ))]
    push_cast
    ring_nf

theorem unit_pair (N m : ℕ) (hm : m ≤ N) :
    coeff N ((1 - X ^ (2 * (N + 1 - m))) * P m) = 0 := by
  rw [← zc_nat, sub_mul, one_mul, zc_sub, zc_X_pow, P_palin m N, sub_eq_zero]
  congr 1
  push_cast [Nat.cast_sub (show m ≤ N + 1 by omega)]
  ring

/-- Coordinates of a vector of the limit space. -/
noncomputable def pA (N : ℕ) (x : ℕ → ℚ) : ℚ⟦X⟧ := ∑ j ∈ range N, C (x j) * X ^ j
noncomputable def rA (N : ℕ) (x : ℕ → ℚ) (l : ℕ) : ℚ := ∑ j ∈ range N, Mat (N - 1) l j * x j
noncomputable def qA (N : ℕ) (x : ℕ → ℚ) : ℚ⟦X⟧ :=
  ∑ l ∈ range (N - 1), C (rA N x l) * X ^ (l + 1)

theorem coeff_pA (N : ℕ) (x : ℕ → ℚ) (i : ℕ) : coeff i (pA N x) = if i < N then x i else 0 := by
  simp [pA, coeff_X_pow, mul_ite]

theorem coeff_qA_succ (N : ℕ) (x : ℕ → ℚ) (i : ℕ) :
    coeff (i + 1) (qA N x) = if i < N - 1 then rA N x i else 0 := by
  simp [qA, coeff_X_pow, mul_ite]

theorem coeff_qA_zero (N : ℕ) (x : ℕ → ℚ) : coeff 0 (qA N x) = 0 := by
  simp only [qA, map_sum]
  exact sum_eq_zero fun l _ => by simp

theorem qA_eq (N : ℕ) (x : ℕ → ℚ) : qA N x = X * pA (N - 1) (rA N x) := by
  simp only [qA, pA, mul_sum]
  exact sum_congr rfl fun l _ => by ring

theorem coeff_mul_congr (N : ℕ) (a b c : ℚ⟦X⟧) (h : ∀ i ≤ N, coeff i a = coeff i b) :
    coeff N (a * c) = coeff N (b * c) := by
  rw [coeff_mul, coeff_mul]
  exact sum_congr rfl fun ij hij => by
    rw [h _ (by have := mem_antidiagonal.mp hij; omega)]

theorem coeff_tau_succ (f : ℚ⟦X⟧) (i : ℕ) : coeff (i + 1) (tau * f)
    = coeff (i + 1) f - 4 * coeff i f + if 1 ≤ i then coeff (i - 1) f else 0 := by
  have h := zc_tau f ((i + 1 : ℕ) : ℤ)
  rw [zc_nat, zc_nat, show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℕ) by push_cast; ring, zc_nat] at h
  rw [h]
  congr 1
  unfold zc
  split_ifs
  · congr 2; push_cast; omega
  all_goals first | rfl | (exfalso; omega)

/-- The recursion for the matrices, in terms of series. -/
theorem step_coeff (N : ℕ) (x : ℕ → ℚ) (i : ℕ) (hi : i ≤ N) :
    coeff i (X * pA (N + 1) x + tau * pA N (rA (N + 1) x))
      = coeff i (C (coeff 0 (pA N (rA (N + 1) x))) + qA N (fun j => -rA (N + 1) x j)) := by
  cases i with
  | zero =>
    rw [map_add, map_add, coeff_qA_zero, coeff_zero_X_mul]
    simp [tau]
  | succ i =>
    obtain ⟨d, rfl⟩ : ∃ d, N = d + 1 := ⟨N - 1, by omega⟩
    set R := rA (d + 1 + 1) x with hR
    have hx := congrFun (matBlock_mulVec_Mat d (fun j => x j)) ⟨i, by omega⟩
    have hR' : ∀ l, R l = ∑ j : Fin (d + 1), Mat (d + 1) l j * x j := by
      intro l
      rw [hR, rA, sum_range_succ, Fin.sum_univ_eq_sum_range (fun j => Mat (d + 1) l j * x j)]
      simp only [Nat.add_sub_cancel]
      rw [Mat_eq_zero (d + 1) l (d + 1) (by omega), zero_mul, add_zero]
    simp only [← hR'] at hx
    simp only [Matrix.mulVec, dotProduct, matBlock, Matrix.of_apply, sub_mul,
      sum_sub_distrib] at hx
    have e1 : ∑ j : Fin (d + 1), (if (⟨i, by omega⟩ : Fin (d + 1)) = j then (4 : ℚ) else 0) * R j
        = 4 * R i := by simp
    have e2 : ∑ j : Fin (d + 1), (if i + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = i then (1 : ℚ) else 0) * R j
        = (if i + 1 < d + 1 then R (i + 1) else 0) + if 1 ≤ i then R (i - 1) else 0 := by
      rw [Fin.sum_univ_eq_sum_range
        (fun j => (if i + 1 = j ∨ j + 1 = i then (1 : ℚ) else 0) * R j)]
      have : ∀ j, (if i + 1 = j ∨ j + 1 = i then (1 : ℚ) else 0) * R j
          = (if i + 1 = j then R j else 0) + (if 1 ≤ i ∧ i - 1 = j then R j else 0) := by
        intro j
        split_ifs <;> first | (exfalso; omega) | simp
      simp only [this, sum_add_distrib]
      congr 1
      · simp
      · by_cases h1 : 1 ≤ i
        · simp only [h1, true_and, ite_true]
          rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]
        · simp [h1]
    rw [e1, e2] at hx
    rw [map_add, map_add, coeff_succ_X_mul, coeff_tau_succ, coeff_pA, coeff_pA, coeff_pA, coeff_pA,
      coeff_qA_succ, coeff_C, ite_eq_right (Nat.succ_ne_zero i), zero_add,
      ite_eq_left (show i < d + 1 + 1 by omega), ite_eq_left (show i < d + 1 by omega),
      ite_eq_left (show i - 1 < d + 1 by omega)]
    have e3 : (if i < d + 1 - 1 then rA (d + 1) (fun j => -R j) i else 0)
        = -∑ j : Fin (d + 1), Mat d i j * R j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => Mat d i j * R j), ← sum_neg_distrib]
      split_ifs with h
      · simp only [rA, Nat.add_sub_cancel, mul_neg]
      · symm
        refine sum_eq_zero fun j _ => ?_
        rw [Mat_eq_zero d i j (by omega), zero_mul, neg_zero]
    rw [e3]
    linarith

/-- The limit space is orthogonal to the tiling columns. -/
theorem space_pair (N : ℕ) : ∀ (x : ℕ → ℚ) (m : ℕ), m ≤ N →
    coeff N ((1 - X ^ (2 * (N + 1 - m))) * (pA N x * Q m - qA N x * P m)) = 0 := by
  induction N with
  | zero =>
    intro x m hm
    obtain rfl : m = 0 := by omega
    simp [pA, qA]
  | succ N ih =>
    intro x m hm
    cases m with
    | zero =>
      rw [P_zero, Q_zero, mul_zero, sub_zero, mul_one, sub_mul, one_mul, map_sub,
        coeff_X_pow_mul', ite_eq_right (by omega), sub_zero, coeff_pA, ite_eq_right (by omega)]
    | succ m =>
      have hm' : m ≤ N := by omega
      rw [P_succ, Q_succ, qA_eq, Nat.add_sub_cancel, show N + 1 + 1 - (m + 1) = N + 1 - m by omega]
      set R := rA (N + 1) x with hR
      set E : ℚ⟦X⟧ := 1 - X ^ (2 * (N + 1 - m)) with hE
      have e1 : E * (pA (N + 1) x * -(X ^ 2 * P m) - X * pA N R * (tau * P m + Q m))
          = X * -((X * pA (N + 1) x + tau * pA N R) * (E * P m) + E * (pA N R * Q m)) := by ring
      rw [e1, coeff_succ_X_mul, map_neg, map_add,
        coeff_mul_congr N _ _ _ (fun i hi => step_coeff N x i hi), ← map_add]
      have e2 : pA N (fun j => -R j) = -pA N R := by simp [pA, sum_neg_distrib]
      have h1 := ih (fun j => -R j) m hm'
      have h2 := unit_pair N m hm'
      rw [e2, ← hE] at h1
      rw [← hE] at h2
      have e3 : (C (coeff 0 (pA N R)) + qA N (fun j => -R j)) * (E * P m) + E * (pA N R * Q m)
          = C (coeff 0 (pA N R)) * (E * P m)
            - E * (-pA N R * Q m - qA N (fun j => -R j) * P m) := by ring
      rw [e3, map_sub, coeff_C_mul, h1, h2]
      simp

end DW
