import DW.CoreKern
import DW.CoreProp

/-! The alternating identity, from the limit formula for the functional of the kernel. -/

open Finset PowerSeries

namespace DW

theorem Q_high (a : ℕ) : ∀ n, ∀ r ≤ n, coeff r (Q (a + 1) * X ^ n) = 0 := by
  intro n r hr
  rw [Q_succ, show -(X ^ 2 * P a) * X ^ n = X ^ (n + 2) * -P a by ring, coeff_X_pow_mul',
    ite_eq_right (by omega)]

/-- Adding `X^n` to the value at zero. -/
theorem bump_seq (n : ℕ) (f0 f1 : ℚ⟦X⟧) : Bump n 1 (seq f0 f1) (seq (f0 + X ^ n) f1) where
  zero r _ := by rw [seq_zero, seq_zero, map_add, coeff_X_pow]
  succ a r hr := by
    simp only [seq, mul_add, map_add]
    rw [Q_high a n r hr, add_zero]

/-- The two determinants are proportional, with one constant for all sequences. -/
theorem lim_prop (n : ℕ) : ∃ c : ℚ, ∀ F, Rec F → limDet n F = c * tileDet n F := by
  induction n with
  | zero => exact ⟨1, fun F _ => by simp [limDet, tileDet]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    have hne : tileDet n (fun m => seq 0 1 (m + 1)) ≠ 0 := by
      intro h
      apply limDet_shift_ne n
      rw [hc _ (seq_rec 0 1).shift, h, mul_zero]
    have hb := tileDet_bump (bump_seq n 0 1)
    by_cases h : tD (n + 1) 0 1 = 0
    · refine prop_of_ne n (0 + X ^ n) 1 (by simp) ?_
      simp only [tD] at h ⊢
      rw [hb, h, zero_add, one_mul]
      exact hne
    · exact prop_of_ne n 0 1 (by simp) h

theorem tileDet_shift_ne (n : ℕ) : tileDet n (fun m => seq 0 1 (m + 1)) ≠ 0 := by
  obtain ⟨c, hc⟩ := lim_prop n
  intro h
  apply limDet_shift_ne n
  rw [hc _ (seq_rec 0 1).shift, h, mul_zero]

theorem core_of_limit (h : LimitStatement) : CoreStatement := by
  intro n
  induction n with
  | zero =>
    intro F _
    have : kern 0 = MvPolynomial.monomial 0 1 := by simp [kern, kernR]
    rw [this, L_monomial]
    simp [cdet, tileDet]
  | succ n ih =>
    intro F hF
    obtain ⟨c, hc⟩ := h (n + 1)
    obtain ⟨c', hc'⟩ := lim_prop (n + 1)
    have hL : ∀ F, Rec F → L (n + 1) F (kern (n + 1)) = c * c' * tileDet (n + 1) F :=
      fun F hF => by rw [hc F hF, hc' F hF, mul_assoc]
    have h1 := L_kern_bump (bump_seq n 0 1)
    have h2 := tileDet_bump (bump_seq n 0 1)
    rw [hL _ (seq_rec _ _), hL _ (seq_rec _ _), ih _ (seq_rec 0 1).shift, h2] at h1
    have h3 : c * c' = 1 := by
      refine mul_right_cancel₀ (tileDet_shift_ne n) ?_
      linarith
    rw [hL F hF, h3, one_mul]

end DW

