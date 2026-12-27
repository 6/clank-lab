import Mathlib

/-!
# Powers and linear factors
-/

namespace BTW

open scoped ENNReal

theorem tsum_linear {s : ℝ≥0∞} (hs : s < 1) : ∑' n : ℕ, (n : ℝ≥0∞) * s ^ n ≠ ⊤ := by
  have h1 : s ≠ ⊤ := hs.ne_top
  have h2 : Summable fun n : ℕ => (n : ℝ) ^ 1 * s.toReal ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal h1 ENNReal.one_ne_top).2 hs)
  have h3 := h2.tsum_ofReal_ne_top
  convert h3 using 3 with n
  rw [pow_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1]

/-- A linear factor is absorbed by a larger base. -/
theorem linear_pow {w z : ℝ≥0∞} (h : w < z) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * w ^ n ≤ D * z ^ n := by
  obtain ⟨z', h1, h2⟩ := exists_between h
  have ht : z' ≠ ⊤ := h2.ne_top
  have h0 : z' ≠ 0 := (zero_le.trans_lt h1).ne'
  have hs : w / z' < 1 := by
    rw [ENNReal.div_lt_iff (.inl h0) (.inl ht), one_mul]; exact h1
  refine ⟨∑' n : ℕ, (n : ℝ≥0∞) * (w / z') ^ n + 1,
    ENNReal.add_ne_top.2 ⟨tsum_linear hs, ENNReal.one_ne_top⟩, fun n => ?_⟩
  have h3 : ((n + 1 : ℕ) : ℝ≥0∞) * (w / z') ^ n ≤ ∑' n : ℕ, (n : ℝ≥0∞) * (w / z') ^ n + 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add (ENNReal.le_tsum (f := fun n : ℕ => (n : ℝ≥0∞) * (w / z') ^ n) n)
      (pow_le_one₀ zero_le hs.le)
  calc ((n + 1 : ℕ) : ℝ≥0∞) * w ^ n = ((n + 1 : ℕ) : ℝ≥0∞) * (w / z' * z') ^ n := by
        rw [ENNReal.div_mul_cancel h0 ht]
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * (w / z') ^ n * z' ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul' h3 (pow_le_pow_left' h2.le n)

end BTW
