/-
  Bridge.lean: comparison of the elementary definitions in Core.lean, Automatic.lean and
  Dichotomy.lean with Mathlib's primes, prime powers, digits and real numbers.
-/
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Factorization.PrimePow
import Dichotomy
namespace CDM26

theorem isPrime_iff {p : ℕ} : IsPrime p ↔ p.Prime := Nat.prime_def.symm

theorem isPrimePower_iff {k : ℕ} : IsPrimePower k ↔ IsPrimePow k := by
  rw [isPrimePow_nat_iff]
  constructor
  · rintro ⟨p, a, hp, ha, rfl⟩
    exact ⟨p, a, isPrime_iff.1 hp, ha, rfl⟩
  · rintro ⟨p, a, hp, ha, rfl⟩
    exact ⟨p, a, isPrime_iff.2 hp, ha, rfl⟩

/-- `f_k` reads the first nonzero entry of the little-endian digit list. -/
theorem f_k_eq_digits {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    f_k k n = if (Nat.digits k n).find? (· ≠ 0) = some 1 then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [f_k]
    · rw [Nat.digits_def' (by omega) h, List.find?_cons]
      have h1 := Nat.div_add_mod n k
      by_cases h0 : n % k = 0
      · have h2 : f_k k n = f_k k (n / k) := by
          conv_lhs => rw [← h1, h0, Nat.add_zero]
          exact f_k_mul hk
        rw [h2, ih _ (Nat.div_lt_self h (by omega))]
        simp [h0]
      · conv_lhs => rw [← h1]
        rw [f_k_of_digit (by omega) (Nat.mod_lt _ (by omega))]
        simp [h0]

theorem partialSumInt_cast {b : ℕ} (hb : 2 ≤ b) (d : ℕ → Fin b) (n : ℕ) :
    ((partialSumInt b (fun t => (d t).val) n : ℤ) : ℝ) =
      (b : ℝ) ^ n * ∑ t ∈ Finset.range n, Real.ofDigitsTerm d t := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  induction n with
  | zero => simp [partialSumInt]
  | succ n ih =>
    rw [partialSumInt_succ, Finset.sum_range_succ]
    push_cast
    rw [ih, Real.ofDigitsTerm]
    field_simp
    ring

/-- Equal real numbers have the same value in the sense of `SameBaseReal`. -/
theorem sameBaseReal_of_ofDigits_eq {b : ℕ} (hb : 2 ≤ b) {d d' : ℕ → Fin b}
    (h : Real.ofDigits d = Real.ofDigits d') :
    SameBaseReal b (fun t => (d t).val) (fun t => (d' t).val) := by
  intro m
  have h1 := (Real.summable_ofDigitsTerm (digits := d)).hasSum.tendsto_sum_nat
  have h2 := (Real.summable_ofDigitsTerm (digits := d')).hasSum.tendsto_sum_nat
  have h3 := h1.sub h2
  rw [show ∑' t, Real.ofDigitsTerm d t = ∑' t, Real.ofDigitsTerm d' t from h, sub_self] at h3
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h3) (1 / ((m : ℝ) + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h4 := hN n hn
  rw [Real.dist_eq, sub_zero] at h4
  have hpos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have h5 : ((Int.natAbs (partialSumInt b (fun t => (d t).val) n -
      partialSumInt b (fun t => (d' t).val) n) : ℕ) : ℝ) =
      (b : ℝ) ^ n * |∑ t ∈ Finset.range n, Real.ofDigitsTerm d t -
        ∑ t ∈ Finset.range n, Real.ofDigitsTerm d' t| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, partialSumInt_cast hb, partialSumInt_cast hb,
      ← mul_sub, abs_mul, abs_of_pos hpos]
  have h6 : |∑ t ∈ Finset.range n, Real.ofDigitsTerm d t -
      ∑ t ∈ Finset.range n, Real.ofDigitsTerm d' t| * m < 1 := by
    have h7 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ h7] at h4
    nlinarith [abs_nonneg (∑ t ∈ Finset.range n, Real.ofDigitsTerm d t -
      ∑ t ∈ Finset.range n, Real.ofDigitsTerm d' t)]
  have h8 : ((Int.natAbs (partialSumInt b (fun t => (d t).val) n -
      partialSumInt b (fun t => (d' t).val) n) * m : ℕ) : ℝ) < ((b ^ n : ℕ) : ℝ) := by
    push_cast [h5]
    rw [mul_assoc]
    nlinarith
  exact_mod_cast h8

end CDM26
