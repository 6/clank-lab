import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.Ring

/-! The finite prime-power expansion used on an occupied circuit annulus. -/

namespace LocalFewnomial

/-- Every entry of the binomial row preceding a prime power is a unit modulo
the prime. Pascal's identity reduces consecutive entries to negatives. -/
theorem not_dvd_choose_before_prime_power {p : ℕ} (hp : p.Prime) (N k : ℕ)
    (hk : k < p ^ N) : ¬ p ∣ (p ^ N - 1).choose k := by
  have hM : 1 ≤ p ^ N := Nat.pow_pos hp.pos
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    intro h
    have hrow := Nat.choose_succ_succ' (p ^ N - 1) k
    rw [Nat.sub_add_cancel hM] at hrow
    have hsum := hp.dvd_choose_pow (n := N) (k := k + 1) (by omega) (by omega)
    rw [hrow] at hsum
    exact ih (by omega) ((Nat.dvd_add_iff_left h).mpr hsum)

/-- Division of the binomial expansion by its positive exponent replaces
the coefficient of degree k+1 by a binomial integer divided by k+1. -/
theorem normalized_choose_succ {K : Type*} [Field K] [CharZero K]
    (M k : ℕ) (hM : 0 < M) :
    (M.choose (k + 1) : K) / (M : K) = ((M - 1).choose k : K) / ((k + 1 : ℕ) : K) := by
  have he := Nat.add_one_mul_choose_eq (M - 1) k
  rw [Nat.sub_add_cancel hM] at he
  have hMK : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hkK : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  apply (div_eq_div_iff hMK hkK).mpr
  rw [mul_comm ((M - 1).choose k : K)]
  exact_mod_cast he.symm

/-- A finite identity in any characteristic-zero field. -/
theorem normalized_binomial_expansion {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (hM : 0 < M) (y : K) :
    ((1 + y) ^ M - 1) / (M : K) =
      ∑ k ∈ Finset.range M, y ^ (k + 1) * (((M - 1).choose k : K) / ((k + 1 : ℕ) : K)) := by
  rw [add_comm (1 : K) y, add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have he := normalized_choose_succ (K := K) M k hM
  simp only [div_eq_mul_inv] at he
  rw [mul_assoc, he]

/-- For a prime power, the nonzero-degree binomial term and the corresponding
divided moment have the same norm at every degree through the exponent. -/
theorem norm_normalized_prime_power_term {p : ℕ} [hp : Fact p.Prime]
    (N k : ℕ) (hk : k < p ^ N) (a : ℚ_[p]) :
    ‖a * (((p ^ N - 1).choose k : ℚ_[p]) / ((k + 1 : ℕ) : ℚ_[p]))‖ =
      ‖a / ((k + 1 : ℕ) : ℚ_[p])‖ := by
  have hunit : ‖((p ^ N - 1).choose k : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr
      (hp.out.coprime_iff_not_dvd.mpr (not_dvd_choose_before_prime_power hp.out N k hk))
  rw [norm_mul, norm_div, hunit, norm_div, mul_one_div]

/-- The finite expansion groups a whole side of a circuit into its weighted
power sums before any norm is taken. -/
theorem weighted_normalized_binomial {K ι : Type*} [Field K] [CharZero K]
    (s : Finset ι) (e y : ι → K) (M : ℕ) (hM : 0 < M) :
    ∑ i ∈ s, e i * (((1 + y i) ^ M - 1) / (M : K)) =
      ∑ k ∈ Finset.range M, (∑ i ∈ s, e i * y i ^ (k + 1)) *
        (((M - 1).choose k : K) / ((k + 1 : ℕ) : K)) := by
  simp_rw [normalized_binomial_expansion M hM]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.sum_mul, mul_assoc]

/-- A unique largest divided moment determines the observed norm at an input
even after unit rescaling of every term and a strictly smaller error. -/
theorem norm_observation_of_unique_moment {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (a b : ι → ℚ_[p]) (i : ι) (hi : i ∈ s)
    (u : ℚ_[p]) (herr : ‖u - ∑ j ∈ s, b j‖ < ‖a i‖)
    (hterm : ∀ j ∈ s, ‖b j‖ = ‖a j‖)
    (hunique : ∀ j ∈ s, j ≠ i → ‖a j‖ < ‖a i‖) : ‖u‖ = ‖a i‖ := by
  classical
  have hpos : 0 < ‖a i‖ := (norm_nonneg _).trans_lt herr
  have hrest : ‖∑ j ∈ s.erase i, b j‖ < ‖a i‖ := by
    rcases (s.erase i).eq_empty_or_nonempty with h | h
    · simpa [h] using hpos
    · obtain ⟨j, hj, hbound⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h b
      have hmem := Finset.mem_erase.mp hj
      exact hbound.trans_lt ((hterm j hmem.2).symm ▸ hunique j hmem.2 hmem.1)
  have hbi := hterm i hi
  have hsum : ‖∑ j ∈ s, b j‖ = ‖a i‖ := by
    rw [← Finset.add_sum_erase _ _ hi, Padic.add_eq_max_of_ne, max_eq_left, hbi]
    · exact hbi ▸ hrest.le
    · exact ne_of_gt (hbi ▸ hrest)
  rw [← hsum] at herr ⊢
  exact Padic.norm_eq_of_norm_sub_lt_right herr

end LocalFewnomial
