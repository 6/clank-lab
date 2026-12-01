import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! The power norm identity and torsion-freeness for odd-prime principal units. -/

namespace LocalFewnomial

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

private theorem norm_natCast_le_one (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
  simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p := p) (m : ℤ)

private theorem norm_sum_range_lt {f : ℕ → ℚ_[p]} {r : ℝ} (hr : 0 < r)
    (m : ℕ) (h : ∀ k < m, ‖f k‖ < r) : ‖∑ k ∈ Finset.range m, f k‖ < r := by
  induction m with
  | zero => simpa using hr
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (Padic.nonarchimedean _ _).trans_lt
      (max_lt (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h m (Nat.lt_succ_self m)))

/-- If every higher binomial term is smaller than the linear term, its norm determines the sum. -/
private theorem norm_add_one_pow_sub_one_of_terms_lt {z : ℚ_[p]} {n : ℕ}
    (hn : 0 < n) (hr : 0 < ‖(n : ℚ_[p])‖ * ‖z‖)
    (h : ∀ k, 2 ≤ k → k ≤ n → ‖z‖ ^ k * ‖(n.choose k : ℚ_[p])‖ < ‖(n : ℚ_[p])‖ * ‖z‖) :
    ‖(z + 1) ^ n - 1‖ = ‖(n : ℚ_[p])‖ * ‖z‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hbin : (z + 1) ^ (m + 1) - 1 =
      (∑ k ∈ Finset.range m, z ^ (k + 2) * ((m + 1).choose (k + 2) : ℚ_[p])) +
        z * ((m + 1 : ℕ) : ℚ_[p]) := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
  have htail : ‖∑ k ∈ Finset.range m, z ^ (k + 2) * ((m + 1).choose (k + 2) : ℚ_[p])‖ <
      ‖z * ((m + 1 : ℕ) : ℚ_[p])‖ := by
    rw [norm_mul, mul_comm ‖z‖]
    apply norm_sum_range_lt hr
    intro k hk
    rw [norm_mul, norm_pow]
    exact h (k + 2) (by omega) (by omega)
  rw [hbin, Padic.add_eq_max_of_ne htail.ne, max_eq_right htail.le, norm_mul, mul_comm]

private theorem norm_add_one_pow_sub_one_of_not_dvd {z : ℚ_[p]} (hz : ‖z‖ < 1)
    {n : ℕ} (hn : 0 < n) (hnd : ¬ p ∣ n) :
    ‖(z + 1) ^ n - 1‖ = ‖(n : ℚ_[p])‖ * ‖z‖ := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hzpos := norm_pos_iff.mpr hz0
  have hn1 : ‖(n : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnd)
  apply norm_add_one_pow_sub_one_of_terms_lt hn (by simpa only [hn1, one_mul] using hzpos)
  intro k hk _
  rw [hn1, one_mul]
  calc
    _ ≤ ‖z‖ ^ k * 1 :=
      mul_le_mul_of_nonneg_left (norm_natCast_le_one _) (pow_nonneg hzpos.le _)
    _ ≤ ‖z‖ ^ 2 := by
      rw [mul_one]
      exact pow_le_pow_of_le_one hzpos.le hz.le hk
    _ < ‖z‖ := by
      rw [sq]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hz hzpos

private theorem norm_add_one_pow_prime_sub_one (hp : 2 < p) {z : ℚ_[p]}
    (hz : ‖z‖ ≤ ‖(p : ℚ_[p])‖) :
    ‖(z + 1) ^ p - 1‖ = ‖(p : ℚ_[p])‖ * ‖z‖ := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hzpos := norm_pos_iff.mpr hz0
  have hppos := hzpos.trans_le hz
  have hzlt := hz.trans_lt (Padic.norm_p_lt_one (p := p))
  have hzsq : ‖z‖ ^ 2 < ‖z‖ := by
    rw [sq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hzlt hzpos
  apply norm_add_one_pow_sub_one_of_terms_lt (by omega) (mul_pos hppos hzpos)
  intro k hk hkp
  rcases hkp.eq_or_lt with heq | hkp
  · subst k
    rw [Nat.choose_self, Nat.cast_one, norm_one, mul_one]
    calc
      _ ≤ ‖z‖ ^ 3 := pow_le_pow_of_le_one hzpos.le hzlt.le (by omega)
      _ = ‖z‖ ^ 2 * ‖z‖ := pow_succ _ _
      _ < ‖(p : ℚ_[p])‖ * ‖z‖ := mul_lt_mul_of_pos_right (hzsq.trans_le hz) hzpos
  · obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_self (by omega : k ≠ 0) hkp
    rw [hc, Nat.cast_mul, norm_mul]
    calc
      _ ≤ ‖z‖ ^ k * (‖(p : ℚ_[p])‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_natCast_le_one c) hppos.le) (pow_nonneg hzpos.le _)
      _ = ‖(p : ℚ_[p])‖ * ‖z‖ ^ k := by rw [mul_one, mul_comm]
      _ < _ := mul_lt_mul_of_pos_left
        ((pow_le_pow_of_le_one hzpos.le hzlt.le hk).trans_lt hzsq) hppos

/-- The exact change in distance from one under a natural power of a principal unit. -/
theorem norm_pow_sub_one_of_principal_unit (hp : 2 < p) {x : ℚ_[p]}
    (hx : ‖x - 1‖ ≤ ‖(p : ℚ_[p])‖) (n : ℕ) :
    ‖x ^ n - 1‖ = ‖(n : ℚ_[p])‖ * ‖x - 1‖ := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hmpos : 0 < m := by
        apply Nat.pos_of_ne_zero
        intro hm
        exact hn (by simp [hm])
      have hmlt : m < p * m := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) hmpos
      have hpow : ‖x ^ p - 1‖ = ‖(p : ℚ_[p])‖ * ‖x - 1‖ := by
        simpa only [sub_add_cancel] using norm_add_one_pow_prime_sub_one hp hx
      have hxpow : ‖x ^ p - 1‖ ≤ ‖(p : ℚ_[p])‖ := by
        rw [hpow]
        exact mul_le_of_le_one_right (norm_nonneg _) (hx.trans (Padic.norm_p_lt_one (p := p)).le)
      rw [pow_mul, ih m hmlt hxpow, hpow, Nat.cast_mul, norm_mul, ← mul_assoc,
        mul_comm ‖(m : ℚ_[p])‖]
    · simpa only [sub_add_cancel] using
        norm_add_one_pow_sub_one_of_not_dvd (hx.trans_lt (Padic.norm_p_lt_one (p := p)))
          (Nat.pos_of_ne_zero hn) hd

/-- A principal unit over an odd prime has no nontrivial natural-power torsion. -/
theorem principal_unit_eq_one_of_pow_eq_one (hp : 2 < p) {x : ℚ_[p]}
    (hx : ‖x - 1‖ ≤ ‖(p : ℚ_[p])‖) {n : ℕ} (hn : 0 < n) (hpow : x ^ n = 1) : x = 1 := by
  have hnorm := norm_pow_sub_one_of_principal_unit hp hx n
  rw [hpow, sub_self, norm_zero, eq_comm, mul_eq_zero] at hnorm
  rcases hnorm with h | h
  · exact False.elim ((Nat.cast_ne_zero.mpr hn.ne' : (n : ℚ_[p]) ≠ 0) (norm_eq_zero.mp h))
  · exact sub_eq_zero.mp (norm_eq_zero.mp h)

/-- Extract the uniformizer power before applying principal-unit torsion-freeness. -/
theorem phase_one_eq_one_of_pow_eq_one (hp : 2 < p) {x t : ℚ_[p]} {e : ℤ}
    (ht : ‖t‖ ≤ 1) (hx : x = (p : ℚ_[p]) ^ e * (1 + p * t))
    {n : ℕ} (hn : 0 < n) (hpow : x ^ n = 1) : x = 1 := by
  have hpt : ‖(p : ℚ_[p]) * t‖ ≤ ‖(p : ℚ_[p])‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ht
  have hptlt := hpt.trans_lt (Padic.norm_p_lt_one (p := p))
  have hu : ‖1 + (p : ℚ_[p]) * t‖ = 1 := by
    have hne : ‖(1 : ℚ_[p])‖ ≠ ‖(p : ℚ_[p]) * t‖ := by
      rw [norm_one]
      exact hptlt.ne'
    rw [Padic.add_eq_max_of_ne hne, norm_one, max_eq_left hptlt.le]
  have hnx : ‖x‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
  have hnx1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn.ne').mp hnx
  rw [hx, norm_mul, hu, mul_one, Padic.norm_p_zpow] at hnx1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have he : e = 0 := by
    have h := (zpow_eq_one_iff_right₀ (zero_le_one.trans hp1.le) hp1.ne').mp hnx1
    omega
  rw [hx, he, zpow_zero, one_mul] at hpow ⊢
  apply principal_unit_eq_one_of_pow_eq_one hp _ hn hpow
  simpa only [add_comm (1 : ℚ_[p]), add_sub_cancel_right] using hpt

end LocalFewnomial
