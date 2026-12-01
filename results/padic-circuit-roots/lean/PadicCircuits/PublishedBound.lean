import PadicCircuits.RootCount

/-! The odd-prime upper side of the local fewnomial conjecture at k = 2,
expressed as a supremum over systems as in Phillipson and Rojas. -/

namespace LocalFewnomial

/-- The supremum of the numbers of eligible roots over all systems with
exactly n+2 distinct exponents. Extended cardinality counts an infinite
root set as infinity. -/
noncomputable def circuitSupremum (p n : ℕ) [Fact p.Prime] : ENat :=
  ⨆ F : CircuitSystem p n, {x | F.eligible x}.encard

variable {p n : ℕ} [Fact p.Prime]

theorem circuitSupremum_le (hp : Odd p) (hn : 1 ≤ n) :
    circuitSupremum p n ≤ ((256 * (n + 1) * (1 + Nat.log p (2 * n + 2)) : ℕ) : ENat) := by
  apply iSup_le
  intro F
  obtain ⟨hfin, hcount⟩ := eligible_root_count hp hn F
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hcount

private theorem double_lt_three_pow (x : ℕ) : 2 * x < 3 ^ x := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [pow_succ]
    omega

private theorem dimension_bound (hn : 2 ≤ n) :
    256 * (n + 1) * (1 + Nat.log 3 (2 * n + 2)) ≤ (n + 1) ^ 7 := by
  by_cases htwo : n = 2
  · subst n
    decide
  have hlog : Nat.log 3 (2 * n + 2) < n + 1 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    simpa only [Nat.mul_add, Nat.mul_one] using double_lt_three_pow (n + 1)
  have hcoef : 256 ≤ (n + 1) ^ 5 :=
    le_trans (by decide : 256 ≤ (4 : ℕ) ^ 5) (Nat.pow_le_pow_left (by omega) 5)
  calc
    _ ≤ 256 * (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (n + 1) ^ 5 * (n + 1) * (n + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef)
    _ = (n + 1) ^ 7 := by ring

/-- Uniform choice C₂ = 7 in the original polynomial upper bound for odd
rational primes and k = 2. The original conjecture takes n ≥ 2. -/
theorem circuitSupremum_le_polynomial (hp : Odd p) (hn : 2 ≤ n) :
    circuitSupremum p n ≤ (((n + 1) ^ 7 : ℕ) : ENat) := by
  obtain ⟨q, hq⟩ := hp
  have hp₂ := (Fact.out : p.Prime).two_le
  have hp₃ : 3 ≤ p := by omega
  apply (circuitSupremum_le (p := p) ⟨q, hq⟩ (by omega : 1 ≤ n)).trans
  exact_mod_cast
    (Nat.mul_le_mul_left (256 * (n + 1))
      (Nat.add_le_add_left (Nat.log_anti_left (by decide : 1 < 3) hp₃) 1)).trans
      (dimension_bound hn)

end LocalFewnomial
