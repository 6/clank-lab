import PadicCircuits.Checks
import PadicCircuits.DimTwoControl

/-! Positive nonsingular roots of a square Laurent system with exactly n+2
distinct exponents across all equations. Compare the expanded definitions
below with Theorem 1 of the paper. -/

namespace CircuitChallenge
open LocalFewnomial
open scoped BigOperators

variable {p n : ℕ} [Fact p.Prime]

example (x : ℚ_[p]) : PhaseOne x ↔
    x ≠ 0 ∧ ∃ (v : ℤ) (y : ℚ_[p]), ‖y‖ ≤ 1 ∧ x = (p : ℚ_[p]) ^ v * (1 + p * y) := Iff.rfl

example (F : CircuitSystem p n) (x : Fin n → ℚ_[p]) :
    F.eligible x ↔ (∀ j, PhaseOne (x j)) ∧
      (∀ i, ∑ k, F.coefficient i k * ∏ j, x j ^ F.exponent k j = 0) ∧
      (Matrix.det (fun i j ↦ ∑ k, F.coefficient i k * (F.exponent k j : ℚ_[p]) *
        ∏ l, x l ^ (F.exponent k l - if l = j then 1 else 0)) ≠ 0) := Iff.rfl

theorem bound (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n) :
    {x | F.eligible x}.Finite ∧
    {x | F.eligible x}.ncard ≤ 256 * (n + 1) * (1 + Nat.log p (2 * n + 2)) :=
  eligible_root_count hp hn F

example (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n) :
    {x | F.eligible x}.ncard ≤ 256 * (n + 1) * (1 + Nat.log 3 (2 * n + 2)) :=
  eligible_root_count_uniform hp hn F

example (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n) (hpn : n + 1 ≤ p) :
    {x | F.eligible x}.ncard ≤ 512 * (n + 1) := eligible_root_count_large_prime hp hn F hpn

theorem supremum (hp : Odd p) (hn : 2 ≤ n) :
    (⨆ F : CircuitSystem p n, {x | F.eligible x}.encard) ≤ (((n + 1) ^ 7 : ℕ) : ENat) :=
  circuitSupremum_le_polynomial hp hn

end CircuitChallenge

/-- info: 'CircuitChallenge.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CircuitChallenge.bound

/-- info: 'LocalFewnomial.uniformOddCircuitBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalFewnomial.uniformOddCircuitBound

/-- info: 'LocalFewnomial.eligible_root_count_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalFewnomial.eligible_root_count_uniform

/-- info: 'LocalFewnomial.eligible_root_count_large_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalFewnomial.eligible_root_count_large_prime

/-- info: 'LocalFewnomial.circuitSupremum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalFewnomial.circuitSupremum_le

/-- info: 'CircuitChallenge.supremum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CircuitChallenge.supremum
