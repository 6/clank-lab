import PadicCircuits.Checks
import PadicCircuits.DimTwoControl
import PadicCircuits.WindowRootCount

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

/-- `chainCount p L 1` counts the terms of `1, 1 + p, 1 + p + p ^ (1 + p), …`
(each term `a` followed by `a + p ^ a`) that are at most `L`. -/
example (p L a : ℕ) : Window.chainCount p L a =
    if L < a then 0 else 1 + Window.chainCount p L (a + max (p ^ a) 1) := by
  rw [Window.chainCount, dite_eq_ite]

/-- `tower p k` is `p ^ p ^ ⋯ ^ p` with `k` copies of `p`, and `tower p 0 = 1`. -/
example (p k : ℕ) : Window.tower p (k + 1) = p ^ Window.tower p k := rfl

/-- Theorem 1 of the paper. -/
theorem bound_window (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n) :
    {x | F.eligible x}.Finite ∧
    {x | F.eligible x}.ncard ≤
      256 * (n + 1) * (1 + Window.chainCount p (Nat.log p (2 * n + 2)) 1) :=
  eligible_root_count_window hp hn F

example (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n) (hpn : n + 1 ≤ p) :
    {x | F.eligible x}.ncard ≤ 512 * (n + 1) :=
  eligible_root_count_window_large_prime hp hn F hpn

example (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n) (hsize : 2 * n + 2 < 3 ^ 85) :
    {x | F.eligible x}.ncard ≤ 768 * (n + 1) :=
  eligible_root_count_window_three_uniform hp hn F hsize

example (hp : Odd p) (hn : 1 ≤ n) (F : CircuitSystem p n) (k : ℕ)
    (hk : Nat.log p (2 * n + 2) < Window.tower p k) :
    {x | F.eligible x}.ncard ≤ 256 * (n + 1) * (1 + k) :=
  eligible_root_count_window_tower hp hn F k hk

/-- The bound with the window constant is never above the logarithmic bound below. -/
example (p n : ℕ) :
    256 * (n + 1) * (1 + Window.chainCount p (Nat.log p (2 * n + 2)) 1) ≤
      256 * (n + 1) * (1 + Nat.log p (2 * n + 2)) :=
  window_bound_le_published p n

/-- The logarithmic form of the bound. -/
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

/-- info: 'CircuitChallenge.bound_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CircuitChallenge.bound_window

/-- info: 'LocalFewnomial.eligible_root_count_window_large_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalFewnomial.eligible_root_count_window_large_prime

/-- info: 'LocalFewnomial.eligible_root_count_window_three_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalFewnomial.eligible_root_count_window_three_uniform

/-- info: 'LocalFewnomial.eligible_root_count_window_tower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalFewnomial.eligible_root_count_window_tower

/-- info: 'LocalFewnomial.window_bound_le_published' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LocalFewnomial.window_bound_le_published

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
