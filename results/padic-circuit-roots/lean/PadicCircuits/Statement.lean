import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! The exact uniform circuit bound over the rational p-adic field. -/

namespace LocalFewnomial

open scoped BigOperators

variable {p n : ℕ} [Fact p.Prime]

/-- Nonzero elements with leading digit one in the standard uniformizer. -/
def PhaseOne (x : ℚ_[p]) : Prop :=
  x ≠ 0 ∧ ∃ (e : ℤ) (t : ℚ_[p]), ‖t‖ ≤ 1 ∧ x = (p : ℚ_[p]) ^ e * (1 + p * t)

/-- The union of the row supports has exactly n+2 distinct exponents. -/
structure CircuitSystem (p n : ℕ) [Fact p.Prime] where
  exponent : Fin (n + 2) → Fin n → ℤ
  coefficient : Fin n → Fin (n + 2) → ℚ_[p]
  distinct : Function.Injective exponent
  used : ∀ k, ∃ i, coefficient i k ≠ 0

noncomputable def monomial (a : Fin n → ℤ) (x : Fin n → ℚ_[p]) : ℚ_[p] :=
  ∏ j, x j ^ a j

noncomputable def CircuitSystem.value (F : CircuitSystem p n) (x : Fin n → ℚ_[p]) (i : Fin n) : ℚ_[p] :=
  ∑ k, F.coefficient i k * monomial (F.exponent k) x

/-- Differentiate each Laurent monomial in the indicated coordinate.
At a torus point all integer powers, including negative ones, have their ordinary meaning. -/
noncomputable def CircuitSystem.jacobian (F : CircuitSystem p n) (x : Fin n → ℚ_[p]) :
    Matrix (Fin n) (Fin n) ℚ_[p] :=
  fun i j ↦ ∑ k, F.coefficient i k * (F.exponent k j : ℚ_[p]) *
    monomial (fun l ↦ F.exponent k l - if l = j then 1 else 0) x

def CircuitSystem.eligible (F : CircuitSystem p n) (x : Fin n → ℚ_[p]) : Prop :=
  (∀ j, PhaseOne (x j)) ∧ (∀ i, F.value x i = 0) ∧ (F.jacobian x).det ≠ 0

/-- Bounding every finite subset simultaneously includes finiteness of the full set. -/
def UniformOddCircuitBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : Odd p) (n : ℕ) (_ : 1 ≤ n)
    (F : CircuitSystem p n) (roots : Finset (Fin n → ℚ_[p])),
    (∀ x ∈ roots, F.eligible x) →
    roots.card ≤ 256 * (n + 1) * (1 + Nat.log p (2 * n + 2))

end LocalFewnomial
