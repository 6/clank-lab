import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace Defant1243

/-- The contribution from splits with both sides nonempty. -/
def extra (B : Nat → Nat → Nat) (n h : Nat) : Nat :=
  ∑ ell ∈ Finset.range (n+1),
    if 2 ≤ ell ∧ ell < n ∧ ell ≤ h+1 then B (n-ell) (h+2-ell) else 0

/-- Counts at each exact reading height. A and B include the empty word. -/
structure Recurrences (A B : Nat → Nat → Nat) : Prop where
  zeroA : ∀ h, A 0 h = if h = 0 then 1 else 0
  zeroB : ∀ h, B 0 h = if h = 0 then 1 else 0
  groundA : ∀ n, A (n+1) 0 = 0
  groundB : ∀ n, B (n+1) 0 = 0
  stepA : ∀ n h, A (n+1) (h+1) = A n h + A n (h+2) + extra B n h
  stepB : ∀ n h, B (n+1) (h+1) = B n h + B n (h+2)

def expected : Nat → Nat
  | 0 => 1
  | k+1 => (2*k+1).choose (k+1)

def Extracts : Prop :=
  ∀ (A B : Nat → Nat → Nat), Recurrences A B → ∀ k, A (2*k+1) 1 = expected k

end Defant1243
