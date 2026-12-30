/-
Copyright (c) 2026. Released under the Apache 2.0 license.

A lemma on three intervals of natural numbers.
-/
import Mathlib.Tactic

namespace DiskGraphs

/-- `z` lies between `a` and `b`, in either order. -/
def Itv (a b z : ℕ) : Prop := (a < z ∧ z < b) ∨ (b < z ∧ z < a)

theorem Itv.of_lt {a b : ℕ} (h : a < b) (z : ℕ) : Itv a b z ↔ a < z ∧ z < b := by
  unfold Itv; omega

theorem Itv.of_gt {a b : ℕ} (h : b < a) (z : ℕ) : Itv a b z ↔ b < z ∧ z < a := by
  unfold Itv; omega

/-- Three intervals with unlinked ends: if `(p, q)` separates `z` from `(r, s)` and not from
`(t, u)`, then `(r, s)` does not separate `z` from `(t, u)`. -/
theorem three_itv (p q r s t u z : ℕ) (h1 : p ≠ q) (h2 : r ≠ s) (h3 : t ≠ u)
    (n2 : t ≠ r ∧ t ≠ s ∧ u ≠ r ∧ u ≠ s)
    (n3 : p = t ∧ q = u ∨ (p ≠ t ∧ p ≠ u ∧ q ≠ t ∧ q ≠ u) ∧
      (Itv p q t ↔ Itv p q u) ∧ (Itv p q z ↔ Itv p q t))
    (a1 : Itv p q r ↔ Itv p q s) (a2 : Itv r s p ↔ Itv r s q) (a3 : Itv r s t ↔ Itv r s u)
    (a5 : ¬ (Itv p q z ↔ Itv p q r)) :
    Itv r s z ↔ Itv r s t := by
  rcases n3 with ⟨rfl, rfl⟩ | ⟨-, n4, n5⟩ <;> rcases Nat.lt_or_gt_of_ne h1 with h1 | h1 <;>
    rcases Nat.lt_or_gt_of_ne h2 with h2 | h2 <;>
    simp only [Itv.of_lt h1, Itv.of_gt h1, Itv.of_lt h2, Itv.of_gt h2] at * <;>
    omega

end DiskGraphs
