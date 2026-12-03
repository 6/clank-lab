import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

namespace QuarticSeed

/-- At every point on the first ray, the cubic projection has room for the
products and one additional column per old component. -/
theorem first_ray_cubic_room (n : ℕ) (hn : 8 ≤ n) :
    (n + 3) * (n + 1) ≤ (n + 2).choose 3 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction t with
  | zero => decide
  | succ t ih =>
    change (8 + t + 3 + 1) * (8 + t + 1 + 1) ≤ ((8 + t + 2) + 1).choose 3
    have hquadratic : 2 * (2 * (8 + t) + 5) ≤ (8 + t + 2) * (8 + t + 1) := by
      nlinarith
    have hstep : 2 * (8 + t) + 5 ≤ (8 + t + 2).choose 2 := by
      rw [Nat.choose_two_right, show 8 + t + 2 - 1 = 8 + t + 1 by omega]
      omega
    rw [Nat.choose_succ_succ' (8 + t + 2) 2]
    have previous := ih (by omega)
    nlinarith only [previous, hstep]

/-- The arithmetic step from the seed and the lift hypothesis to the first
ray, with the forced nullity exposed as a separate premise. -/
theorem first_ray_of_lift (nullity : ℕ → ℕ → ℕ)
    (seed : nullity 8 11 ≤ 1)
    (lift : ∀ n k, k * (n + 1) ≤ (n + 2).choose 3 →
      nullity (n + 1) (k + 1) ≤ nullity n k)
    (forced : ∀ n, 8 ≤ n → ((n + 3) - (n + 1)).choose 2 ≤ nullity n (n + 3))
    (n : ℕ) (hn : 8 ≤ n) : nullity n (n + 3) = 1 := by
  have upper : nullity n (n + 3) ≤ 1 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction t with
    | zero => exact seed
    | succ t ih =>
      change nullity ((8 + t) + 1) ((8 + t) + 3 + 1) ≤ 1
      exact (lift (8 + t) (8 + t + 3) (first_ray_cubic_room _ (by omega))).trans (ih (by omega))
  have lower := forced n hn
  rw [show n + 3 - (n + 1) = 2 by omega] at lower
  exact le_antisymm upper lower

end QuarticSeed
