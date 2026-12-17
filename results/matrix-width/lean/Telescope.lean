import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic

open Finset

/-- Abel-summation identity for a general coefficient sequence. -/
theorem telescope_aux (x : ℕ → ℂ) (r : ℕ → ℕ) (m : ℕ) (hr0 : r (m + 1) = 0)
    (hmono : ∀ j, j < m + 1 → r (j + 1) ≤ r j) :
    -(x 0) * (r 0 : ℂ) + (∑ j ∈ range m, (x j - x (j + 1)) * (r (j + 1) : ℂ)) =
      -(∑ j ∈ range (m + 1), x j * ((r j - r (j + 1) : ℕ) : ℂ)) := by
  have hcast : ∑ j ∈ range (m + 1), x j * ((r j - r (j + 1) : ℕ) : ℂ) =
      ∑ j ∈ range (m + 1), (x j * (r j : ℂ) - x j * (r (j + 1) : ℂ)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (hmono j (mem_range.mp hj))]
    ring
  rw [hcast, sum_sub_distrib, sum_range_succ (fun j => x j * (r (j + 1) : ℂ)), hr0,
    sum_range_succ' (fun j => x j * (r j : ℂ))]
  simp only [sub_mul, sum_sub_distrib, Nat.cast_zero, mul_zero, add_zero]
  ring

/-- Scalar identity. -/
theorem telescope (ξ : List ℂ) (r : ℕ → ℕ) (hlen : 2 ≤ ξ.length) (hr : r ξ.length = 0)
    (hmono : ∀ j, j < ξ.length → r (j + 1) ≤ r j) :
    -(ξ.getD 0 0) * (r 0 : ℂ) +
        (∑ j : Fin (ξ.length - 1), (ξ.getD j.val 0 - ξ.getD (j.val + 1) 0) *
          (r (j.val + 1) : ℂ)) =
      -(∑ j ∈ Finset.range ξ.length, ξ.getD j 0 * ((r j - r (j + 1) : ℕ) : ℂ)) := by
  obtain ⟨m, hm⟩ : ∃ m, ξ.length = m + 1 := ⟨ξ.length - 1, by omega⟩
  rw [Fin.sum_univ_eq_sum_range
    (fun j => (ξ.getD j 0 - ξ.getD (j + 1) 0) * (r (j + 1) : ℂ)) (ξ.length - 1)]
  rw [hm] at hr hmono ⊢
  simpa using telescope_aux (fun j => ξ.getD j 0) r m hr hmono
