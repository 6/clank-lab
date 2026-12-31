import Triples

/-! Distinct offsets and sites. -/
namespace Graham
open Finset Complex

/-- The diagonal contribution in the product of two
averages over lists without repetition. -/
theorem diagonal_mass {X : Type} [DecidableEq X] (s t : Finset X)
    (hs : s.Nonempty) (ht : t.Nonempty) {a : ℝ} (ha : 0 ≤ a) :
    (∑ x ∈ s, ∑ y ∈ t, if x = y then a else 0) / (s.card * (t.card:ℝ)) ≤
      a / max (s.card:ℝ) t.card := by
  have sp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have tp : 0 < (t.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  have count : (∑ x ∈ s, ∑ y ∈ t, if x = y then a else 0) =
      ((s ∩ t).card:ℝ)*a := by
    simp
  rw [count,div_le_div_iff₀ (mul_pos sp tp) (lt_max_of_lt_left sp)]
  rcases le_total (s.card:ℝ) t.card with h|h
  · rw [max_eq_right h,mul_comm a, mul_right_comm]
    gcongr
    exact inter_subset_left
  · rw [max_eq_left h,mul_comm a,mul_right_comm,mul_comm (s.card:ℝ)]
    gcongr
    exact inter_subset_right

/-- Both choices of row direction are covered by
swapping the two integer coordinates. Includes rows on either side. -/
theorem distinct_sites (x t : ℂ) (ht : ‖t‖ = 1) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (fun ij : ℤ × ℤ =>
      x + ((ij.1:ℂ) + (ij.2:ℂ) * I * h) * t) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have nt : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; norm_num)
  have v := mul_right_cancel₀ nt (add_left_cancel eq)
  apply Prod.ext
  · simpa using congrArg Complex.re v
  · simpa [hh] using congrArg Complex.im v

#print axioms diagonal_mass
#print axioms distinct_sites
end Graham
