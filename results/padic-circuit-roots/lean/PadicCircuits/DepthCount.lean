import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite counts of integral parameter depths on a circuit annulus. -/

namespace LocalFewnomial

/-- A nonhorizontal affine function which vanishes at a point and is
nonnegative on the whole finite set supports it at an endpoint. -/
theorem integer_support_contact_card (s : Finset ℤ)
    (h : ∀ t ∈ s, ∃ a b : ℤ, a ≠ 0 ∧ a * t + b = 0 ∧
      ∀ x ∈ s, 0 ≤ a * x + b) : s.card ≤ 2 := by
  by_cases hs : s.Nonempty
  · have hsub : s ⊆ {s.min' hs, s.max' hs} := by
      intro t ht
      obtain ⟨a, b, ha, ht0, hpos⟩ := h t ht
      rcases lt_or_gt_of_ne ha with hneg | hgt
      · have hb := hpos (s.max' hs) (s.max'_mem hs)
        have he := s.le_max' t ht
        have heq : t = s.max' hs := by
          apply le_antisymm he
          by_contra! hlt
          have := mul_lt_mul_of_neg_left hlt hneg
          linarith
        simp [heq]
      · have hb := hpos (s.min' hs) (s.min'_mem hs)
        have he := s.min'_le t ht
        have heq : t = s.min' hs := by
          apply le_antisymm _ he
          by_contra! hlt
          have := mul_lt_mul_of_pos_left hlt hgt
          linarith
        simp [heq]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- At a corner of a lower envelope one supporting line differs in slope
from the reference line. There are at most two such depths per integer
gap between the envelope and the reference line. -/
theorem affine_corner_depth_card (s : Finset ℤ) (h : ℤ → ℤ) (q c : ℤ) (L : ℕ)
    (hband : ∀ t ∈ s, 0 ≤ q * t + c - h t ∧ q * t + c - h t ≤ (L : ℤ))
    (hsupport : ∀ t ∈ s, ∃ a b : ℤ, a ≠ q ∧ a * t + b = h t ∧
      ∀ x ∈ s, h x ≤ a * x + b) : s.card ≤ 2 * (L + 1) := by
  let gap (x : ℤ) := q * x + c - h x
  let heights := Finset.Icc (0 : ℤ) (L : ℤ)
  have hmap : (s : Set ℤ).MapsTo gap heights :=
    fun t ht => Finset.mem_Icc.mpr (hband t ht)
  have hf (d : ℤ) : (s.filter fun x => gap x = d).card ≤ 2 := by
    apply integer_support_contact_card
    intro t ht
    obtain ⟨hts, hd⟩ := Finset.mem_filter.mp ht
    obtain ⟨a, b, haq, hab, hmaj⟩ := hsupport t hts
    refine ⟨a - q, b - c + d, sub_ne_zero.mpr haq, ?_, ?_⟩
    · dsimp [gap] at hd
      rw [sub_mul]
      linarith
    · intro x hx
      obtain ⟨hxs, hxd⟩ := Finset.mem_filter.mp hx
      specialize hmaj x hxs
      dsimp [gap] at hxd
      rw [sub_mul]
      linarith
  calc
    s.card = ∑ d ∈ heights, (s.filter fun x => gap x = d).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _d ∈ heights, 2 := Finset.sum_le_sum fun d _ => hf d
    _ = 2 * (L + 1) := by simp [heights, Nat.mul_comm]

/-- A root depth either ties the constant term, or has two minimizing
nonconstant terms. In the latter case one slope differs from `q`. -/
theorem occupied_segment_depth_card (s : Finset ℤ) (h : ℤ → ℤ) (q c η : ℤ) (L : ℕ)
    (hband : ∀ t ∈ s, 0 ≤ q * t + c - h t ∧ q * t + c - h t ≤ (L : ℤ))
    (hline : ∀ t ∈ s, ∃ a b : ℤ, a ≠ 0 ∧ a * t + b = h t ∧
      ∀ x ∈ s, h x ≤ a * x + b)
    (hcorner : ∀ t ∈ s, h t ≠ η → ∃ a b : ℤ, a ≠ q ∧ a * t + b = h t ∧
      ∀ x ∈ s, h x ≤ a * x + b) : s.card ≤ 2 * (L + 1) + 2 := by
  let ties := s.filter fun x => h x = η
  let rest := s.filter fun x => h x ≠ η
  have ht : ties.card ≤ 2 := by
    apply integer_support_contact_card
    intro t ht
    obtain ⟨hts, hη⟩ := Finset.mem_filter.mp ht
    obtain ⟨a, b, ha, hab, hmaj⟩ := hline t hts
    refine ⟨a, b - η, ha, by omega, ?_⟩
    intro x hx
    obtain ⟨hxs, hxη⟩ := Finset.mem_filter.mp hx
    specialize hmaj x hxs
    omega
  have hr : rest.card ≤ 2 * (L + 1) := by
    apply affine_corner_depth_card rest h q c L
    · exact fun t ht => hband t (Finset.mem_filter.mp ht).1
    · intro t ht
      obtain ⟨hts, hη⟩ := Finset.mem_filter.mp ht
      obtain ⟨a, b, ha, hab, hmaj⟩ := hcorner t hts hη
      exact ⟨a, b, ha, hab, fun x hx => hmaj x (Finset.mem_filter.mp hx).1⟩
  have he : ties.card + rest.card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s) (fun x => h x = η)
  omega

end LocalFewnomial
