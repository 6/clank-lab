import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Tauto

/-!
Abstract parity repair for finite sets of odd axes O and integer slack F.
A cut pays one if it separates the two axes of a reserved square.
The gap bound charges two per remaining odd axis in A \\ B
when B \\ A has at least one odd axis. In the grid, fix such an axis y
and count just the two-element supports {x,y} in the gap identity.
-/

namespace GridParity

open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

def cut (i j : α) (A : Finset α) : ℤ :=
  if i ∈ A then (if j ∈ A then 0 else 1) else (if j ∈ A then 1 else 0)

structure Valid (O : Finset α) (F : Finset α → ℤ) : Prop where
  nonneg : ∀ A, 0 ≤ F A
  total : F univ = 0
  parity : ∀ A, F A % 2 = ((O ∩ A).card : ℤ) % 2
  gap : ∀ A B, (O ∩ (B \ A)).Nonempty →
    2 * ((O ∩ (A \ B)).card : ℤ) ≤ F A + F B - F (A ∪ B) - F (A ∩ B)

variable {O : Finset α} {F : Finset α → ℤ}

lemma choose_pair (h : Valid O F) (ne : O.Nonempty) :
    ∃ i ∈ O, ∃ j ∈ O, i ≠ j ∧ ∀ B, F B = 0 → (i ∈ B ↔ j ∈ B) := by
  classical
  let C := univ.filter (fun A => F A = 0 ∧ (O ∩ A).Nonempty)
  have hn : C.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, h.total, by simpa⟩⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image C (fun A => (O ∩ A).card) hn
  obtain ⟨hzero, hpos⟩ := (mem_filter.mp hA).2
  have htwo : 1 < (O ∩ A).card := by
    have := card_pos.mpr hpos
    have := h.parity A
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp htwo
  refine ⟨i, (mem_inter.mp hi).1, j, (mem_inter.mp hj).1, hij, ?_⟩
  intro B hB
  have sub : (O ∩ B).Nonempty → O ∩ A ⊆ O ∩ B := by
    intro hb
    by_cases hs : O ∩ B ⊆ O ∩ A
    · have he := eq_of_subset_of_card_le hs (hmin B (mem_filter.mpr ⟨mem_univ _, hB, hb⟩))
      exact he.ge
    obtain ⟨y, hy, hy'⟩ := not_subset.mp hs
    have hyO := (mem_inter.mp hy).1
    have hyBA : y ∈ B \ A :=
      mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun hya => hy' (mem_inter.mpr ⟨hyO, hya⟩)⟩
    have hg := h.gap A B ⟨y, mem_inter.mpr ⟨hyO, hyBA⟩⟩
    intro x hx
    obtain ⟨hxO, hxA⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨hxO, ?_⟩
    by_contra hxb
    have hcard : 0 < (O ∩ (A \ B)).card :=
      card_pos.mpr ⟨x, mem_inter.mpr ⟨hxO, mem_sdiff.mpr ⟨hxA, hxb⟩⟩⟩
    have := h.nonneg (A ∪ B)
    have := h.nonneg (A ∩ B)
    omega
  exact ⟨fun hiB => (mem_inter.mp (sub ⟨i, mem_inter.mpr ⟨(mem_inter.mp hi).1, hiB⟩⟩ hj)).2,
    fun hjB => (mem_inter.mp (sub ⟨j, mem_inter.mpr ⟨(mem_inter.mp hj).1, hjB⟩⟩ hi)).2⟩

omit [Fintype α] in
lemma erase_count {i : α} (hi : i ∈ O) (A : Finset α) :
    ((O.erase i ∩ A).card : ℤ) = ((O ∩ A).card : ℤ) - if i ∈ A then 1 else 0 := by
  rw [erase_inter]
  by_cases ha : i ∈ A
  · have hm := mem_inter.mpr ⟨hi, ha⟩
    rw [ite_eq_left ha, card_erase_of_mem hm]
    have := card_pos.mpr ⟨i, hm⟩
    omega
  · rw [ite_eq_right ha, erase_eq_of_notMem (by simp [ha]), sub_zero]

omit [Fintype α] in
lemma cut_gap (i j : α) (A B : Finset α) :
    cut i j A + cut i j B - cut i j (A ∪ B) - cut i j (A ∩ B) ≤
    2 * ((if i ∈ A \ B then (1 : ℤ) else 0) + (if j ∈ A \ B then 1 else 0)) := by
  by_cases a : i ∈ A <;> by_cases b : j ∈ A <;>
    by_cases c : i ∈ B <;> by_cases d : j ∈ B <;>
    simp [cut, a, b, c, d]

lemma reserve (h : Valid O F) {i j : α} (hi : i ∈ O) (hj : j ∈ O)
    (hne : i ≠ j) (ht : ∀ B, F B = 0 → (i ∈ B ↔ j ∈ B)) :
    Valid ((O.erase i).erase j) (fun A => F A - cut i j A) := by
  have hj' : j ∈ O.erase i := mem_erase.mpr ⟨hne.symm, hj⟩
  constructor
  · intro A
    have := h.nonneg A
    have ht' := ht A
    by_cases a : i ∈ A <;> by_cases b : j ∈ A <;> simp [cut, a, b] at ht' ⊢ <;> omega
  · simp [cut, h.total]
  · intro A
    rw [erase_count hj', erase_count hi]
    have := h.parity A
    by_cases a : i ∈ A <;> by_cases b : j ∈ A <;> simp [cut, a, b] <;> omega
  · rintro A B ⟨y, hy⟩
    obtain ⟨hyO, hyBA⟩ := mem_inter.mp hy
    have hg := h.gap A B ⟨y, mem_inter.mpr ⟨(mem_erase.mp (mem_erase.mp hyO).2).2, hyBA⟩⟩
    have := cut_gap i j A B
    rw [erase_count hj', erase_count hi]
    omega

/-- A complete sequence of disjoint reservations with nonnegative
slack throughout and no odd axis left over. -/
inductive Repairs : Finset α → (Finset α → ℤ) → Prop
  | done (F : Finset α → ℤ) (hn : ∀ A, 0 ≤ F A) : Repairs ∅ F
  | step {O : Finset α} {F : Finset α → ℤ} {i j : α} (hn : ∀ A, 0 ≤ F A)
      (hi : i ∈ O) (hj : j ∈ O) (hne : i ≠ j)
      (rest : Repairs ((O.erase i).erase j) (fun A => F A - cut i j A)) : Repairs O F

theorem repair {O : Finset α} {F : Finset α → ℤ} (h : Valid O F) : Repairs O F := by
  by_cases ne : O.Nonempty
  · obtain ⟨i, hi, j, hj, hij, ht⟩ := choose_pair h ne
    exact .step h.nonneg hi hj hij (repair (reserve h hi hj hij ht))
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact .done F h.nonneg
termination_by O.card
decreasing_by
  exact lt_of_le_of_lt (card_le_card (erase_subset _ _)) (card_erase_lt_of_mem hi)

#print axioms repair

end GridParity
