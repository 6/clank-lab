import GridParity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The slack inequalities for the grid

Keep each two-edge unit separately. Equal supports can occur many times.
The residual demand is also a multiset, with the singleton credits removed.
-/

namespace GridParity

open Finset
variable {I : Type*} [DecidableEq I] [Fintype I]
variable (m : Multiset I) (u : Multiset (Finset I))

def oddAxes : Finset I := univ.filter fun i => m.count i % 2 = 1

def slack (A : Finset I) : ℤ :=
  ((m.filter (· ∈ A)).card : ℤ) - 2 * (u.filter (· ⊆ A)).card

@[simp] lemma mem_oddAxes (i : I) : i ∈ oddAxes m ↔ m.count i % 2 = 1 := by
  simp [oddAxes]

omit [Fintype I] in
@[simp] lemma slack_univ [Fintype I] :
    slack m u univ = (m.card : ℤ) - 2 * u.card := by
  simp [slack]

omit [Fintype I] [DecidableEq I] in
lemma count_filter_cons {X : Type*} (p : X → Prop) [DecidablePred p] (x : X) (l : Multiset X) :
    ((x ::ₘ l).filter p).card = (if p x then 1 else 0) + (l.filter p).card := by
  by_cases hx : p x <;> simp [hx, add_comm]

lemma filter_parity (A : Finset I) :
    (m.filter (· ∈ A)).card % 2 = (oddAxes m ∩ A).card % 2 := by
  induction m using Multiset.induction_on with
  | empty => simp [oddAxes]
  | @cons i m ih =>
    have key : oddAxes (i ::ₘ m) =
        if i ∈ oddAxes m then (oddAxes m).erase i else insert i (oddAxes m) := by
      ext x
      by_cases hx : x = i
      · subst x
        by_cases h : i ∈ oddAxes m
        · rw [ite_eq_left h]
          simp only [mem_oddAxes, Multiset.count_cons_self, mem_erase, ne_eq] at h ⊢
          simp only [not_true_eq_false, false_and, iff_false]
          omega
        · rw [ite_eq_right h]
          simp only [mem_oddAxes, Multiset.count_cons_self, mem_insert, true_or, iff_true] at h ⊢
          omega
      · split <;> simp [hx]
    rw [key, count_filter_cons]
    by_cases h : i ∈ oddAxes m
    · rw [ite_eq_left h, erase_inter]
      by_cases hi : i ∈ A
      · have hm := mem_inter.mpr ⟨h, hi⟩
        rw [ite_eq_left hi, card_erase_of_mem hm]
        have := card_pos.mpr ⟨i, hm⟩
        omega
      · simp [hi, ih]
    · rw [ite_eq_right h]
      by_cases hi : i ∈ A
      · have he : insert i (oddAxes m) ∩ A = insert i (oddAxes m ∩ A) := by
          ext x
          by_cases he : x = i <;> simp [he, hi]
        rw [he, ite_eq_left hi, card_insert_of_notMem (by simp [h])]
        omega
      · have he : insert i (oddAxes m) ∩ A = oddAxes m ∩ A := by
          ext x
          by_cases he : x = i <;> simp [he, hi]
        rw [he, ite_eq_right hi, zero_add, ih]

omit [Fintype I] in
lemma slack_gap (A B : Finset I) :
    slack m u A + slack m u B - slack m u (A ∪ B) - slack m u (A ∩ B) =
      2 * ((u.filter fun s => s ⊆ A ∪ B ∧ ¬s ⊆ A ∧ ¬s ⊆ B).card : ℤ) := by
  unfold slack
  have hm : (m.filter (· ∈ A)).card + (m.filter (· ∈ B)).card =
      (m.filter (· ∈ A ∪ B)).card + (m.filter (· ∈ A ∩ B)).card := by
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons i m ih =>
      have hu : i ∈ A ∪ B ↔ i ∈ A ∨ i ∈ B := mem_union
      have hi : i ∈ A ∩ B ↔ i ∈ A ∧ i ∈ B := mem_inter
      simp only [count_filter_cons]
      split_ifs <;> first | omega | tauto
  induction u using Multiset.induction_on with
  | empty => simp only [Multiset.filter_zero, Multiset.card_zero]; omega
  | @cons s u ih =>
    have h₁ : s ⊆ A → s ⊆ A ∪ B := fun h => h.trans subset_union_left
    have h₂ : s ⊆ B → s ⊆ A ∪ B := fun h => h.trans subset_union_right
    have h₃ : s ⊆ A ∩ B ↔ s ⊆ A ∧ s ⊆ B := subset_inter_iff
    simp only [count_filter_cons]
    split_ifs <;> first | omega | tauto

theorem valid_slack (hn : ∀ A, 0 ≤ slack m u A) (ht : m.card = 2 * u.card)
    (hs : ∀ i j, i ≠ j → ({i,j} : Finset I) ∈ u) :
    Valid (oddAxes m) (slack m u) := by
  refine ⟨hn, by rw [slack_univ]; omega, ?_, ?_⟩
  · intro A
    have := filter_parity m A
    unfold slack
    omega
  · rintro A B ⟨y, hy⟩
    rw [slack_gap]
    obtain ⟨hyB, hyA⟩ := mem_sdiff.mp (mem_inter.mp hy).2
    let v := u.filter fun s => s ⊆ A ∪ B ∧ ¬s ⊆ A ∧ ¬s ⊆ B
    have hcard : (oddAxes m ∩ (A \ B)).card ≤ v.toFinset.card := by
      apply card_le_card_of_injOn (fun x => ({x,y} : Finset I))
      · intro x hx
        obtain ⟨hxA, hxB⟩ := mem_sdiff.mp (mem_inter.mp hx).2
        have hxy : x ≠ y := fun h => hxB (h ▸ hyB)
        simp [v, hs x y hxy, insert_subset_iff, hxA, hxB, hyA, hyB]
      · intro x hx z _ he
        have hxA := (mem_sdiff.mp (mem_inter.mp hx).2).1
        have hxz : x ∈ ({z,y} : Finset I) := by
          change ({x,y} : Finset I) = {z,y} at he
          rw [← he]
          simp
        exact (mem_insert.mp hxz).resolve_right (fun h => hyA (mem_singleton.mp h ▸ hxA))
    have := hcard.trans (Multiset.toFinset_card_le v)
    dsimp [v] at this
    omega

#print axioms valid_slack
end GridParity
