import Tau.Statement

namespace TauNewton
namespace Envelope

variable {n : ℕ}

private theorem before_right_of_left_lt {i j : Fin n} (h : i < j) :
    i.succ ≤ j.castSucc := by
  change i.val + 1 ≤ j.val
  exact h

theorem card_changes {α : Type*} [DecidableEq α] (M : Finset α)
    (winner : Fin (n + 1) → Option α)
    (hmem : ∀ i a, winner i = some a → a ∈ M)
    (hchange : ∀ i : Fin n, winner i.castSucc ≠ winner i.succ →
      (winner i.succ ≠ none ∧ ∀ k ≤ i.castSucc, winner k ≠ winner i.succ) ∨
      (winner i.castSucc ≠ none ∧ ∀ k ≥ i.succ, winner k ≠ winner i.castSucc)) :
    (Finset.univ.filter fun i : Fin n => winner i.castSucc ≠ winner i.succ).card ≤ 2 * M.card := by
  classical
  let C := Finset.univ.filter fun i : Fin n => winner i.castSucc ≠ winner i.succ
  let Fresh := fun i : Fin n => winner i.succ ≠ none ∧ ∀ k ≤ i.castSucc, winner k ≠ winner i.succ
  let A := C.filter Fresh
  let B := C.filter fun i => ¬ Fresh i
  let L := M.image some
  have hL (i : Fin (n + 1)) (hi : winner i ≠ none) : winner i ∈ L := by
    cases he : winner i with
    | none => exact (hi he).elim
    | some a => exact Finset.mem_image.mpr ⟨a, hmem i a he, rfl⟩
  have hA : A.card ≤ L.card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin n => winner i.succ)
    · intro i hi
      exact hL _ (Finset.mem_filter.mp hi).2.1
    · intro i hi j hj he
      rcases lt_trichotomy i j with h | h | h
      · exact ((Finset.mem_filter.mp hj).2.2 _ (before_right_of_left_lt h) he).elim
      · exact h
      · exact ((Finset.mem_filter.mp hi).2.2 _ (before_right_of_left_lt h) he.symm).elim
  have hBprop (i : Fin n) (hi : i ∈ B) :
      winner i.castSucc ≠ none ∧ ∀ k ≥ i.succ, winner k ≠ winner i.castSucc := by
    obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hi
    exact (hchange i (Finset.mem_filter.mp hi).2).resolve_left hn
  have hB : B.card ≤ L.card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin n => winner i.castSucc)
    · intro i hi
      exact hL _ (hBprop i hi).1
    · intro i hi j hj he
      rcases lt_trichotomy i j with h | h | h
      · exact ((hBprop i hi).2 _ (before_right_of_left_lt h) he.symm).elim
      · exact h
      · exact ((hBprop j hj).2 _ (before_right_of_left_lt h) he).elim
  have hC : C.card ≤ A.card + B.card := by
    apply le_trans (Finset.card_le_card _) (Finset.card_union_le A B)
    intro i hi
    by_cases h : Fresh i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)
  have he : L.card = M.card := Finset.card_image_of_injective _ (Option.some_injective α)
  change C.card ≤ _
  omega

theorem card_bit_changes {ι : Type*} [Fintype ι] (bits : Fin (n + 1) → ι → Bool)
    (honestly : ∀ (i j : Fin n) (a : ι), i < j →
      bits i.castSucc a ≠ bits i.succ a → bits j.castSucc a = bits j.succ a) :
    (Finset.univ.filter fun i : Fin n => bits i.castSucc ≠ bits i.succ).card ≤ Fintype.card ι := by
  classical
  let C := Finset.univ.filter fun i : Fin n => bits i.castSucc ≠ bits i.succ
  have h (i : C) : ∃ a, bits i.val.castSucc a ≠ bits i.val.succ a := by
    by_contra! hn
    exact (Finset.mem_filter.mp i.property).2 (funext hn)
  have hinj : Function.Injective (fun i : C => (h i).choose) := by
    intro i j he
    change (h i).choose = (h j).choose at he
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact ((h j).choose_spec (by rw [← he]; exact honestly _ _ _ hlt (h i).choose_spec)).elim
    · exact heq
    · exact ((h i).choose_spec (by rw [he]; exact honestly _ _ _ hgt (h j).choose_spec)).elim
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj

theorem card_edges_of_no_consecutive_gap (barrier : Finset (Fin n))
    (h : ∀ (i j : Fin n), i.val + 1 = j.val → i ∈ barrier ∨ j ∈ barrier) :
    n + 1 ≤ 2 * barrier.card + 2 := by
  classical
  let gap := Finset.univ \ barrier
  have hprev (i : gap) (hi : i.val.val ≠ 0) :
      ∃ j : barrier, j.val.val + 1 = i.val.val := by
    let j : Fin n := ⟨i.val.val - 1, by have := i.val.isLt; omega⟩
    have hj : j.val + 1 = i.val.val := by simp [j]; omega
    exact ⟨⟨j, (h j i.val hj).resolve_right (Finset.mem_sdiff.mp i.property).2⟩, hj⟩
  let dest (i : gap) : Option barrier :=
    if hi : i.val.val = 0 then none else some (hprev i hi).choose
  have hinj : Function.Injective dest := by
    intro i j he
    apply Subtype.ext
    apply Fin.ext
    by_cases hi : i.val.val = 0 <;> by_cases hj : j.val.val = 0
    · exact hi.trans hj.symm
    · simp [dest, hi, hj] at he
    · simp [dest, hi, hj] at he
    · have hi' := (hprev i hi).choose_spec
      have hj' := (hprev j hj).choose_spec
      simp only [dest, dite_eq_right hi, dite_eq_right hj, Option.some.injEq] at he
      rw [he] at hi'
      omega
  have hgap : gap.card ≤ barrier.card + 1 := by
    simpa using Fintype.card_le_of_injective dest hinj
  have htotal : gap.card + barrier.card = n := by
    simp only [gap, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_add_cancel (by simpa using Finset.card_le_univ barrier)
  omega

end Envelope
end TauNewton
