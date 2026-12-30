import SeedProof
namespace LV
variable {n : Nat} (A : Board n)

/-- Relations between set operations used to identify the four swaps
and to sort GP tests containing the flipped basis. -/
structure Laws : Prop where
  ext : ∀ s t, (∀ x, A.has s x ↔ A.has t x) → s = t
  put : ∀ s x y, A.has (A.ins s x) y ↔ A.has s y ∨ x = y
  cut : ∀ s x y, A.has (A.del s x) y ↔ A.has s y ∧ x ≠ y
  linear : ∀ x y, x ≠ y → A.lt x y ∨ A.lt y x
  asymm : ∀ x y, A.lt x y → A.lt y x = false

theorem joinLaws (w : Weight) (h : Laws A) : Laws (join A w) where
  ext := by
    rintro ⟨u,v⟩ ⟨s,t⟩ e
    exact Prod.ext (h.ext u s (fun x => e (.inl x))) (h.ext v t (fun x => e (.inr x)))
  put := by
    rintro ⟨u,v⟩ (x|x) (y|y) <;> simp [join, h.put]
  cut := by
    rintro ⟨u,v⟩ (x|x) (y|y) <;> simp [join, h.cut]
  linear := by
    rintro (x|x) (y|y) e <;> simp [join] at * <;> exact h.linear _ _ e
  asymm := by
    rintro (x|x) (y|y) e <;> simp [join] at * <;> exact h.asymm _ _ e

theorem seedLaws : Laws seed where
  ext := by
    intro s t e
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 12
    · exact Bool.eq_iff_iff.mpr (e ⟨i,hi⟩)
    · have a : s.val < 2^i := Nat.lt_of_lt_of_le s.isLt
        (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 12 ≤ i by omega))
      have b : t.val < 2^i := Nat.lt_of_lt_of_le t.isLt
        (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 12 ≤ i by omega))
      rw [Nat.testBit_lt_two_pow a, Nat.testBit_lt_two_pow b]
  put := by
    intro s x y
    change marked (put s x) y = true ↔ marked s y = true ∨ x = y
    rw [present, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
  cut := by
    intro s x y
    change marked (cut s x) y = true ↔ marked s y = true ∧ x ≠ y
    rw [absent, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Ne, Fin.ext_iff]
  linear := by
    intro x y h
    change decide (x.val < y.val) = true ∨ decide (y.val < x.val) = true
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact Nat.lt_or_gt_of_ne (fun e => h (Fin.ext e))
  asymm := by
    intro x y h
    exact decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt (of_decide_eq_true h)))
end LV
