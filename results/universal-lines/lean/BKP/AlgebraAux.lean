import BKP.Basic

/-! Auxiliary algebra: the Leibniz expansion of `det4`
and the column identities used in the sign arguments. -/

namespace BKP

/-- Leibniz expansion of `det4`. -/
theorem det4_eq (x1 x2 x3 x4 : V4) : det4 x1 x2 x3 x4 =
    x1 0 * x2 1 * x3 2 * x4 3 - x1 0 * x2 1 * x3 3 * x4 2 - x1 0 * x2 2 * x3 1 * x4 3
    + x1 0 * x2 2 * x3 3 * x4 1 + x1 0 * x2 3 * x3 1 * x4 2 - x1 0 * x2 3 * x3 2 * x4 1
    - x1 1 * x2 0 * x3 2 * x4 3 + x1 1 * x2 0 * x3 3 * x4 2 + x1 1 * x2 2 * x3 0 * x4 3
    - x1 1 * x2 2 * x3 3 * x4 0 - x1 1 * x2 3 * x3 0 * x4 2 + x1 1 * x2 3 * x3 2 * x4 0
    + x1 2 * x2 0 * x3 1 * x4 3 - x1 2 * x2 0 * x3 3 * x4 1 - x1 2 * x2 1 * x3 0 * x4 3
    + x1 2 * x2 1 * x3 3 * x4 0 + x1 2 * x2 3 * x3 0 * x4 1 - x1 2 * x2 3 * x3 1 * x4 0
    - x1 3 * x2 0 * x3 1 * x4 2 + x1 3 * x2 0 * x3 2 * x4 1 + x1 3 * x2 1 * x3 0 * x4 2
    - x1 3 * x2 1 * x3 2 * x4 0 - x1 3 * x2 2 * x3 0 * x4 1 + x1 3 * x2 2 * x3 1 * x4 0 := by
  simp only [det4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_zero,
    Fin.sum_univ_zero, Matrix.of_apply, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem det4_swap12 (x1 x2 x3 x4 : V4) : det4 x2 x1 x3 x4 = -det4 x1 x2 x3 x4 := by
  rw [det4_eq, det4_eq]; ring

theorem det4_swap23 (x1 x2 x3 x4 : V4) : det4 x1 x3 x2 x4 = -det4 x1 x2 x3 x4 := by
  rw [det4_eq, det4_eq]; ring

theorem det4_swap34 (x1 x2 x3 x4 : V4) : det4 x1 x2 x4 x3 = -det4 x1 x2 x3 x4 := by
  rw [det4_eq, det4_eq]; ring

/-- The six permutations of `Fin 3`, by their values. -/
theorem perm_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 2 ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
      (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) := by
  revert σ; decide

/-- A nonzero multiple of a type pattern is the pattern or its reverse. -/
theorem hasType_scale {σ : Equiv.Perm (Fin 3)} {m : ℝ} {c : Fin 3 → ℝ}
    (h : HasType (fun i => m * c i) σ) : HasType c σ ∨ HasType (fun i => -c i) σ := by
  obtain ⟨h1, h2⟩ := h
  rcases lt_trichotomy m 0 with hm | hm | hm
  · right; constructor <;> nlinarith
  · subst hm; simp at h1
  · left; constructor <;> nlinarith

/-- With one height functional `c`, the four triples
of `t₁ < t₂ < t₃ < t₄` cannot all have the same nontrivial type up to reversal. -/
theorem four_patterns {σ : Equiv.Perm (Fin 3)} (hσ : ¬ IsTrivialType σ) (c1 c2 c3 c4 : ℝ)
    (h123 : HasType ![c1, c2, c3] σ ∨ HasType (fun i => -![c1, c2, c3] i) σ)
    (h124 : HasType ![c1, c2, c4] σ ∨ HasType (fun i => -![c1, c2, c4] i) σ)
    (h134 : HasType ![c1, c3, c4] σ ∨ HasType (fun i => -![c1, c3, c4] i) σ)
    (h234 : HasType ![c2, c3, c4] σ ∨ HasType (fun i => -![c2, c3, c4] i) σ) : False := by
  rcases perm_cases σ with h | h | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact hσ (Or.inl h)
  · exact hσ (Or.inr h)
  all_goals
    simp only [HasType, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h123 h124 h134 h234
    rcases h123 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h124 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases h134 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h234 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Sorting four distinct reals: a property invariant under adjacent swaps that holds for
increasing quadruples holds for all quadruples of distinct reals. -/
theorem sort4 (Q : ℝ → ℝ → ℝ → ℝ → Prop) (h12 : ∀ a b c d, Q a b c d → Q b a c d)
    (h23 : ∀ a b c d, Q a b c d → Q a c b d) (h34 : ∀ a b c d, Q a b c d → Q a b d c)
    (hs : ∀ a b c d, a < b → b < c → c < d → Q a b c d) (a b c d : ℝ) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Q a b c d := by
  -- insert `d` into an increasing triple
  have i4 : ∀ a b c d, a < b → b < c → a ≠ d → b ≠ d → c ≠ d → Q a b c d := by
    intro a b c d hab hbc had hbd hcd
    rcases lt_or_gt_of_ne hcd with h | h
    · exact hs a b c d hab hbc h
    rcases lt_or_gt_of_ne hbd with h' | h'
    · exact h34 _ _ _ _ (hs a b d c hab h' h)
    rcases lt_or_gt_of_ne had with h'' | h''
    · exact h34 _ _ _ _ (h23 _ _ _ _ (hs a d b c h'' h' hbc))
    · exact h34 _ _ _ _ (h23 _ _ _ _ (h12 _ _ _ _ (hs d a b c h'' hab hbc)))
  -- insert `c` into an increasing pair
  have i3 : ∀ a b c d, a < b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → Q a b c d := by
    intro a b c d hab hac had hbc hbd hcd
    rcases lt_or_gt_of_ne hbc with h | h
    · exact i4 a b c d hab h had hbd hcd
    rcases lt_or_gt_of_ne hac with h' | h'
    · exact h23 _ _ _ _ (i4 a c b d h' h had hcd hbd)
    · exact h23 _ _ _ _ (h12 _ _ _ _ (i4 c a b d h' hab hcd had hbd))
  rcases lt_or_gt_of_ne hab with h | h
  · exact i3 a b c d h hac had hbc hbd hcd
  · exact h12 _ _ _ _ (i3 b a c d h hbc hbd hac had hcd)

end BKP
