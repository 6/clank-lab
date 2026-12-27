import BKP.AlgebraAux

/-! Four directions are independent for a nontrivial type. -/

namespace BKP

/-- Four directions at increasing parameters.  A linear relation `∑ lᵢ v(tᵢ) = 0`
makes the height functionals of the four triples proportional to that of `{t₁, t₂, t₃}`,
so every triple has the type of one sequence `c` or its reverse (`four_patterns`). -/
theorem fourIndep_sorted {I : Set ℝ} {a v : ℝ → V4} {σ : Equiv.Perm (Fin 3)}
    (hU : Universal I a v σ) (hσ : ¬ IsTrivialType σ) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : t₁ ∈ I)
    (h₂ : t₂ ∈ I) (h₃ : t₃ ∈ I) (h₄ : t₄ ∈ I) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h34 : t₃ < t₄) : det4 (v t₁) (v t₂) (v t₃) (v t₄) ≠ 0 := by
  intro hD
  obtain ⟨l, hl0, hl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hD
  have hw : (fun i => l 0 * v t₁ i + l 1 * v t₂ i + l 2 * v t₃ i + l 3 * v t₄ i) = 0 := by
    funext i
    have := congrFun hl i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at this ⊢
    linarith
  -- the three relations between the height functionals `z`
  have R3 : ∀ x, l 2 * det4 x (v t₁) (v t₂) (v t₃) + l 3 * det4 x (v t₁) (v t₂) (v t₄) = 0 := by
    intro x
    have key : l 2 * det4 x (v t₁) (v t₂) (v t₃) + l 3 * det4 x (v t₁) (v t₂) (v t₄) =
        det4 x (v t₁) (v t₂)
          (fun i => l 0 * v t₁ i + l 1 * v t₂ i + l 2 * v t₃ i + l 3 * v t₄ i) := by
      simp only [det4_eq]; ring
    rw [key, hw, det4_eq]; simp
  have R2 : ∀ x, -l 1 * det4 x (v t₁) (v t₂) (v t₃) + l 3 * det4 x (v t₁) (v t₃) (v t₄) = 0 := by
    intro x
    have key : -l 1 * det4 x (v t₁) (v t₂) (v t₃) + l 3 * det4 x (v t₁) (v t₃) (v t₄) =
        det4 x (v t₁) (v t₃)
          (fun i => l 0 * v t₁ i + l 1 * v t₂ i + l 2 * v t₃ i + l 3 * v t₄ i) := by
      simp only [det4_eq]; ring
    rw [key, hw, det4_eq]; simp
  have R1 : ∀ x, l 0 * det4 x (v t₁) (v t₂) (v t₃) + l 3 * det4 x (v t₂) (v t₃) (v t₄) = 0 := by
    intro x
    have key : l 0 * det4 x (v t₁) (v t₂) (v t₃) + l 3 * det4 x (v t₂) (v t₃) (v t₄) =
        det4 x (v t₂) (v t₃)
          (fun i => l 0 * v t₁ i + l 1 * v t₂ i + l 2 * v t₃ i + l 3 * v t₄ i) := by
      simp only [det4_eq]; ring
    rw [key, hw, det4_eq]; simp
  -- the triple `t₁ < t₂ < t₃` has a nonzero height, so `l 3 ≠ 0`
  have H123 := hU t₁ h₁ t₂ h₂ t₃ h₃ h12 h23
  obtain ⟨x, hx⟩ : ∃ x, det4 x (v t₁) (v t₂) (v t₃) ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    have := H123.1
    simp only [heights, hne] at this
    exact lt_irrefl _ this
  have hl3 : l 3 ≠ 0 := by
    intro h3
    have e0 : l 0 = 0 := by
      have := R1 x; rw [h3, zero_mul, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hx
    have e1 : l 1 = 0 := by
      have := R2 x; rw [h3, zero_mul, add_zero, neg_mul, neg_eq_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hx
    have e2 : l 2 = 0 := by
      have := R3 x; rw [h3, zero_mul, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hx
    apply hl0
    funext i
    fin_cases i <;> simp [e0, e1, e2, h3]
  -- the common height functional
  set c : ℝ → ℝ := fun t => det4 (a t) (v t₁) (v t₂) (v t₃) with hc
  have T123 : HasType ![c t₁, c t₂, c t₃] σ := by
    convert H123 using 1
    funext i; fin_cases i <;> rfl
  have T124 : HasType (fun i => (-l 2 / l 3) * ![c t₁, c t₂, c t₄] i) σ := by
    convert hU t₁ h₁ t₂ h₂ t₄ h₄ h12 (h23.trans h34) using 1
    funext i
    fin_cases i <;>
      · simp [heights, hc]
        field_simp
        linarith [R3 (a t₁), R3 (a t₂), R3 (a t₄)]
  have T134 : HasType (fun i => (l 1 / l 3) * ![c t₁, c t₃, c t₄] i) σ := by
    convert hU t₁ h₁ t₃ h₃ t₄ h₄ (h12.trans h23) h34 using 1
    funext i
    fin_cases i <;>
      · simp [heights, hc]
        field_simp
        linarith [R2 (a t₁), R2 (a t₃), R2 (a t₄)]
  have T234 : HasType (fun i => (-l 0 / l 3) * ![c t₂, c t₃, c t₄] i) σ := by
    convert hU t₂ h₂ t₃ h₃ t₄ h₄ h23 h34 using 1
    funext i
    fin_cases i <;>
      · simp [heights, hc]
        field_simp
        linarith [R1 (a t₂), R1 (a t₃), R1 (a t₄)]
  exact four_patterns hσ (c t₁) (c t₂) (c t₃) (c t₄) (Or.inl T123) (hasType_scale T124)
    (hasType_scale T134) (hasType_scale T234)

theorem fourIndep_of_universal {I : Set ℝ} {a v : ℝ → V4} {σ : Equiv.Perm (Fin 3)}
    (hU : Universal I a v σ) (hσ : ¬ IsTrivialType σ) : FourIndep I v := by
  intro t₁ h₁ t₂ h₂ t₃ h₃ t₄ h₄ h12 h13 h14 h23 h24 h34
  refine sort4 (fun a b c d => a ∈ I → b ∈ I → c ∈ I → d ∈ I →
      det4 (v a) (v b) (v c) (v d) ≠ 0) ?_ ?_ ?_ ?_ t₁ t₂ t₃ t₄ h12 h13 h14 h23 h24 h34
      h₁ h₂ h₃ h₄
  · intro a b c d H hb ha hc hd
    rw [det4_swap12, neg_ne_zero]; exact H ha hb hc hd
  · intro a b c d H ha hc hb hd
    rw [det4_swap23, neg_ne_zero]; exact H ha hb hc hd
  · intro a b c d H ha hb hd hc
    rw [det4_swap34, neg_ne_zero]; exact H ha hb hc hd
  · intro a b c d hab hbc hcd ha hb hc hd
    exact fourIndep_sorted hU hσ ha hb hc hd hab hbc hcd

end BKP
