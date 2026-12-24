import Mathlib

/-! # The sum over the colours of the rim -/

namespace PCD

open Finset

lemma sum_ne {A : Type*} [DecidableEq A] (S : Finset A) (k U : ℝ) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, (if a = d then 0 else
      (k + if a = b then U else 0) * (k + if b = d then U else 0))
      = S.card * (S.card - 1) * (k * (2 * U + S.card * k)) := by
  have e : ∀ a b d : A, (if a = d then (0 : ℝ) else
      (k + if a = b then U else 0) * (k + if b = d then U else 0)) =
      (k + if a = b then U else 0) * (k + if b = d then U else 0) -
      (if a = d then (k + if a = b then U else 0) * (k + if b = d then U else 0) else 0) := by
    intro a b d; split_ifs <;> ring
  have e1 : ∀ b ∈ S, ∑ d ∈ S, (k + if b = d then U else 0) = S.card * k + U := by
    intro b hb; rw [sum_add_distrib, sum_ite_eq S b, ite_eq_left hb]; simp
  have e2 : ∀ b ∈ S, ∑ a ∈ S, (k + if a = b then U else 0) = S.card * k + U := by
    intro b hb; rw [sum_add_distrib, sum_ite_eq' S b, ite_eq_left hb]; simp
  have h1 : ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S,
      (k + if a = b then U else 0) * (k + if b = d then U else 0)
      = S.card * (S.card * k + U) ^ 2 := by
    rw [sum_comm]
    have : ∀ b ∈ S, ∑ a ∈ S, ∑ d ∈ S,
        (k + if a = b then U else 0) * (k + if b = d then U else 0) = (S.card * k + U) ^ 2 := by
      intro b hb
      rw [← sum_mul_sum, e1 b hb, e2 b hb]; ring
    rw [sum_congr rfl this]; simp
  have h2 : ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S,
      (if a = d then (k + if a = b then U else 0) * (k + if b = d then U else 0) else 0)
      = S.card * (S.card * k ^ 2 + 2 * k * U + U ^ 2) := by
    have : ∀ a ∈ S, ∑ b ∈ S, ∑ d ∈ S,
        (if a = d then (k + if a = b then U else 0) * (k + if b = d then U else 0) else 0)
        = S.card * k ^ 2 + 2 * k * U + U ^ 2 := by
      intro a ha
      have : ∀ b ∈ S, ∑ d ∈ S,
          (if a = d then (k + if a = b then U else 0) * (k + if b = d then U else 0) else 0)
          = k ^ 2 + if a = b then 2 * k * U + U ^ 2 else 0 := by
        intro b _
        rw [sum_ite_eq S a, ite_eq_left ha]
        by_cases hb : a = b
        · subst hb; simp only [ite_true]; ring
        · simp only [ite_eq_right hb, ite_eq_right (Ne.symm hb)]; ring
      rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq S a, ite_eq_left ha, sum_const, nsmul_eq_mul]
      ring
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  simp_rw [e, sum_sub_distrib]
  rw [h1, h2]; ring

/-- The number of extensions for the colours `L, a, R, b` of the rim. -/
noncomputable def ext4 {n : ℕ} (D U B : ℝ) (L a R b : Fin n) : ℝ :=
  if L ≠ a ∧ a ≠ R ∧ R ≠ b ∧ b ≠ L then
    D + (if a = b then U else 0) + (if L = R then B - D else 0) else 0

theorem sum_double (n : ℕ) (D U B : ℝ) :
    ∑ L : Fin n, ∑ R : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      (if a = d then 0 else ext4 D U B L a R b * ext4 D U B L b R d)
    = n * (n - 1) * (n - 3) * ((U + (n - 2) * D) ^ 2 - U ^ 2)
      + n * (n - 2) * ((U + (n - 1) * B) ^ 2 - U ^ 2) := by
  classical
  have key : ∀ L R : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      (if a = d then 0 else ext4 D U B L a R b * ext4 D U B L b R d)
      = if L = R then ((n : ℝ) - 2) * ((U + (n - 1) * B) ^ 2 - U ^ 2)
        else ((n : ℝ) - 3) * ((U + (n - 2) * D) ^ 2 - U ^ 2) := by
    intro L R
    set S : Finset (Fin n) := {a | a ≠ L ∧ a ≠ R} with hS
    set k : ℝ := if L = R then B else D with hk
    have h1 : ∀ a b d : Fin n, (if a = d then 0 else ext4 D U B L a R b * ext4 D U B L b R d)
        = if a ∈ S then (if b ∈ S then (if d ∈ S then (if a = d then 0 else
          (k + if a = b then U else 0) * (k + if b = d then U else 0)) else 0) else 0) else 0 := by
      intro a b d
      simp only [hS, mem_filter, mem_univ, true_and, ext4, hk]
      by_cases ha : a ≠ L ∧ a ≠ R <;> by_cases hb : b ≠ L ∧ b ≠ R <;> by_cases hd : d ≠ L ∧ d ≠ R
      · have g1 : L ≠ a ∧ a ≠ R ∧ R ≠ b ∧ b ≠ L := ⟨ha.1.symm, ha.2, hb.2.symm, hb.1⟩
        have g2 : L ≠ b ∧ b ≠ R ∧ R ≠ d ∧ d ≠ L := ⟨hb.1.symm, hb.2, hd.2.symm, hd.1⟩
        rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left hd, ite_eq_left g1, ite_eq_left g2]
        by_cases hLR : L = R
        · simp only [ite_eq_left hLR]; split_ifs <;> ring
        · simp only [ite_eq_right hLR]; split_ifs <;> ring
      all_goals
        first
        | (have g : ¬(L ≠ a ∧ a ≠ R ∧ R ≠ b ∧ b ≠ L) := by
             rintro ⟨x1, x2, x3, x4⟩
             first | exact ha ⟨x1.symm, x2⟩ | exact hb ⟨x4, x3.symm⟩
           rw [ite_eq_right g]; simp [ha, hb, hd])
        | (have g : ¬(L ≠ b ∧ b ≠ R ∧ R ≠ d ∧ d ≠ L) := by
             rintro ⟨x1, x2, x3, x4⟩
             first | exact hb ⟨x1.symm, x2⟩ | exact hd ⟨x4, x3.symm⟩
           rw [ite_eq_right g]; simp [ha, hb, hd])
    have h2 : ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        (if a = d then 0 else ext4 D U B L a R b * ext4 D U B L b R d)
        = ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, (if a = d then 0 else
          (k + if a = b then U else 0) * (k + if b = d then U else 0)) := by
      have z : ∀ f : Fin n → ℝ, ∑ a, (if a ∈ S then f a else 0) = ∑ a ∈ S, f a := by
        intro f; rw [← sum_filter]; simp
      simp_rw [h1]
      rw [← z]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ S
      swap
      · simp [ha]
      simp only [ite_eq_left ha]
      rw [← z]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ S
      swap
      · simp [hb]
      simp only [ite_eq_left hb]
      rw [← z]
    rw [h2, sum_ne]
    have hc : S = univ \ {L, R} := by ext a; simp [hS]
    by_cases hLR : L = R
    · have : (S.card : ℝ) = n - 1 := by
        rw [hc, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hLR]
        have : 1 ≤ n := by have := R.2; omega
        simp [Nat.cast_sub this]
      rw [this, hk, ite_eq_left hLR, ite_eq_left hLR]; ring
    · have : (S.card : ℝ) = n - 2 := by
        rw [hc, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hLR]
        have : 2 ≤ n := by
          have h1 := R.2; have h2 := L.2; have h3 : (L : ℕ) ≠ R := fun e => hLR (Fin.ext e); omega
        simp [Nat.cast_sub this]
      rw [this, hk, ite_eq_right hLR, ite_eq_right hLR]; ring
  simp_rw [key]
  have h3 : ∀ (α β : ℝ), ∑ L : Fin n, ∑ R : Fin n, (if L = R then α else β)
      = n * α + n * (n - 1) * β := by
    intro α β
    have : ∀ L R : Fin n, (if L = R then α else β) = β + if L = R then α - β else 0 := by
      intro L R; split_ifs <;> ring
    simp_rw [this, sum_add_distrib, sum_ite_eq]
    simp; ring
  rw [h3]; ring

end PCD
