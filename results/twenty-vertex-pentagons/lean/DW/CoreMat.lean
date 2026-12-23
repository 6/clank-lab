import DW.Defs

/-! The matrices `4 - J - Mat d` are invertible: `Mat d` never increases the maximum norm. -/

open Finset

namespace DW

/-- The matrix whose inverse is `Mat (d+1)`. -/
noncomputable def matBlock (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
  Matrix.of fun a b : Fin (d + 1) =>
    (if a = b then 4 else 0) - (if (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a then 1 else 0) - Mat d a b

theorem Mat_succ_apply (d : ℕ) (i j : Fin (d + 1)) : Mat (d + 1) i j = (matBlock d)⁻¹ i j := by
  have h : (i : ℕ) < d + 1 ∧ (j : ℕ) < d + 1 := ⟨i.2, j.2⟩
  simp only [Mat]
  rw [dite_eq_left h]
  rfl

theorem Mat_eq_zero (d i j : ℕ) (h : ¬ (i < d ∧ j < d)) : Mat d i j = 0 := by
  cases d with
  | zero => rfl
  | succ d => simp only [Mat]; rw [dite_eq_right]; exact h

theorem sum_adj_le (d : ℕ) (x : Fin (d + 1) → ℚ) (b : ℚ) (hb : 0 ≤ b) (hx : ∀ i, |x i| ≤ b)
    (i : Fin (d + 1)) :
    |∑ j : Fin (d + 1), (if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (1 : ℚ) else 0) * x j|
      ≤ 2 * b := by
  have hcard : (univ.filter fun j : Fin (d + 1) => (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i).card ≤ 2 := by
    have : ((univ.filter fun j : Fin (d + 1) => (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i).image
        (fun j : Fin (d + 1) => (j : ℕ))) ⊆ {(i : ℕ) + 1, (i : ℕ) - 1} := by
      intro a ha
      simp only [mem_image, mem_filter, mem_univ, true_and] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      simp only [mem_insert, mem_singleton]
      omega
    have h2 := (card_le_card this).trans card_le_two
    rwa [card_image_of_injective _ Fin.val_injective] at h2
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ b fun j _ => hx j).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hb

/-- If `Mat d` does not increase the maximum norm, `matBlock d` does not decrease it. -/
theorem le_matBlock (d : ℕ)
    (H : ∀ (x : Fin (d + 1) → ℚ) (b : ℚ), 0 ≤ b → (∀ i, |x i| ≤ b) →
      ∀ i : Fin (d + 1), |∑ j : Fin (d + 1), Mat d i j * x j| ≤ b)
    (x : Fin (d + 1) → ℚ) (c : ℚ) (hc : ∀ i, |(matBlock d).mulVec x i| ≤ c) (i : Fin (d + 1)) :
    |x i| ≤ c := by
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun i => |x i|) univ_nonempty
  have hm' : ∀ i, |x i| ≤ |x m| := fun i => hm i (mem_univ i)
  refine (hm' i).trans ?_
  have h1 := sum_adj_le d x _ (abs_nonneg (x m)) hm' m
  have h2 := H x _ (abs_nonneg (x m)) hm' m
  have h3 := hc m
  have h4 : (matBlock d).mulVec x m = 4 * x m
      - ∑ j : Fin (d + 1), (if (m : ℕ) + 1 = j ∨ (j : ℕ) + 1 = m then (1 : ℚ) else 0) * x j
      - ∑ j : Fin (d + 1), Mat d m j * x j := by
    simp only [Matrix.mulVec, dotProduct, matBlock, Matrix.of_apply, sub_mul, sum_sub_distrib]
    simp
  rw [h4] at h3
  rw [abs_le] at h1 h2 h3
  rcases abs_cases (x m) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem det_ne_of_bound (d : ℕ)
    (H : ∀ (x : Fin (d + 1) → ℚ) (b : ℚ), 0 ≤ b → (∀ i, |x i| ≤ b) →
      ∀ i : Fin (d + 1), |∑ j : Fin (d + 1), Mat d i j * x j| ≤ b) :
    (matBlock d).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hv
  funext i
  have := le_matBlock d H v 0 (by simp [h0]) i
  simpa using this

theorem Mat_bound (d : ℕ) : ∀ (x : Fin (d + 1) → ℚ) (b : ℚ), 0 ≤ b → (∀ i, |x i| ≤ b) →
      ∀ i : Fin (d + 1), |∑ j : Fin (d + 1), Mat d i j * x j| ≤ b := by
  induction d with
  | zero => intro x b hb _ i; simpa [Mat] using hb
  | succ d ih =>
    intro x b hb hx i
    have hdet := det_ne_of_bound d ih
    rw [Fin.sum_univ_castSucc]
    have hl : Mat (d + 1) i (Fin.last (d + 1)) = 0 := Mat_eq_zero _ _ _ (by simp)
    rw [hl, zero_mul, add_zero]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have : ∀ j : Fin (d + 1), Mat (d + 1) (Fin.last (d + 1)) j.castSucc = 0 :=
        fun j => Mat_eq_zero _ _ _ (by simp)
      rw [sum_eq_zero fun j _ => by rw [this, zero_mul], abs_zero]
      exact hb
    · have key : ∑ j : Fin (d + 1), Mat (d + 1) i.castSucc j.castSucc * x j.castSucc
          = ((matBlock d)⁻¹).mulVec (fun j => x j.castSucc) i := by
        simp only [Matrix.mulVec, dotProduct]
        exact sum_congr rfl fun j _ => by rw [← Mat_succ_apply]; rfl
      rw [key]
      refine le_matBlock d ih _ b (fun k => ?_) i
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
      exact hx _

/-- The matrices inverted in the definition of `Mat` are invertible. -/
theorem matBlock_det_ne (d : ℕ) : (matBlock d).det ≠ 0 := det_ne_of_bound d (Mat_bound d)

theorem matBlock_inj (d : ℕ) (x : Fin (d + 1) → ℚ) (h : (matBlock d).mulVec x = 0) : x = 0 := by
  by_contra hx
  exact matBlock_det_ne d (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, h⟩)

/-- `(4 - J - Mat d) (Mat (d+1) x) = x`. -/
theorem matBlock_mulVec_Mat (d : ℕ) (x : Fin (d + 1) → ℚ) :
    (matBlock d).mulVec (fun i => ∑ j : Fin (d + 1), Mat (d + 1) i j * x j) = x := by
  have : (fun i : Fin (d + 1) => ∑ j : Fin (d + 1), Mat (d + 1) i j * x j)
      = ((matBlock d)⁻¹).mulVec x := by
    funext i
    simp only [Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun j _ => by rw [← Mat_succ_apply]
  rw [this, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (matBlock_det_ne d)), Matrix.one_mulVec]

end DW
