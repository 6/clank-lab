import Normalized
import Inertia
import Insert

/-! Semantics of the witnesses in the two finite trees. A node carries
three columns, possibly shorter than the final dimension. -/
namespace HJ.Witness
open Matrix Bridge
noncomputable section

abbrev Columns (j : ℕ) := Matrix (Fin j) (Fin 3) ℝ

def row {j : ℕ} (P : Columns j) (i : ℕ) : Fin 3 → ℝ :=
  if h : i < j then P ⟨i,h⟩ else 0

def guard (g : Bool) (x : Vec) := g = true → x 24 - x 25 + x 27 - x 28 = 0

def rejects (n : ℕ) (a b : Word) (g : Bool) : Prop :=
  ∃ (j : ℕ) (_ : j ≤ n) (P : Columns j),
    0 < (Pᵀ * P).det ∧
    (∀ i, (Pᵀ * form j a b * P) i i ≤ 0) ∧
    (∀ i l, i ≠ l → (Pᵀ * form j a b * P) i l = 0) ∧
    (g = true → row P 24 - row P 25 + row P 27 - row P 28 = 0)

private def liftP {j : ℕ} (P : Columns j) (n : ℕ) : Columns n :=
  Matrix.of fun i => row P i.val

private theorem extendsGram {j n : ℕ} (P : Columns j) (hj : j ≤ n)
    (a b : Word) :
    (liftP P n)ᵀ * form n a b * liftP P n = Pᵀ * form j a b * P := by
  let e := Fin.castLE hj
  let E : Matrix (Fin n) (Fin j) ℝ := Matrix.of fun i l => if e l = i then 1 else 0
  have lift : liftP P n = E * P := by
    ext i l
    by_cases h : i.val < j
    · let t : Fin j := ⟨i.val, h⟩
      have eq (r : Fin j) : e r = i ↔ r = t := by
        rw [Fin.ext_iff, Fin.ext_iff]; rfl
      simp [liftP, row, h, mul_apply, E, eq, t]
    · have ne (r : Fin j) : e r ≠ i := by
        intro hr
        exact h (hr ▸ (show (e r).val < j from r.isLt))
      simp [liftP, row, h, mul_apply, E, ne]
  have small : Eᵀ * form n a b * E = form j a b := by
    rw [← Inertia.prefix_eq a b hj]
    ext i l
    simp [mul_apply, E, e]
  rw [lift, transpose_mul, Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc _ _ P,
    Matrix.mul_assoc Pᵀ _ E, small]

private theorem sound {n : ℕ} {a b : Word} {g : Bool} (h : rejects n a b g) :
    ∃ Q : Columns n, Function.Injective Q.mulVec ∧
      (∀ x, (Q *ᵥ x) ⬝ᵥ (form n a b *ᵥ (Q *ᵥ x)) ≤ 0) ∧
      (g = true → row Q 24 - row Q 25 + row Q 27 - row Q 28 = 0) := by
  obtain ⟨j,hj,P,hp,hd,hoff,hg⟩ := h
  let Q := liftP P n
  have agree (i : ℕ) : row Q i = row P i := by
    by_cases hi : i < n
    · simp only [row, hi, ↓reduceDIte, Q, liftP]
      rfl
    · simp [row, hi, show ¬i < j by omega]
  refine ⟨Q, ?_, ?_, by simpa only [agree] using hg⟩
  · intro x y hxy
    apply Matrix.mulVec_injective_of_isUnit (A := Pᵀ * P)
      (by rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.mpr hp.ne')
    have e : P *ᵥ x = P *ᵥ y := by
      ext i
      have hi := congrFun hxy (Fin.castLE hj i)
      simpa [Q, liftP, row, i.isLt, mulVec] using hi
    rw [← mulVec_mulVec, ← mulVec_mulVec, e]
  · intro x
    let D := Pᵀ * form j a b * P
    have diag : D = diagonal (fun i => D i i) := by
      ext i l
      by_cases e : i = l
      · simp [e]
      · simp [e, D, hoff i l e]
    have eq : Qᵀ * form n a b * Q = diagonal (fun i => D i i) :=
      (extendsGram P hj a b).trans diag
    rw [show (Q *ᵥ x) ⬝ᵥ (form n a b *ᵥ (Q *ᵥ x)) =
        x ⬝ᵥ ((Qᵀ * form n a b * Q) *ᵥ x) by
          rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Qᵀ, vecMul_transpose]]
    rw [eq]
    unfold dotProduct
    apply Finset.sum_nonpos
    intro i _
    rw [mulVec_diagonal, mul_left_comm, ← sq]
    exact mul_nonpos_of_nonpos_of_nonneg (hd i) (sq_nonneg _)

theorem dead {n : ℕ} {a b : Word} {g : Bool} (h : rejects n a b g) : ¬ live n a b := by
  obtain ⟨Q,inj,hq,_⟩ := sound h
  intro ok
  obtain ⟨x,hx⟩ := ok.2.2 Q inj
  exact (hq x).not_gt hx

theorem start {k : ℕ} {A B R S : Word} {g : Bool} (hk : 56 ≤ k)
    (h : rejects (k+16) (Bridge.split k A R) (Bridge.split k B S) g) :
    guarded k A B R S (guard g) := by
  obtain ⟨Q,inj,hq,hg⟩ := sound h
  let F : (Fin 3 → ℝ) →ₗ[ℝ] Vec :=
    (Matrix.of (row Q)).mulVecLin
  have applyF (x : Fin 3 → ℝ) (i : ℕ) : F x i = row Q i ⬝ᵥ x := rfl
  have orig (x : Fin 3 → ℝ) : (fun j : Fin (k+16) => F x j.val) = Q *ᵥ x := by
    ext j
    simp [applyF, row, j.isLt, mulVec]
  refine ⟨F, ?_, ?_⟩
  · intro x y hxy
    apply inj
    rw [← orig, ← orig, hxy]
  intro x
  have padF : pad (k+16) (F x) := by
    intro i hi
    simp [applyF, row, Nat.not_lt.mpr hi]
  refine ⟨padF, ?_, ?_⟩
  · apply le_trans _ (hq x)
    apply le_of_eq
    rw [← orig, form, sub_mulVec, dotProduct_sub, Normalized.gram, Normalized.gram]
    rw [energy, ← Fin.sum_univ_eq_sum_range (term k A B R S (F x))]
    unfold dotProduct
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Normalized.split_apply k hk A R _ padF, Normalized.split_apply k hk B S _ padF,
      term, sq, sq]
  · intro hg'
    have e := congrArg (fun v : Fin 3 → ℝ => v ⬝ᵥ x) (hg hg')
    simpa only [applyF, sub_dotProduct, add_dotProduct, zero_dotProduct] using e

#print axioms start
end
end HJ.Witness
