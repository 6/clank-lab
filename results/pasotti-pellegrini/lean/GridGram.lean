import GridFlips
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The signed cube matrix

Compute the Gram matrix entry by entry. Swapping two different directions
pairs the off-diagonal contributions with their negatives.
-/
namespace GridParity.Cube
open Finset
variable {I : Type*} [DecidableEq I] {s : Finset I} {R : Type*} [CommRing R]

def col (o i : s) (x : left s) : left s := (partner o).symm (partner i x)

lemma equal_columns {o i j : s} {x z : left s} :
    col o i x = col o j z ↔ flip i.val x.val = flip j.val z.val := by
  unfold col
  rw [Equiv.apply_eq_iff_eq, Subtype.ext_iff]
  rfl

lemma swap_columns {o i j : s} {x z : left s} (h : col o i x = col o j z) :
    col o j x = col o i z := by
  rw [equal_columns] at h ⊢
  have hz : z.val = flip j.val (flip i.val x.val) := by rw [h, twice]
  rw [hz, commute i.val j.val, twice]

omit [DecidableEq I] in
lemma diagonal_sum {A : Type*} [Fintype A] [DecidableEq A] (f : A → A → R)
    (hf : ∀ i j, i ≠ j → f i j + f j i = 0) :
    ∑ i, ∑ j, f i j = ∑ i, f i i := by
  let u (p : A × A) := if p.1 = p.2 then 0 else f p.1 p.2
  have hz : ∑ p, u p = 0 := by
    refine sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl)
    · rintro ⟨i,j⟩ _
      by_cases h : i = j
      · simp [u,h]
      simp [u,h,Ne.symm h,hf i j h]
    · rintro ⟨i,j⟩ _ hu he
      have h : j = i := congrArg Prod.fst he
      simp [u,h] at hu
  rw [Fintype.sum_prod_type] at hz
  have he (i j) : f i j = u (i,j) + (if j = i then f i i else 0) := by
    by_cases h : i = j
    · simp [u,h]
    simp [u,h,Ne.symm h]
  calc
    _ = ∑ i, ∑ j, (u (i,j) + (if j = i then f i i else 0)) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by simp only [sum_add_distrib, hz, zero_add]; simp

variable (r : I → ℕ) (X : I → R) (o : s)

def B : Matrix ↥(left s) ↥(left s) R := Matrix.of fun x y =>
  ∑ i : s, if y = col o i x then signed r X x.val i.val else 0

def term (x z : left s) (i j : s) :=
  if col o i x = col o j z then signed r X x.val i.val * signed r X z.val j.val else 0

lemma anti (hr : Function.Injective r) (x z : left s) (i j : s) (h : i ≠ j) :
    term r X o x z i j + term r X o x z j i = 0 := by
  unfold term
  by_cases he : col o i x = col o j z
  · rw [ite_eq_left he, ite_eq_left (swap_columns he)]
    have hz : z.val = flip j.val (flip i.val x.val) := by rw [equal_columns.mp he, twice]
    rw [hz]
    exact cross r hr X x.val (fun hi => h (Subtype.ext hi))
  · rw [ite_eq_right he, ite_eq_right (fun h' => he (swap_columns h')), zero_add]

lemma expand (x z : left s) :
    (B r X o * (B r X o).transpose) x z = ∑ i, ∑ j, term r X o x z i j := by
  rw [Matrix.mul_apply]
  simp only [B, Matrix.transpose_apply, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (col o i x)]
  · simp only [ite_true, mul_sum, term, mul_ite, mul_zero]
  · intro y _ hy
    rw [ite_eq_right hy, zero_mul]
  · simp

omit [DecidableEq I] in
def norm (X : I → R) (s : Finset I) := ∑ i : s, X i.val ^ 2

lemma gram (hr : Function.Injective r) :
    B r X o * (B r X o).transpose = norm X s • (1 : Matrix ↥(left s) ↥(left s) R) := by
  ext x z
  rw [expand, diagonal_sum _ (anti r X o hr x z), Matrix.smul_apply, Matrix.one_apply]
  have he (i : s) : col o i x = col o i z ↔ x = z := by
    unfold col
    rw [Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
  by_cases h : x = z
  · subst z
    simp [term, sign_sq, norm]
  · simp [term, he, h]

lemma determinant [NoZeroDivisors R] (hr : Function.Injective r) (hs : 2 ≤ s.card) :
    (B r X o).det = norm X s ^ (2 ^ (s.card - 2)) ∨
    (B r X o).det = -(norm X s ^ (2 ^ (s.card - 2))) := by
  have h := congrArg Matrix.det (gram r X o hr)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
    row_count o hs, pow_mul, ← sq] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

#print axioms determinant
end GridParity.Cube
