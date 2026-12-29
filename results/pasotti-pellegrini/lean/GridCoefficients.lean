import GridGram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Coefficients of the determinant

Use integer polynomials. For positivity of the desired coefficient it is
enough to track one summand and prove nonnegativity for all others. For
extraction we peel one variable at a time from a permutation term.
-/
namespace GridParity.Cube
open Finset MvPolynomial
noncomputable section
variable {I : Type*} [DecidableEq I] {s : Finset I}

abbrev varsZ (I : Type*) := (MvPolynomial.X : I → MvPolynomial I ℤ)

lemma nonneg_mul (P : MvPolynomial I ℤ) (i : I)
    (h : ∀ m, 0 ≤ P.coeff m) (m : I →₀ ℕ) :
    0 ≤ (X i * P).coeff m := by
  rw [coeff_X_mul']
  split
  · exact h _
  · exact le_rfl

lemma nonneg_next (P : MvPolynomial I ℤ) (i : I)
    (h : ∀ m, 0 ≤ P.coeff m) (m : I →₀ ℕ) :
    0 ≤ (X i ^ 2 * P).coeff m := by
  rw [sq, mul_assoc]
  exact nonneg_mul _ i (nonneg_mul _ i h) m

lemma nonneg (s : Finset I) (k : ℕ) (m : I →₀ ℕ) :
    0 ≤ (norm (varsZ I) s ^ k).coeff m := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, coeff_one]
    split <;> simp
  | succ k ih =>
    rw [pow_succ', norm, sum_mul, coeff_sum]
    exact sum_nonneg fun i _ => nonneg_next _ _ ih _

lemma exponents (i : I) (w : Multiset I) : (i ::ₘ w).toFinsupp =
    Finsupp.single i 1 + w.toFinsupp := by
  rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

lemma positive (w : Multiset I) (hw : ∀ i ∈ w, i ∈ s) :
    0 < (norm (varsZ I) s ^ w.card).coeff (w + w).toFinsupp := by
  induction w using Multiset.induction_on with
  | empty => simp
  | @cons i w ih =>
    rw [Multiset.card_cons, pow_succ', norm, sum_mul, coeff_sum]
    refine sum_pos' (fun j _ => nonneg_next _ _ (nonneg s _) _) ?_
    refine ⟨⟨i, hw i (by simp)⟩, mem_univ _, ?_⟩
    rw [Multiset.cons_add, Multiset.add_cons, exponents, exponents, sq, mul_assoc]
    unfold varsZ
    rw [coeff_X_mul, coeff_X_mul]
    exact ih fun j hj => hw j (by simp [hj])

lemma pick_axis {P : MvPolynomial I ℤ} {i : I} {m : Multiset I}
    (h : (X i * P).coeff m.toFinsupp ≠ 0) :
    ∃ w, m = i ::ₘ w ∧ P.coeff w.toFinsupp ≠ 0 := by
  have hi : i ∈ m := by
    by_contra hn
    simp [coeff_X_mul', hn] at h
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [exponents, coeff_X_mul] at h
  exact ⟨w,rfl,h⟩

lemma pick_perm (M : Matrix ↥(left s) ↥(left s) (MvPolynomial I ℤ))
    (m : Multiset I) (h : M.det.coeff m.toFinsupp ≠ 0) :
    ∃ σ : Equiv.Perm ↥(left s), (∏ i, M (σ i) i).coeff m.toFinsupp ≠ 0 := by
  rw [Matrix.det_apply, coeff_sum] at h
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, ?_⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;>
    simpa [he, coeff_neg] using hσ

lemma pick_entry (o : s) (r : I → ℕ) (x y : left s) (P : MvPolynomial I ℤ)
    (m : Multiset I) (h : (B r (varsZ I) o x y * P).coeff m.toFinsupp ≠ 0) :
    ∃ i : s, y = col o i x ∧ ∃ w, m = i.val ::ₘ w ∧ P.coeff w.toFinsupp ≠ 0 := by
  rw [B, Matrix.of_apply, sum_mul, coeff_sum] at h
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases he : y = col o i x
  · refine ⟨i, he, pick_axis ?_⟩
    rw [ite_eq_left he, signed] at hi
    split at hi
    · exact hi
    · rwa [neg_mul, coeff_neg, neg_ne_zero] at hi
  · simp [he] at hi

end
end GridParity.Cube
