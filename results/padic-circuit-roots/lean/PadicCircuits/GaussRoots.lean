import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra

/-! The last maximal weighted coefficient counts roots in a closed disk. -/

namespace LocalFewnomial.GaussRoots

open Polynomial

variable {K : Type*} [NormedField K]

/-- The size of the coefficient at index `i` for the radius `r`. -/
def coeffWeight (P : K[X]) (r : ℝ) (i : ℕ) : ℝ :=
  ‖P.coeff i‖ * r ^ i

/-- The coefficient at `j` attains the maximum size, and every larger index has smaller size. -/
structure IsLast (P : K[X]) (r : ℝ) (j : ℕ) : Prop where
  maximal : ∀ i, coeffWeight P r i ≤ coeffWeight P r j
  strict : ∀ i, j < i → coeffWeight P r i < coeffWeight P r j

private theorem coeffWeight_linear_zero (P : K[X]) (r : ℝ) (a : K) :
    coeffWeight ((X - C a) * P) r 0 = ‖a‖ * coeffWeight P r 0 := by
  simp [coeffWeight, sub_mul, norm_mul]

variable [IsUltrametricDist K]

private theorem coeffWeight_linear_succ (P : K[X]) {r : ℝ} (hr : 0 < r) (a : K) (i : ℕ) :
    let left := r * coeffWeight P r i
    let right := ‖a‖ * coeffWeight P r (i + 1)
    coeffWeight ((X - C a) * P) r (i + 1) ≤ max left right ∧
      (left ≠ right → coeffWeight ((X - C a) * P) r (i + 1) = max left right) := by
  let x := P.coeff i
  let y := a * P.coeff (i + 1)
  let s := r ^ (i + 1)
  have hs : 0 ≤ s := pow_nonneg hr.le _
  have hleft : r * coeffWeight P r i = ‖x‖ * s := by
    rw [coeffWeight, show s = r ^ i * r by exact pow_succ r i]
    ac_rfl
  have hright : ‖a‖ * coeffWeight P r (i + 1) = ‖y‖ * s := by
    simp only [coeffWeight, y, s, norm_mul, mul_assoc]
  have hcoeff : coeffWeight ((X - C a) * P) r (i + 1) = ‖x + -y‖ * s := by
    rw [coeffWeight, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, sub_eq_add_neg]
  dsimp only
  rw [hleft, hright, hcoeff, ← norm_neg y, ← max_mul_of_nonneg _ _ hs]
  refine ⟨mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hs, ?_⟩
  intro hne
  have hnorm : ‖x‖ ≠ ‖-y‖ := fun heq => hne (congrArg (fun n => n * s) heq)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hnorm]

private theorem isLast_linear_inside {P : K[X]} {r : ℝ} (hr : 0 < r) {j : ℕ}
    (h : IsLast P r j) {a : K} (ha : ‖a‖ ≤ r) :
    IsLast ((X - C a) * P) r (j + 1) := by
  have hrw (i : ℕ) : ‖a‖ * coeffWeight P r i ≤ r * coeffWeight P r i :=
    mul_le_mul_of_nonneg_right ha (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
  have hdom : ‖a‖ * coeffWeight P r (j + 1) < r * coeffWeight P r j :=
    (hrw _).trans_lt (mul_lt_mul_of_pos_left (h.strict _ (Nat.lt_succ_self j)) hr)
  have hpeak : coeffWeight ((X - C a) * P) r (j + 1) = r * coeffWeight P r j :=
    ((coeffWeight_linear_succ P hr a j).2 hdom.ne.symm).trans (max_eq_left hdom.le)
  constructor
  · intro i
    rw [hpeak]
    cases i with
    | zero =>
      rw [coeffWeight_linear_zero]
      exact (hrw _).trans (mul_le_mul_of_nonneg_left (h.maximal _) hr.le)
    | succ i =>
      exact (coeffWeight_linear_succ P hr a i).1.trans
        (max_le (mul_le_mul_of_nonneg_left (h.maximal _) hr.le)
          ((hrw _).trans (mul_le_mul_of_nonneg_left (h.maximal _) hr.le)))
  · intro i hi
    rw [hpeak]
    cases i with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ i =>
      have hji : j < i := Nat.lt_of_succ_lt_succ hi
      exact (coeffWeight_linear_succ P hr a i).1.trans_lt
        (max_lt (mul_lt_mul_of_pos_left (h.strict _ hji) hr)
          ((hrw _).trans_lt (mul_lt_mul_of_pos_left (h.strict _ (hji.trans (Nat.lt_succ_self i))) hr)))

private theorem isLast_linear_outside {P : K[X]} (hP : P ≠ 0) {r : ℝ} (hr : 0 < r) {j : ℕ}
    (h : IsLast P r j) {a : K} (ha : r < ‖a‖) :
    IsLast ((X - C a) * P) r j := by
  have hj : 0 < coeffWeight P r j := by
    have hlead : 0 < coeffWeight P r P.natDegree :=
      mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP)) (pow_pos hr _)
    exact hlead.trans_le (h.maximal _)
  have hdom (i : ℕ) : r * coeffWeight P r i < ‖a‖ * coeffWeight P r j :=
    (mul_le_mul_of_nonneg_left (h.maximal i) hr.le).trans_lt (mul_lt_mul_of_pos_right ha hj)
  have hpeak : coeffWeight ((X - C a) * P) r j = ‖a‖ * coeffWeight P r j := by
    cases j with
    | zero => exact coeffWeight_linear_zero P r a
    | succ j =>
      exact ((coeffWeight_linear_succ P hr a j).2 (hdom j).ne).trans (max_eq_right (hdom j).le)
  constructor
  · intro i
    rw [hpeak]
    cases i with
    | zero =>
      rw [coeffWeight_linear_zero]
      exact mul_le_mul_of_nonneg_left (h.maximal _) (norm_nonneg _)
    | succ i =>
      exact (coeffWeight_linear_succ P hr a i).1.trans
        (max_le (hdom i).le (mul_le_mul_of_nonneg_left (h.maximal _) (norm_nonneg _)))
  · intro i hi
    rw [hpeak]
    cases i with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ i =>
      exact (coeffWeight_linear_succ P hr a i).1.trans_lt
        (max_lt (hdom i) (mul_lt_mul_of_pos_left (h.strict _ hi) (hr.trans ha)))

/-- For a nonzero scalar times a product of linear factors, the last maximizing index is
the number of factors whose roots lie in the closed disk, with repetitions counted. -/
theorem isLast_linearProduct {c : K} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r) (s : Multiset K) :
    IsLast (C c * (s.map fun a => X - C a).prod) r
      (s.filter fun a => ‖a‖ ≤ r).card := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.filter_zero,
      Multiset.card_zero]
    constructor
    · intro i
      cases i with
      | zero => exact le_rfl
      | succ i => simp [coeffWeight]
    · intro i hi
      cases i with
      | zero => exact (Nat.lt_irrefl _ hi).elim
      | succ i => simpa [coeffWeight] using (norm_pos_iff.mpr hc)
  | cons a s ih =>
    have hmul : C c * ((a ::ₘ s).map fun b => X - C b).prod =
        (X - C a) * (C c * (s.map fun b => X - C b).prod) := by
      rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    rw [hmul]
    by_cases ha : ‖a‖ ≤ r
    · rw [Multiset.filter_cons_of_pos (p := fun b : K => ‖b‖ ≤ r) s ha, Multiset.card_cons]
      exact isLast_linear_inside hr ih ha
    · rw [Multiset.filter_cons_of_neg (p := fun b : K => ‖b‖ ≤ r) s ha]
      have hP : C c * (s.map fun b => X - C b).prod ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr hc) (monic_multisetProd_X_sub_C s).ne_zero
      exact isLast_linear_outside hP hr ih (lt_of_not_ge ha)

/-- For a nonzero split polynomial, the number of roots of norm at most `r`, counted
with multiplicity, is the largest index attaining the maximum weighted coefficient size.
Every larger index has strictly smaller size. -/
theorem isLast_roots_closedDisk {P : K[X]} (hP : P ≠ 0)
    (hsplit : P.roots.card = P.natDegree) {r : ℝ} (hr : 0 < r) :
    IsLast P r (P.roots.filter fun a => ‖a‖ ≤ r).card := by
  have h := isLast_linearProduct (leadingCoeff_ne_zero.mpr hP) hr P.roots
  rwa [C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit] at h

end LocalFewnomial.GaussRoots
