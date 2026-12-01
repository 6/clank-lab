import PadicCircuits.CriticalNumerator
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.NumberTheory.Padics.Complex

/-! The polynomial Wronskian of the master function and its roots away from the centers. -/

noncomputable section

namespace LocalFewnomial

open Polynomial

variable {p m : ℕ} [Fact p.Prime]

private def masterPowerProduct (A : Fin m → ℚ_[p]) (n : Fin m → ℕ) : ℚ_[p][X] :=
  ∏ i, (X - C (A i)) ^ n i

/-- Numerator of the master function. -/
def masterNumerator (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (c : ℚ_[p]) : ℚ_[p][X] :=
  C c * masterPowerProduct A (fun i ↦ (e i).toNat)

/-- Denominator of the master function. -/
def masterDenominator (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) : ℚ_[p][X] :=
  masterPowerProduct A (fun i ↦ (-e i).toNat)

/-- The numerator given by the quotient rule. -/
def masterWronskian (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (c : ℚ_[p]) : ℚ_[p][X] :=
  (masterNumerator A e c).derivative * masterDenominator A e -
    masterNumerator A e c * (masterDenominator A e).derivative

private theorem masterPowerProduct_ne_zero (A : Fin m → ℚ_[p]) (n : Fin m → ℕ) :
    masterPowerProduct A n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero (A i))

theorem masterNumerator_ne_zero (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) {c : ℚ_[p]}
    (hc : c ≠ 0) : masterNumerator A e c ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr hc) (masterPowerProduct_ne_zero A _)

theorem masterDenominator_ne_zero (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) :
    masterDenominator A e ≠ 0 :=
  masterPowerProduct_ne_zero A _

private theorem derivative_linear_pow_mul (a : ℚ_[p]) (n : ℕ) :
    (((X - C a) ^ n).derivative) * (X - C a) = (X - C a) ^ n * C (n : ℚ_[p]) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one, pow_succ, Nat.cast_succ]
    ac_rfl

private theorem derivative_powerProduct_mul_criticalDenominator
    (A : Fin m → ℚ_[p]) (n : Fin m → ℕ) :
    (masterPowerProduct A n).derivative * criticalDenominator A =
      masterPowerProduct A n * criticalNumerator A (fun i ↦ (n i : ℤ)) := by
  classical
  let L (i : Fin m) : ℚ_[p][X] := X - C (A i)
  unfold masterPowerProduct criticalDenominator criticalNumerator
  simp only [Int.cast_natCast]
  rw [derivative_prod_finset, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change _ * (∏ j, L j) = (∏ j, L j ^ n j) * (C (n i : ℚ_[p]) * ∏ j ∈ _, L j)
  rw [← Finset.mul_prod_erase _ L hi,
    ← Finset.mul_prod_erase _ (fun j ↦ L j ^ n j) hi]
  calc
    _ = ((L i ^ n i).derivative * L i) * (∏ j ∈ Finset.univ.erase i, L j ^ n j) *
        (∏ j ∈ Finset.univ.erase i, L j) := by ac_rfl
    _ = _ := by rw [derivative_linear_pow_mul]; ac_rfl

private theorem criticalNumerator_toNat_sub (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) :
    criticalNumerator A (fun i ↦ ((e i).toNat : ℤ)) -
      criticalNumerator A (fun i ↦ ((-e i).toNat : ℤ)) = criticalNumerator A e := by
  classical
  simp only [criticalNumerator, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_mul, ← map_sub, ← Int.cast_sub, Int.toNat_sub_toNat_neg]

/-- Clearing the logarithmic derivative's center factors gives the critical numerator. -/
theorem masterWronskian_mul_criticalDenominator
    (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (c : ℚ_[p]) :
    masterWronskian A e c * criticalDenominator A =
      masterNumerator A e c * masterDenominator A e * criticalNumerator A e := by
  let U := masterPowerProduct A (fun i ↦ (e i).toNat)
  let V := masterDenominator A e
  let Q := criticalDenominator A
  have hU : U.derivative * Q = U * criticalNumerator A (fun i ↦ ((e i).toNat : ℤ)) :=
    derivative_powerProduct_mul_criticalDenominator A _
  have hV : V.derivative * Q = V * criticalNumerator A (fun i ↦ ((-e i).toNat : ℤ)) :=
    derivative_powerProduct_mul_criticalDenominator A _
  unfold masterWronskian masterNumerator
  change (((C c * U).derivative * V) - C c * U * V.derivative) * Q = _
  simp only [derivative_mul, derivative_C, zero_mul, zero_add]
  calc
    _ = C c * (U.derivative * Q) * V - C c * U * (V.derivative * Q) := by ring
    _ = _ := by rw [hU, hV, ← criticalNumerator_toNat_sub A e]; ring

theorem masterWronskian_ne_zero (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) {c : ℚ_[p]}
    (hc : c ≠ 0) (hA : Function.Injective A) (he : ∃ i, e i ≠ 0) :
    masterWronskian A e c ≠ 0 := by
  intro hW
  have h := masterWronskian_mul_criticalDenominator A e c
  rw [hW, zero_mul] at h
  exact (mul_ne_zero (mul_ne_zero (masterNumerator_ne_zero A e hc)
    (masterDenominator_ne_zero A e)) (criticalNumerator_ne_zero A e hA he)) h.symm

private theorem eval₂_masterPowerProduct {K : Type*} [Field K] (f : ℚ_[p] →+* K)
    (A : Fin m → ℚ_[p]) (n : Fin m → ℕ) (u : K) :
    (masterPowerProduct A n).eval₂ f u = ∏ i, (u - f (A i)) ^ n i := by
  simp only [masterPowerProduct, eval₂_finsetProd, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]

/-- Off the centers, evaluating the polynomial quotient recovers the integer powers. -/
theorem eval₂_masterNumerator_div_masterDenominator {K : Type*} [Field K]
    (f : ℚ_[p] →+* K) (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (c : ℚ_[p]) (u : K)
    (hu : ∀ i, u ≠ f (A i)) :
    (masterNumerator A e c).eval₂ f u / (masterDenominator A e).eval₂ f u =
      f c * ∏ i, (u - f (A i)) ^ e i := by
  rw [masterNumerator, masterDenominator, eval₂_mul, eval₂_C, eval₂_masterPowerProduct,
    eval₂_masterPowerProduct, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [← zpow_natCast, ← zpow_sub₀ (sub_ne_zero.mpr (hu i)), Int.toNat_sub_toNat_neg]

theorem eval_masterNumerator_div_masterDenominator
    (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (c u : ℚ_[p]) (hu : ∀ i, u ≠ A i) :
    (masterNumerator A e c).eval u / (masterDenominator A e).eval u =
      c * ∏ i, (u - A i) ^ e i := by
  simpa only [eval₂_id, RingHom.id_apply] using
    eval₂_masterNumerator_div_masterDenominator (RingHom.id _) A e c u hu

private theorem roots_filter_eq_zero {K : Type*} [Field K] (f : ℚ_[p] →+* K)
    (F : ℚ_[p][X]) (hF : F ≠ 0) (s : Set K) [DecidablePred (· ∈ s)]
    (h : ∀ u ∈ s, F.eval₂ f u ≠ 0) :
    (F.map f).roots.filter (· ∈ s) = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro u hu hus
  exact h u hus (by
    rw [← eval_map]
    exact (mem_roots (map_ne_zero hF)).mp hu)

/-- The Wronskian and the critical numerator have the same roots with multiplicity
on any set disjoint from the centers. -/
theorem masterWronskian_roots_filter_eq_criticalNumerator
    (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) {c : ℚ_[p]} (hc : c ≠ 0)
    (hA : Function.Injective A) (he : ∃ i, e i ≠ 0)
    (s : Set (PadicAlgCl p)) [DecidablePred (· ∈ s)]
    (hs : ∀ u ∈ s, ∀ i, u ≠ algebraMap ℚ_[p] (PadicAlgCl p) (A i)) :
    ((masterWronskian A e c).map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.filter (· ∈ s) =
      ((criticalNumerator A e).map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.filter (· ∈ s) := by
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  have hP := masterNumerator_ne_zero A e hc
  have hD := masterDenominator_ne_zero A e
  have hQ := criticalDenominator_ne_zero A
  have hW := masterWronskian_ne_zero A e hc hA he
  have hN := criticalNumerator_ne_zero A e hA he
  have hprod (u : PadicAlgCl p) (hu : u ∈ s) (n : Fin m → ℕ) :
      (masterPowerProduct A n).eval₂ f u ≠ 0 := by
    rw [eval₂_masterPowerProduct]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hs u hu i))
  have hPf := roots_filter_eq_zero f _ hP s fun u hu ↦ by
    rw [masterNumerator, eval₂_mul, eval₂_C]
    exact mul_ne_zero ((_root_.map_ne_zero f).mpr hc) (hprod u hu _)
  have hDf := roots_filter_eq_zero f _ hD s fun u hu ↦ hprod u hu _
  have hQf := roots_filter_eq_zero f _ hQ s fun u hu ↦ by
    simp only [criticalDenominator, eval₂_finsetProd, eval₂_sub, eval₂_X, eval₂_C]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hs u hu i)
  have h := congrArg (fun F : ℚ_[p][X] ↦ (F.map f).roots.filter (· ∈ s))
    (masterWronskian_mul_criticalDenominator A e c)
  simp only [Polynomial.map_mul, roots_mul (mul_ne_zero (map_ne_zero hW) (map_ne_zero hQ)),
    roots_mul (mul_ne_zero (mul_ne_zero (map_ne_zero hP) (map_ne_zero hD)) (map_ne_zero hN)),
    roots_mul (mul_ne_zero (map_ne_zero hP) (map_ne_zero hD)), Multiset.filter_add,
    hPf, hDf, hQf, add_zero, zero_add] at h
  exact h

end LocalFewnomial
