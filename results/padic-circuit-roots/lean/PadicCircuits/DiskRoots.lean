import PadicCircuits.GaussRoots
import PadicCircuits.DiskIndex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Padics.Complex

/-! The enlarged closed-disk derivative bound over the p-adic algebraic closure. -/

namespace LocalFewnomial

open Polynomial GaussRoots

private theorem padicCoeffWeight_map {p : ℕ} [Fact p.Prime]
    (H : Polynomial ℚ_[p]) (r : ℝ) (i : ℕ) :
    coeffWeight (H.map (algebraMap ℚ_[p] (PadicAlgCl p))) r i =
      ‖H.coeff i‖ * r ^ i := by
  rw [coeffWeight, coeff_map]
  exact congrArg (fun x : ℝ => x * r ^ i) (PadicAlgCl.norm_extends p (H.coeff i))

/-- The number of roots in the closed unit disk, with multiplicity, is at most
sixteen plus twice the number of derivative roots in the closed disk of radius `√p`. -/
theorem roots_closedDisk_le_of_derivative {p : ℕ} [hp : Fact p.Prime]
    (H : Polynomial ℚ_[p]) (hnonconstant : 0 < H.natDegree) :
    ((H.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.filter fun a => ‖a‖ ≤ (1 : ℝ)).card ≤
      16 + 2 * ((H.derivative.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.filter
        fun a => ‖a‖ ≤ Real.sqrt (p : ℝ)).card := by
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  let ρ := Real.sqrt (p : ℝ)
  let K := ((H.map f).roots.filter fun a => ‖a‖ ≤ (1 : ℝ)).card
  let J := ((H.derivative.map f).roots.filter fun a => ‖a‖ ≤ ρ).card
  change K ≤ 16 + 2 * J
  by_cases hK : K = 0
  · simp [hK]
  have hρ : 1 < ρ := by
    have hp₁ : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    simpa only [ρ, Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hp₁
  have hρsq : ρ ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hH : H ≠ 0 := by
    rintro rfl
    simp at hnonconstant
  have hD : H.derivative ≠ 0 := derivative_ne_zero.mpr hnonconstant.ne'
  have hmain : IsLast (H.map f) 1 K :=
    isLast_roots_closedDisk ((Polynomial.map_ne_zero_iff f.injective).mpr hH)
      IsAlgClosed.card_roots_eq_natDegree zero_lt_one
  have hderiv : IsLast (H.derivative.map f) ρ J :=
    isLast_roots_closedDisk ((Polynomial.map_ne_zero_iff f.injective).mpr hD)
      IsAlgClosed.card_roots_eq_natDegree (zero_lt_one.trans hρ)
  have hmax (i : ℕ) : ‖H.coeff i‖ ≤ ‖H.coeff K‖ := by
    simpa only [f, padicCoeffWeight_map, one_pow, mul_one] using hmain.maximal i
  have hcoeff : H.coeff K ≠ 0 := by
    have hstrict : ‖H.coeff (K + 1)‖ < ‖H.coeff K‖ := by
      simpa only [f, padicCoeffWeight_map, one_pow, mul_one] using
        hmain.strict (K + 1) (Nat.lt_succ_self K)
    exact norm_pos_iff.mp ((norm_nonneg _).trans_lt hstrict)
  apply polynomial_index_le_of_derivative H K J ρ hnonconstant hρ hρsq
    (Nat.one_le_iff_ne_zero.mpr hK) hcoeff hmax
  intro i
  simpa only [f, padicCoeffWeight_map] using hderiv.maximal i


private theorem card_roots_translate {p : ℕ} [Fact p.Prime]
    (H : Polynomial ℚ_[p]) (c : ℚ_[p]) (r : ℝ) :
    (((H.comp (X + C c)).map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.filter
      fun a => ‖a‖ ≤ r).card =
    ((H.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.filter
      fun a => ‖a - (c : PadicAlgCl p)‖ ≤ r).card := by
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  have hroots : ((H.map f).comp (X + C (f c))).roots =
      (H.map f).roots.map (fun a => a - f c) := by
    simpa only [map_one, one_mul, Ring.inverse_one] using
      roots_comp_C_mul_X_add_C (H.map f) 1 (f c) isUnit_one
  simp only [f] at hroots
  simp only [map_comp, Polynomial.map_add, map_X, map_C, hroots, Multiset.filter_map,
    Multiset.card_map, Function.comp_def]

/-- The enlarged closed-disk derivative bound about any center in `ℚ_[p]`. -/
theorem roots_closedDisk_center_le_of_derivative {p : ℕ} [Fact p.Prime]
    (H : Polynomial ℚ_[p]) (hnonconstant : 0 < H.natDegree) (c : ℚ_[p]) :
    ((H.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.filter
      fun a => ‖a - (c : PadicAlgCl p)‖ ≤ (1 : ℝ)).card ≤
      16 + 2 * ((H.derivative.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.filter
        fun a => ‖a - (c : PadicAlgCl p)‖ ≤ Real.sqrt (p : ℝ)).card := by
  have hdeg : 0 < (H.comp (X + C c)).natDegree := by
    rwa [natDegree_comp, natDegree_X_add_C, mul_one]
  have h := roots_closedDisk_le_of_derivative (H.comp (X + C c)) hdeg
  rwa [derivative_comp, derivative_X_add_C, one_mul, card_roots_translate,
    card_roots_translate] at h

end LocalFewnomial
