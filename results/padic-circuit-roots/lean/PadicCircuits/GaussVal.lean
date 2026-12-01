import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Group.Ultra

/-! The weighted polynomial Gauss norm as a valuation of the rational function field. -/

noncomputable section
open Polynomial
open scoped NNReal nonZeroDivisors

namespace LocalFewnomial.Gauss

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem norm_na : IsNonarchimedean (NormedField.toAbsoluteValue K) :=
  IsUltrametricDist.norm_add_le_max

def polyVal (r : ℝ) (hr : 0 < r) : Valuation K[X] ℝ≥0 where
  toFun f := ⟨f.gaussNorm (NormedField.toAbsoluteValue K) r,
    f.gaussNorm_nonneg _ hr.le⟩
  map_zero' := by
    apply NNReal.eq
    exact Polynomial.gaussNorm_zero (NormedField.toAbsoluteValue K) r
  map_one' := by
    apply NNReal.eq
    change (1 : K[X]).gaussNorm _ r = 1
    rw [← map_one (Polynomial.C : K →+* K[X]), Polynomial.gaussNorm_C, map_one]
  map_mul' f g := by
    apply NNReal.eq
    exact Polynomial.gaussNorm_mul norm_na hr f g
  map_add_le_max' f g := Polynomial.isNonarchimedean_gaussNorm _ norm_na hr.le f g

private theorem regular (r : ℝ) (hr : 0 < r) :
    nonZeroDivisors K[X] ≤ (polyVal (K := K) r hr).supp.primeCompl := by
  intro f hf
  change polyVal r hr f ≠ 0
  intro h
  have he := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  change f.gaussNorm (NormedField.toAbsoluteValue K) r = 0 at he
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hf)
    ((f.gaussNorm_eq_zero_iff _ (fun a ha => (norm_eq_zero.mp ha)) hr).mp he)

def ratVal (r : ℝ) (hr : 0 < r) : Valuation (RatFunc K) ℝ≥0 :=
  (polyVal (K := K) r hr).extendToLocalization (regular (K := K) r hr) (RatFunc K)

@[simp] theorem ratVal_poly (r : ℝ) (hr : 0 < r) (f : K[X]) :
    ratVal r hr (algebraMap K[X] (RatFunc K) f) = polyVal r hr f :=
  Valuation.extendToLocalization_apply_map_apply (polyVal r hr) (regular r hr) (RatFunc K) f

@[simp] theorem ratVal_C (r : ℝ) (hr : 0 < r) (a : K) :
    ratVal r hr (RatFunc.C a) = ‖a‖₊ := by
  rw [← RatFunc.algebraMap_C, ratVal_poly]
  apply NNReal.eq
  exact Polynomial.gaussNorm_C _ _ _

@[simp] theorem ratVal_X (r : ℝ) (hr : 0 < r) :
    ratVal (K := K) r hr RatFunc.X = ⟨r, hr.le⟩ := by
  rw [← RatFunc.algebraMap_X, ratVal_poly]
  apply NNReal.eq
  change Polynomial.gaussNorm (NormedField.toAbsoluteValue K) r X = r
  rw [← Polynomial.monomial_one_one_eq_X, Polynomial.gaussNorm_monomial, map_one, pow_one, one_mul]


/-- A single Laurent coefficient gives a lower bound at every positive Gauss radius.
The signed degrees may be negative and must be distinct only on the chosen support. -/
theorem laurent_coeff_le {ι : Type*} (s : Finset ι) (d : ι → ℤ) (a : ι → K)
    (hinj : Set.InjOn d (s : Set ι)) (r : ℝ≥0) (hr : 0 < r)
    (j : ι) (hj : j ∈ s) :
    ‖a j‖₊ * r ^ d j ≤ ratVal (r : ℝ) (NNReal.coe_pos.mpr hr) (∑ i ∈ s, RatFunc.C (a i) * RatFunc.X ^ d i) := by
  classical
  let N := s.sup fun i => (-(d i)).toNat
  have hshift (i : ι) (hi : i ∈ s) : 0 ≤ d i + (N : ℤ) := by
    have : (-(d i)).toNat ≤ N := Finset.le_sup (f := fun b => (-(d b)).toNat) hi
    omega
  let deg (i : ι) := (d i + (N : ℤ)).toNat
  have hdeg (i : ι) (hi : i ∈ s) : (deg i : ℤ) = d i + N :=
    Int.toNat_of_nonneg (hshift i hi)
  let P : K[X] := ∑ i ∈ s, Polynomial.monomial (deg i) (a i)
  have hcoeff : P.coeff (deg j) = a j := by
    change (∑ i ∈ s, Polynomial.monomial (deg i) (a i)).coeff (deg j) = a j
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro i hi hij
      have hd : deg i ≠ deg j := by
        intro he
        apply hij
        apply hinj hi hj
        have h₁ := hdeg i hi
        have h₂ := hdeg j hj
        omega
      simp [Polynomial.coeff_monomial, hd]
  have heq : algebraMap K[X] (RatFunc K) P =
      (∑ i ∈ s, RatFunc.C (a i) * RatFunc.X ^ d i) * RatFunc.X ^ N := by
    dsimp only [P]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [RatFunc.algebraMap_monomial, mul_assoc, ← zpow_natCast RatFunc.X N,
      ← zpow_add₀ RatFunc.X_ne_zero, ← hdeg i hi, zpow_natCast]
  have hbound : ‖a j‖₊ * r ^ deg j ≤ polyVal (r : ℝ) (NNReal.coe_pos.mpr hr) P := by
    change ‖a j‖ * (r : ℝ) ^ deg j ≤ P.gaussNorm (NormedField.toAbsoluteValue K) (r : ℝ)
    simpa only [hcoeff, NormedField.toAbsoluteValue_apply] using
      P.le_gaussNorm (NormedField.toAbsoluteValue K) r.coe_nonneg (deg j)
  have hrX : ratVal (K := K) (r : ℝ) (NNReal.coe_pos.mpr hr) RatFunc.X = r := ratVal_X _ _
  rw [← ratVal_poly (K := K) (r : ℝ) (NNReal.coe_pos.mpr hr) P, heq, map_mul, map_pow, hrX] at hbound
  apply (le_of_mul_le_mul_right (a := r ^ N) _ (pow_pos hr N))
  convert hbound using 1
  rw [mul_assoc, ← zpow_natCast r N, ← zpow_add₀ hr.ne', ← hdeg j hj, zpow_natCast]


/-- An upper bound on all Laurent terms bounds their sum at the same radius. -/
theorem laurent_le {ι : Type*} (s : Finset ι) (d : ι → ℤ) (a : ι → K)
    (r : ℝ≥0) (hr : 0 < r) {A : ℝ≥0} (hA : ∀ i ∈ s, ‖a i‖₊ * r ^ d i ≤ A) :
    ratVal (r : ℝ) (NNReal.coe_pos.mpr hr) (∑ i ∈ s, RatFunc.C (a i) * RatFunc.X ^ d i) ≤ A := by
  apply Valuation.map_sum_le
  intro i hi
  have hX : ratVal (K := K) (r : ℝ) (NNReal.coe_pos.mpr hr) RatFunc.X = r := ratVal_X _ _
  rw [map_mul, map_zpow₀, ratVal_C, hX]
  exact hA i hi

/-- Even when the center lies on the circle, the Gauss norm of the linear factor is
the maximum of the radius and the norm of the center. -/
theorem polyVal_X_sub_C (r : ℝ≥0) (hr : 0 < r) (a : K) :
    polyVal (r : ℝ) (NNReal.coe_pos.mpr hr) (X - C a) = max r ‖a‖₊ := by
  let v := polyVal (K := K) (r : ℝ) (NNReal.coe_pos.mpr hr)
  have hX : v X = r := by
    rw [← ratVal_poly (K := K) (r : ℝ) (NNReal.coe_pos.mpr hr) X, RatFunc.algebraMap_X]
    exact ratVal_X _ _
  have hC : v (C a) = ‖a‖₊ := by
    rw [← ratVal_poly (K := K) (r : ℝ) (NNReal.coe_pos.mpr hr) (C a), RatFunc.algebraMap_C, ratVal_C]
  change v (X - C a) = max r ‖a‖₊
  apply le_antisymm
  · simpa only [hX, hC] using v.map_sub X (C a)
  · apply max_le
    · change (r : ℝ) ≤ (X - C a).gaussNorm (NormedField.toAbsoluteValue K) (r : ℝ)
      have hb := (X - C a).le_gaussNorm (NormedField.toAbsoluteValue K) r.coe_nonneg 1
      simp [coeff_sub, coeff_X] at hb
      exact hb
    · change ‖a‖ ≤ (X - C a).gaussNorm (NormedField.toAbsoluteValue K) (r : ℝ)
      have hb := (X - C a).le_gaussNorm (NormedField.toAbsoluteValue K) r.coe_nonneg 0
      simp [coeff_sub, coeff_X, coeff_C, NormedField.toAbsoluteValue_apply] at hb
      exact hb

/-- The Gauss norm of a split polynomial, including multiplicities and boundary roots. -/
theorem polyVal_roots (P : K[X]) (hs : P.roots.card = P.natDegree)
    (r : ℝ≥0) (hr : 0 < r) :
    polyVal (r : ℝ) (NNReal.coe_pos.mpr hr) P =
      ‖P.leadingCoeff‖₊ * (P.roots.map (fun a => max r ‖a‖₊)).prod := by
  let v := polyVal (K := K) (r : ℝ) (NNReal.coe_pos.mpr hr)
  have hC : v (C P.leadingCoeff) = ‖P.leadingCoeff‖₊ := by
    rw [← ratVal_poly (K := K) (r : ℝ) (NNReal.coe_pos.mpr hr) (C _), RatFunc.algebraMap_C, ratVal_C]
  have hprod (s : Multiset K) :
      v ((s.map fun a => X - C a).prod) = (s.map fun a => max r ‖a‖₊).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, ih]
      rw [show v (X - C a) = max r ‖a‖₊ from polyVal_X_sub_C r hr a]
  change v P = _
  calc
    v P = v (C P.leadingCoeff * (P.roots.map fun a => X - C a).prod) :=
      congrArg v (C_leadingCoeff_mul_prod_multiset_X_sub_C hs).symm
    _ = _ := by rw [map_mul, hC, hprod]

/-- Isometric extension of coefficients preserves the Gauss norm at all positive radii. -/
theorem polyVal_map {F : Type*} [NormedField F] [IsUltrametricDist F]
    (f : K →+* F) (hf : ∀ x, ‖f x‖ = ‖x‖) (P : K[X])
    (r : ℝ) (hr : 0 < r) : polyVal r hr (P.map f) = polyVal r hr P := by
  apply NNReal.eq
  change (P.map f).gaussNorm (NormedField.toAbsoluteValue F) r =
    P.gaussNorm (NormedField.toAbsoluteValue K) r
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (P.map f).exists_eq_gaussNorm (NormedField.toAbsoluteValue F) r
    rw [hi, coeff_map, NormedField.toAbsoluteValue_apply, hf]
    exact P.le_gaussNorm (NormedField.toAbsoluteValue K) hr.le i
  · obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm (NormedField.toAbsoluteValue K) r
    rw [hi, NormedField.toAbsoluteValue_apply, ← hf, ← coeff_map]
    exact (P.map f).le_gaussNorm (NormedField.toAbsoluteValue F) hr.le i

end LocalFewnomial.Gauss
