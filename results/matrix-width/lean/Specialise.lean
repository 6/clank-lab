import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Specialising a generic matrix identity at a point

`R = MvPolynomial σ ℂ`, `L = FractionRing R`. From separability of `p` over `L`,
`aeval A p = 0` and `charpoly A = p ^ d` over `L`, we find, avoiding the zero set of
any given nonzero `f`, a complex point where all of these specialise.
Separability is transported by clearing the denominators of a Bezout identity
`a * p + b * p' = 1` over `L`.
-/

open Polynomial

namespace MatrixWidth.Specialise

/-- A ring hom applied entrywise commutes with evaluating a polynomial at a matrix. -/
theorem mapMatrix_aeval {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] (f : R →+* S) (A : Matrix n n R) (p : R[X]) :
    f.mapMatrix (aeval A p) = aeval (f.mapMatrix A) (p.map f) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  ext r i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.map_apply, apply_ite f]

/-- Clearing denominators in a Bezout identity for `p, p'` over the fraction field. -/
theorem exists_bezout_integral {R : Type*} [CommRing R] [IsDomain R] (p : R[X])
    (hsep : (p.map (algebraMap R (FractionRing R))).Separable) :
    ∃ c : R, c ≠ 0 ∧ ∃ a b : R[X], a * p + b * derivative p = C c := by
  obtain ⟨a, b, hab⟩ := hsep
  obtain ⟨ca, hca, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨cb, hcb, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  refine ⟨ca * cb, mul_ne_zero (nonZeroDivisors.ne_zero hca) (nonZeroDivisors.ne_zero hcb),
    C cb * IsLocalization.integerNormalization (nonZeroDivisors R) a,
    C ca * IsLocalization.integerNormalization (nonZeroDivisors R) b, ?_⟩
  apply Polynomial.map_injective (algebraMap R (FractionRing R)) (IsFractionRing.injective _ _)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, ← derivative_map,
    map_mul, Algebra.smul_def, Polynomial.algebraMap_apply]
  linear_combination (C (algebraMap R (FractionRing R) ca) *
    C (algebraMap R (FractionRing R) cb)) * hab

theorem specialise {σ : Type*} {n k d : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ))
    (p : Polynomial (MvPolynomial σ ℂ)) (hmon : p.Monic) (hdeg : p.natDegree = k)
    (hsep : (p.map (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)))).Separable)
    (hann : aeval ((algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))).mapMatrix A)
      (p.map (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)))) = 0)
    (hchar : ((algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))).mapMatrix A).charpoly
      = (p.map (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)))) ^ d)
    (f : MvPolynomial σ ℂ) (hf : f ≠ 0) :
    ∃ x : σ → ℂ, MvPolynomial.eval x f ≠ 0 ∧
      (p.map (MvPolynomial.eval x)).Monic ∧
      (p.map (MvPolynomial.eval x)).natDegree = k ∧
      (p.map (MvPolynomial.eval x)).Separable ∧
      aeval ((MvPolynomial.eval x).mapMatrix A) (p.map (MvPolynomial.eval x)) = 0 ∧
      ((MvPolynomial.eval x).mapMatrix A).charpoly = (p.map (MvPolynomial.eval x)) ^ d := by
  have hinj : Function.Injective
      (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))) :=
    IsFractionRing.injective _ _
  -- the identities hold already over `R`
  have hannR : aeval A p = 0 := by
    apply Matrix.map_injective hinj
    change (algebraMap _ _).mapMatrix _ = (algebraMap _ _).mapMatrix _
    rw [mapMatrix_aeval, hann, map_zero]
  have hcharR : A.charpoly = p ^ d := by
    apply Polynomial.map_injective _ hinj
    rw [Polynomial.map_pow, ← hchar, RingHom.mapMatrix_apply, Matrix.charpoly_map]
  obtain ⟨c, hc, a, b, hab⟩ := exists_bezout_integral p hsep
  -- a point avoiding the zero sets of `f` and `c`
  obtain ⟨x, hx⟩ : ∃ x : σ → ℂ, MvPolynomial.eval x (f * c) ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero hf hc (MvPolynomial.funext fun x => by simpa using h x)
  rw [map_mul] at hx
  have hfx : MvPolynomial.eval x f ≠ 0 := left_ne_zero_of_mul hx
  have hcx : MvPolynomial.eval x c ≠ 0 := right_ne_zero_of_mul hx
  set e := MvPolynomial.eval x
  refine ⟨x, hfx, hmon.map e, by rw [hmon.natDegree_map, hdeg], ?_, ?_, ?_⟩
  · -- separability from the specialised Bezout identity
    have h := congrArg (Polynomial.map e) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at h
    refine ⟨C (e c)⁻¹ * a.map e, C (e c)⁻¹ * b.map e, ?_⟩
    calc C (e c)⁻¹ * a.map e * p.map e + C (e c)⁻¹ * b.map e * derivative (p.map e)
        = C (e c)⁻¹ * (a.map e * p.map e + b.map e * derivative (p.map e)) := by ring
      _ = 1 := by rw [h, ← C_mul, inv_mul_cancel₀ hcx, C_1]
  · rw [← mapMatrix_aeval, hannR, map_zero]
  · rw [RingHom.mapMatrix_apply, Matrix.charpoly_map, hcharR, Polynomial.map_pow]

end MatrixWidth.Specialise
