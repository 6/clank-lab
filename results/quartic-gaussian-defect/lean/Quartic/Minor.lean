import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing

/-!
# From modular minors to simultaneous generic rank

The entries are integer polynomials in parameter coordinates. The modular
witness evaluates a selected submatrix entrywise at an integer point.
-/

namespace QuarticMinor

variable {σ m n r ι : Type*}

/-- Integer coefficients and coordinates reduced modulo `p`. -/
def specialize (p : ℕ) (point : σ → ℤ) : MvPolynomial σ ℤ →+* ZMod p :=
  MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) fun i => (point i : ZMod p)

/-- The field of rational functions in the same parameter coordinates. -/
abbrev RationalFunctions (σ : Type*) := FractionRing (MvPolynomial σ ℚ)

/-- View an integer polynomial in the characteristic-zero rational function field. -/
noncomputable def toRationalFunctions : MvPolynomial σ ℤ →+* RationalFunctions σ :=
  (algebraMap (MvPolynomial σ ℚ) (RationalFunctions σ)).comp
    (MvPolynomial.map (Int.castRingHom ℚ))

private theorem intToRat_injective :
    Function.Injective (MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)) :=
  MvPolynomial.map_injective _ Int.cast_injective

private theorem toRationalFunctions_injective :
    Function.Injective (toRationalFunctions (σ := σ)) :=
  (IsFractionRing.injective (MvPolynomial σ ℚ) (RationalFunctions σ)).comp
    intToRat_injective

variable [Fintype r] [DecidableEq r]

/-- A modular witness for the actual selected entries certifies a nonzero determinant. -/
theorem det_ne_zero_of_specialization (A : Matrix m n (MvPolynomial σ ℤ))
    (rows : r ↪ m) (cols : r ↪ n) (p : ℕ) (point : σ → ℤ)
    (h : ((specialize p point).mapMatrix (A.submatrix rows cols)).det ≠ 0) :
    (A.submatrix rows cols).det ≠ 0 := by
  intro hz
  apply h
  rw [← RingHom.map_det, hz, map_zero]

/-- The same selected minor has full rank and bounds the rank of the entire matrix. -/
theorem rank_of_specialized_minor [Fintype m] [Fintype n]
    (A : Matrix m n (MvPolynomial σ ℤ))
    (rows : r ↪ m) (cols : r ↪ n) (p : ℕ) (point : σ → ℤ)
    (h : ((specialize p point).mapMatrix (A.submatrix rows cols)).det ≠ 0) :
    ((A.map toRationalFunctions).submatrix rows cols).rank = Fintype.card r ∧
      Fintype.card r ≤ (A.map toRationalFunctions).rank := by
  have hdet : ((A.map toRationalFunctions).submatrix rows cols).det ≠ 0 := by
    change (toRationalFunctions.mapMatrix (A.submatrix rows cols)).det ≠ 0
    rw [← RingHom.map_det]
    simpa only [map_zero] using
      toRationalFunctions_injective.ne (det_ne_zero_of_specialization A rows cols p point h)
  have hr := Matrix.rank_of_det_ne_zero hdet
  exact ⟨hr, hr ▸ Matrix.rank_submatrix_le _ rows cols⟩

/-- Selected square minors in a common parameter ring can have different orders,
different modular points, and different primes. The determinant product cuts out
their simultaneous nonvanishing by a single polynomial. -/
theorem prod_det_ne_zero_of_specializations (s : Finset ι) (order : ι → ℕ)
    (minor : (i : ι) → Matrix (Fin (order i)) (Fin (order i)) (MvPolynomial σ ℤ))
    (witness : ∀ i ∈ s, ∃ (p : ℕ) (point : σ → ℤ), p.Prime ∧
      ((specialize p point).mapMatrix (minor i)).det ≠ 0) :
    (∏ i ∈ s, (minor i).det) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  obtain ⟨p, point, _, h⟩ := witness i hi
  exact det_ne_zero_of_specialization (minor i) (Function.Embedding.refl _)
    (Function.Embedding.refl _) p point h

/-- In particular all finitely many conditions hold at one rational point. -/
theorem exists_simultaneous_specialization (s : Finset ι) (order : ι → ℕ)
    (minor : (i : ι) → Matrix (Fin (order i)) (Fin (order i)) (MvPolynomial σ ℤ))
    (witness : ∀ i ∈ s, ∃ (p : ℕ) (point : σ → ℤ), p.Prime ∧
      ((specialize p point).mapMatrix (minor i)).det ≠ 0) :
    ∃ point : σ → ℚ, ∀ i ∈ s,
      ((MvPolynomial.eval₂Hom (Int.castRingHom ℚ) point).mapMatrix (minor i)).det ≠ 0 := by
  classical
  let f := MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)
  let product := ∏ i ∈ s, (minor i).det
  have hprod : f product ≠ 0 := by
    simpa only [map_zero] using
      intToRat_injective.ne (prod_det_ne_zero_of_specializations s order minor witness)
  have hpoint : ∃ point : σ → ℚ, MvPolynomial.eval point (f product) ≠ 0 := by
    by_contra! hz
    apply hprod
    apply MvPolynomial.funext
    intro point
    simpa only [map_zero] using hz point
  obtain ⟨point, hpoint⟩ := hpoint
  let e := MvPolynomial.eval₂Hom (Int.castRingHom ℚ) point
  have heval : MvPolynomial.eval point (f product) = e product := by
    exact MvPolynomial.eval_map _ _ _
  rw [heval, show e product = ∏ i ∈ s, e (minor i).det from map_prod e _ _] at hpoint
  exact ⟨point, fun i hi => by
    rw [← RingHom.map_det]
    exact Finset.prod_ne_zero_iff.mp hpoint i hi⟩

end QuarticMinor
