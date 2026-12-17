import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum

namespace CharPower
open Polynomial Matrix

variable {L : Type*} [Field L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For commuting `x y` in an `L`-algebra, `aeval x p - aeval y p` is a
right multiple of `x - y`. -/
theorem aeval_sub_aeval_eq_mul {R : Type*} [Ring R] [Algebra L R] {x y : R}
    (h : Commute x y) (p : L[X]) :
    ∃ H : R, aeval x p - aeval y p = H * (x - y) := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1),
      p.coeff k • ∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i), ?_⟩
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, Commute.geom_sum₂_mul h, smul_sub]

/-- Converse Cayley–Hamilton: a polynomial annihilating `A` has its
`card ι`-th power divisible by the characteristic polynomial. -/
theorem charpoly_dvd_pow (A : Matrix ι ι L) (p : L[X]) (hp : aeval A p = 0) :
    A.charpoly ∣ p ^ Fintype.card ι := by
  have hc : Commute (scalar ι (X : L[X])) ((C : L →+* L[X]).mapMatrix A) :=
    scalar_commute _ (fun _ => Commute.all _ _) _
  obtain ⟨H, hH⟩ := aeval_sub_aeval_eq_mul hc p
  have h1 : aeval (scalar ι (X : L[X])) p = scalar ι p := by
    rw [show scalar ι (X : L[X]) = algebraMap L[X] (Matrix ι ι L[X]) X from rfl,
      aeval_algebraMap_apply, aeval_X_left_apply]
    rfl
  have h2 : aeval ((C : L →+* L[X]).mapMatrix A) p = 0 := by
    rw [show (C : L →+* L[X]).mapMatrix A = (Algebra.ofId L L[X]).mapMatrix A from rfl,
      aeval_algHom_apply, hp, map_zero]
  rw [h1, h2, sub_zero, ← charmatrix] at hH
  have h3 := congrArg det hH
  rw [det_mul, scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ] at h3
  exact ⟨det H, by rw [h3, charpoly, mul_comm]⟩

/-- Main statement. `A` is a matrix over a field `L` that is an `F`-algebra,
`m` is monic irreducible over `F` with `m(A) = 0`, and `χ` over `F` maps to
the characteristic polynomial of `A`. Then `χ = m ^ d` and
`card ι = m.natDegree * d`. No characteristic assumption is needed. -/
theorem charpoly_eq_pow {F : Type*} [Field F] [Algebra F L]
    (A : Matrix ι ι L) (m : F[X]) (hirr : Irreducible m) (hmon : m.Monic)
    (hA : aeval A m = 0) (χ : F[X]) (hχ : χ.map (algebraMap F L) = A.charpoly) :
    ∃ d : ℕ, χ = m ^ d ∧ Fintype.card ι = m.natDegree * d := by
  have hAL : aeval A (m.map (algebraMap F L)) = 0 := by
    rw [aeval_map_algebraMap, hA]
  have hdvd := charpoly_dvd_pow A _ hAL
  rw [← hχ, ← Polynomial.map_pow, map_dvd_map'] at hdvd
  have hχmon : χ.Monic := by
    rw [← monic_map_iff (f := algebraMap F L), hχ]
    exact charpoly_monic A
  obtain ⟨d, -, hd⟩ := (dvd_prime_pow hirr.prime _).1 hdvd
  have hχd : χ = m ^ d := eq_of_monic_of_associated hχmon (hmon.pow d) hd
  refine ⟨d, hχd, ?_⟩
  rw [← charpoly_natDegree_eq_dim A, ← hχ, natDegree_map, hχd, natDegree_pow, mul_comm]

/-- The same over `Fin n`, with `L` of characteristic zero. -/
theorem charpoly_eq_pow_fin {F : Type*} [Field F] [Algebra F L] [CharZero L] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) L) (m : F[X]) (hirr : Irreducible m) (hmon : m.Monic)
    (hA : aeval A m = 0) (χ : F[X]) (hχ : χ.map (algebraMap F L) = A.charpoly) :
    ∃ d : ℕ, χ = m ^ d ∧ n = m.natDegree * d := by
  simpa using charpoly_eq_pow A m hirr hmon hA χ hχ

end CharPower
