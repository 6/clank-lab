import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
A monic `d`-th root (over a field `L`) of a polynomial defined
over `R` is itself defined over `R`, when `R` is integrally closed in `L`.
-/

open Polynomial

namespace RootDescend

/-- General form: `R` integrally closed in the field `L` (this includes an
injective `algebraMap`). -/
theorem exists_map_eq_of_pow_eq_map_of_isIntegrallyClosedIn
    {R L : Type*} [CommRing R] [Field L] [Algebra R L] [IsIntegrallyClosedIn R L]
    {p : L[X]} (hp : p.Monic) {d : ℕ} (hd : 0 < d) {q : R[X]}
    (hq : p ^ d = q.map (algebraMap R L)) :
    ∃ r : R[X], r.map (algebraMap R L) = p := by
  have hinj : Function.Injective (algebraMap R L) :=
    IsIntegralClosure.algebraMap_injective R R L
  have hqm : q.Monic := Polynomial.monic_of_injective hinj (hq ▸ hp.pow d)
  have hdvd : p ∣ q.map (algebraMap R L) := hq ▸ dvd_pow_self p hd.ne'
  have hint := integralClosure.mem_lifts_of_monic_of_dvd_map L hqm hp hdvd
  have hlift : p ∈ lifts (algebraMap R L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [lifts_iff_coeff_lifts] at hint
    obtain ⟨⟨x, hx⟩, hxn⟩ := hint n
    have hi : IsIntegral R (p.coeff n) := by
      rw [← hxn]; exact hx
    exact (IsIntegrallyClosedIn.isIntegral_iff.mp hi)
  exact (mem_lifts p).mp hlift

/-- Special case for a fraction field: `R` an integrally closed domain and `L` its
fraction field, both `ℂ`-algebras. The `ℂ`-structure is not used. -/
theorem exists_map_eq_of_pow_eq_map
    {R L : Type*} [CommRing R] [IsDomain R] [Field L] [Algebra ℂ R] [Algebra ℂ L]
    [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L] [IsIntegrallyClosed R]
    (_hinj : Function.Injective (algebraMap R L))
    {p : L[X]} (hp : p.Monic) {d : ℕ} (hd : 0 < d) {q : R[X]}
    (hq : p ^ d = q.map (algebraMap R L)) :
    ∃ r : R[X], r.map (algebraMap R L) = p := by
  have : IsIntegrallyClosedIn R L :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mp inferInstance
  exact exists_map_eq_of_pow_eq_map_of_isIntegrallyClosedIn hp hd hq

/-- The case actually used: `R` a multivariate polynomial ring over `ℂ`. -/
theorem exists_map_eq_of_pow_eq_map_mvPolynomial
    {σ : Type*} {L : Type*} [Field L] [Algebra (MvPolynomial σ ℂ) L]
    [IsFractionRing (MvPolynomial σ ℂ) L]
    {p : L[X]} (hp : p.Monic) {d : ℕ} (hd : 0 < d) {q : (MvPolynomial σ ℂ)[X]}
    (hq : p ^ d = q.map (algebraMap (MvPolynomial σ ℂ) L)) :
    ∃ r : (MvPolynomial σ ℂ)[X], r.map (algebraMap (MvPolynomial σ ℂ) L) = p := by
  have : IsIntegrallyClosedIn (MvPolynomial σ ℂ) L :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mp inferInstance
  exact exists_map_eq_of_pow_eq_map_of_isIntegrallyClosedIn hp hd hq

end RootDescend

#print axioms RootDescend.exists_map_eq_of_pow_eq_map_of_isIntegrallyClosedIn
#print axioms RootDescend.exists_map_eq_of_pow_eq_map
#print axioms RootDescend.exists_map_eq_of_pow_eq_map_mvPolynomial
