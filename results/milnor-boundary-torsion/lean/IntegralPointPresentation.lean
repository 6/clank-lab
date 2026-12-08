import Mathlib.LinearAlgebra.Isomorphisms
import PointRelations

/-!
# The integral presentation at one incidence point

Coordinatewise reduction modulo the degree identifies the integral presentation
with relations (n e_i) and (m e_i-mathbf 1) with the cyclic-ring presentation
used in `PointRelations`.
-/

namespace BoundaryComparison

open LinearMap Submodule

variable {I : Type*}

/-- The `ℤ`-linear reduction on each coordinate. -/
def reducePointCoefficients (n : ℕ) : (I → ℤ) →ₗ[ℤ] (I → ZMod n) :=
  ({ toFun z i := (z i : ZMod n)
     map_zero' := by funext i; exact Int.cast_zero
     map_add' z w := by funext i; exact Int.cast_add (z i) (w i) } :
      (I → ℤ) →+ (I → ZMod n)).toIntLinearMap

@[simp]
theorem reducePointCoefficients_apply (n : ℕ) (z : I → ℤ) (i : I) :
    reducePointCoefficients n z i = (z i : ZMod n) := rfl

private theorem reducePointCoefficients_surjective (n : ℕ) :
    Function.Surjective (reducePointCoefficients (I := I) n) := by
  intro c
  choose z hz using fun i => ZMod.intCast_surjective (c i)
  exact ⟨z, funext hz⟩

variable [Fintype I]

private theorem reduce_pointRelations (n : ℕ) (z : I → ℤ) :
    reducePointCoefficients n (pointRelations z) =
      pointRelations (reducePointCoefficients n z) := by
  funext i
  change (((Fintype.card I : ℤ) * z i - ∑ j, z j : ℤ) : ZMod n) =
    (Fintype.card I : ZMod n) * reducePointCoefficients n z i -
      ∑ j, reducePointCoefficients n z j
  simp only [reducePointCoefficients_apply, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.cast_sum]

/-- The integral relation submodule from the columns (m e_i-mathbf 1) and
(n e_i), where (m=|I|). -/
def integralPointRelations (n : ℕ) : Submodule ℤ (I → ℤ) :=
  range (pointRelations : (I → ℤ) →ₗ[ℤ] (I → ℤ)) ⊔
    range ((n : ℤ) • (LinearMap.id : (I → ℤ) →ₗ[ℤ] (I → ℤ)))

/-- The point cokernel with cyclic coefficients, viewed as an abelian group. -/
abbrev CyclicPointCokernel (n : ℕ) (I : Type*) [Fintype I] :=
  (I → ZMod n) ⧸ range (pointRelations : (I → ZMod n) →ₗ[ZMod n] (I → ZMod n))

private def reducePointClass (n : ℕ) : (I → ℤ) →ₗ[ℤ] CyclicPointCokernel n I :=
  let quotientMap := (range (pointRelations : (I → ZMod n) →ₗ[ZMod n] (I → ZMod n))).mkQ
  quotientMap.toAddMonoidHom.toIntLinearMap.comp (reducePointCoefficients n)

private theorem reducePointClass_surjective (n : ℕ) :
    Function.Surjective (reducePointClass (I := I) n) :=
  (range (pointRelations : (I → ZMod n) →ₗ[ZMod n] (I → ZMod n))).mkQ_surjective.comp
    (reducePointCoefficients_surjective n)

private theorem reducePointClass_ker (n : ℕ) :
    ker (reducePointClass (I := I) n) = integralPointRelations n := by
  ext z
  change (Submodule.Quotient.mk (reducePointCoefficients n z) : CyclicPointCokernel n I) = 0 ↔
    z ∈ integralPointRelations n
  rw [Submodule.Quotient.mk_eq_zero, integralPointRelations, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := reducePointCoefficients_surjective n a
    have hd (i : I) : (n : ℤ) ∣ z i - pointRelations b i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ n, Int.cast_sub]
      change reducePointCoefficients n z i - reducePointCoefficients n (pointRelations b) i = 0
      rw [reduce_pointRelations, hb, ha, sub_self]
    choose w hw using hd
    refine ⟨pointRelations b, ⟨b, rfl⟩, _, ⟨w, rfl⟩, ?_⟩
    funext i
    change pointRelations b i + (n : ℤ) * w i = z i
    rw [← hw]
    ring
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine ⟨reducePointCoefficients n a, ?_⟩
    have hb : reducePointCoefficients n (((n : ℤ) • (LinearMap.id :
        (I → ℤ) →ₗ[ℤ] (I → ℤ))) b) = 0 := by
      funext i
      change ((↑((n : ℤ) * b i) : ZMod n)) = 0
      simp [Int.cast_mul]
    rw [map_add, reduce_pointRelations, hb, add_zero]

/-- Coordinatewise reduction gives the same point cokernel over the integers
with both sets of relations and over the cyclic ring with the multiplicity
relations alone. -/
noncomputable def integralPointEquivCyclic (n : ℕ) :
    ((I → ℤ) ⧸ integralPointRelations n) ≃ₗ[ℤ] CyclicPointCokernel n I :=
  (Submodule.quotEquivOfEq _ _ (reducePointClass_ker n).symm).trans
    ((reducePointClass n).quotKerEquivOfSurjective (reducePointClass_surjective n))

@[simp]
theorem integralPointEquivCyclic_apply (n : ℕ) (z : I → ℤ) :
    integralPointEquivCyclic n ((integralPointRelations n).mkQ z) =
      (range (pointRelations : (I → ZMod n) →ₗ[ZMod n] (I → ZMod n))).mkQ
        (reducePointCoefficients n z) := rfl


/-- An integral vector represents zero at the point exactly when its sum is divisible
by the degree and every coordinate difference is divisible by the gcd. -/
theorem integralPointQuotient_mk_eq_zero_iff (n : ℕ) (z : I → ℤ) :
    (integralPointRelations n).mkQ z = 0 ↔
      (n : ℤ) ∣ (∑ i, z i) ∧ ∀ i j, (n.gcd (Fintype.card I) : ℤ) ∣ z i - z j := by
  rw [← (integralPointEquivCyclic n).map_eq_zero_iff, integralPointEquivCyclic_apply,
    pointQuotient_mk_eq_zero_iff]
  have hsum : (∑ i, (z i : ZMod n)) = 0 ↔ (n : ℤ) ∣ (∑ i, z i) := by
    rw [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let reduce := ZMod.castHom (Nat.gcd_dvd_left n (Fintype.card I)) (ZMod (n.gcd (Fintype.card I)))
  have hdiff (i j : I) : reduce (z i : ZMod n) = reduce (z j : ZMod n) ↔
      (n.gcd (Fintype.card I) : ℤ) ∣ z i - z j := by
    rw [map_intCast, map_intCast, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ((∑ i, (z i : ZMod n)) = 0 ∧ ∀ i j,
    reduce (z i : ZMod n) = reduce (z j : ZMod n)) ↔ _
  simp only [hsum, hdiff]

end BoundaryComparison

#print axioms BoundaryComparison.integralPointEquivCyclic
#print axioms BoundaryComparison.integralPointEquivCyclic_apply
#print axioms BoundaryComparison.integralPointQuotient_mk_eq_zero_iff
