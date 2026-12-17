import Mathlib.Algebra.Central.Defs
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Module

namespace Width.Division

open Polynomial

variable {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D]

omit [Algebra.IsCentral K D] in
/-- A noncentral element has minimal polynomial of degree at least two. -/
theorem two_le_natDegree_minpoly {x : D} (hx : x ∉ Set.center D) :
    2 ≤ (minpoly K x).natDegree := by
  rw [minpoly.two_le_natDegree_iff (IsIntegral.of_finite K x)]
  rintro ⟨k, rfl⟩
  exact hx (Set.algebraMap_mem_center k)

/-- Completing the square: a quadratic minimal polynomial over a field of
characteristic zero gives a noncentral element with central square. -/
theorem exists_noncentral_sq_mem_center [CharZero K] {x : D}
    (hx : (minpoly K x).natDegree = 2) :
    ∃ y : D, y ∉ Set.center D ∧ y ^ 2 ∈ Set.center D := by
  have hmon : (minpoly K x).Monic := minpoly.monic (IsIntegral.of_finite K x)
  set b := (minpoly K x).coeff 1
  set c := (minpoly K x).coeff 0
  have h2 : (minpoly K x).coeff 2 = 1 := by
    simpa [hx] using hmon.coeff_natDegree
  have hrel : c • (1 : D) + b • x + x ^ 2 = 0 := by
    have h := minpoly.aeval K x
    rw [aeval_eq_sum_range, hx] at h
    simpa [Finset.sum_range_succ, h2, b, c] using h
  have hsq : x ^ 2 = -(c • (1 : D)) - b • x := by
    rw [← sub_eq_zero, ← hrel]; abel
  refine ⟨x + (b / 2) • (1 : D), ?_, ?_⟩
  · intro hy
    have hxc : x ∈ Set.center D := by
      have h1 : (b / 2) • (1 : D) ∈ Set.center D := by
        rw [← Algebra.algebraMap_eq_smul_one]; exact Set.algebraMap_mem_center _
      have := (Subring.center D).sub_mem (show _ ∈ Subring.center D from hy)
        (show _ ∈ Subring.center D from h1)
      rw [add_sub_cancel_right] at this
      exact this
    have hbot : x ∈ (⊥ : Subalgebra K D) :=
      Algebra.IsCentral.out (Subalgebra.mem_center_iff.mpr fun z => ?_)
    · obtain ⟨k, hk⟩ := Algebra.mem_bot.mp hbot
      have h1 := (minpoly.natDegree_eq_one_iff (A := K) (x := x)).mpr ⟨k, hk⟩
      omega
    · exact ((Set.mem_center_iff.mp hxc).comm z).symm
  · have hy : (x + (b / 2) • (1 : D)) ^ 2 = ((b / 2) ^ 2 - c) • (1 : D) := by
      rw [sq, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        one_mul, mul_one, one_mul, smul_smul, ← sq, hsq]
      module
    rw [hy, ← Algebra.algebraMap_eq_smul_one]
    exact Set.algebraMap_mem_center _

end Width.Division
