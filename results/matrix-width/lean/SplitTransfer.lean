import IdentityExtension
import Mathlib.Algebra.Central.Defs
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace Width.Division

open scoped TensorProduct

/-- Cited input: forward implication of Gille–Szamuely, Theorem 2.2.1. -/
structure GSInputs : Prop where
  split : ∀ (F : Type) [Field F] (D : Type) [DivisionRing D] [Algebra F D]
      [Algebra.IsCentral F D] [FiniteDimensional F D],
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : FiniteDimensional F L) (t : ℕ),
      0 < t ∧ Nonempty (L ⊗[F] D ≃ₐ[L] Matrix (Fin t) (Fin t) L)

theorem split_size {F L D : Type} [Field F] [Field L] [Algebra F L] [Ring D] [Algebra F D]
    [FiniteDimensional F D] {n t : ℕ} (hD : Module.finrank F D = n ^ 2)
    (e : L ⊗[F] D ≃ₐ[L] Matrix (Fin t) (Fin t) L) : t = n := by
  have h1 : Module.finrank L (L ⊗[F] D) = n ^ 2 := by
    rw [Module.finrank_baseChange, hD]
  have h2 : Module.finrank L (Matrix (Fin t) (Fin t) L) = t ^ 2 := by
    simp [Module.finrank_matrix, sq]
  have h3 := e.toLinearEquiv.finrank_eq
  rw [h1, h2] at h3
  exact (Nat.pow_left_injective two_ne_zero) h3.symm

/-- Matrices over an extension field `L` of `ℂ` have the identities of `MatrixN n`. -/
theorem PI_matrix_ext (L : Type) [Field L] [Algebra ℂ L] (n : ℕ) (p : Width.Poly ℂ) :
    PI (Matrix (Fin n) (Fin n) L) p ↔ PI (Challenge.MatrixN n) p := by
  rw [PI_congr (matrixEquivTensor (Fin n) ℂ L) p]
  exact (PI_extension_iff (F := ℂ) (A := Challenge.MatrixN n) (L := L) p).symm

/-- A finite-dimensional central division algebra `D` of degree `n` over a field
`F ⊇ ℂ` has exactly the polynomial identities of `n × n` complex matrices. -/
theorem PI_division_iff (G : GSInputs) {F D : Type} [Field F] [Algebra ℂ F]
    [DivisionRing D] [Algebra F D] [Algebra ℂ D] [IsScalarTower ℂ F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] {n : ℕ}
    (hD : Module.finrank F D = n ^ 2) :
    ∀ p, PI D p ↔ PI (Challenge.MatrixN n) p := by
  intro p
  obtain ⟨L, _, _, _, t, -, ⟨e⟩⟩ := G.split F D
  obtain rfl := split_size hD e
  let _ : Algebra ℂ L := ((algebraMap F L).comp (algebraMap ℂ F)).toAlgebra
  have : IsScalarTower ℂ F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [PI_extension_iff (F := F) (A := D) (L := L) p, PI_congr (e.restrictScalars ℂ) p]
  exact PI_matrix_ext L t p

/-- info: 'Width.Division.PI_division_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PI_division_iff

end Width.Division
