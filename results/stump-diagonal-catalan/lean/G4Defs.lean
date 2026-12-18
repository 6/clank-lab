import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! G₄ in the coordinates of the paper. The four generators are ordered
x₀,x₁,y₀,y₁. On x the matrices are inverse transposes, on y they are
the displayed matrices themselves. -/
noncomputable section
namespace Stump
open MvPolynomial
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev P := MvPolynomial (Fin 4) ℂ
abbrev R := MvPolynomial (Fin 2) ℂ
def Root (z : ℂ) : Prop := z^2 + z + 1 = 0
def S (z : ℂ) : Mat := !![z, 1; 0, 1]
def T (z : ℂ) : Mat := !![1, 0; -z, z]
def G4 (z : ℂ) : Submonoid Mat := Submonoid.closure {S z, T z}

def sx (z : ℂ) : R →ₐ[ℂ] R :=
  aeval ![C (z^2) * (X 0 - X 1), X 1]
def tx (z : ℂ) : R →ₐ[ℂ] R :=
  aeval ![X 0, X 0 + C (z^2) * X 1]
def sAct (z : ℂ) : P →ₐ[ℂ] P :=
  aeval ![C (z^2) * (X 0 - X 1), X 1, C z * X 2, X 2 + X 3]
def tAct (z : ℂ) : P →ₐ[ℂ] P :=
  aeval ![X 0, X 0 + C (z^2) * X 1, X 2 - C z * X 3, C z * X 3]

def positive (z : ℂ) (p : P) : Prop :=
  sAct z p = p ∧ tAct z p = p ∧ constantCoeff p = 0
def hilbertIdeal (z : ℂ) : Ideal P := Ideal.span {p | positive z p}
abbrev DR (z : ℂ) := P ⧸ hilbertIdeal z

def BasicDegrees (z : ℂ) : Prop :=
  ∃ f g : R, f.IsHomogeneous 4 ∧ g.IsHomogeneous 6 ∧
    Function.Injective (aeval ![f,g] : R →ₐ[ℂ] R) ∧
    ∀ p : R, (sx z p = p ∧ tx z p = p) ↔
      ∃ q : R, (aeval ![f,g] : R →ₐ[ℂ] R) q = p

def GroupFacts (z : ℂ) : Prop :=
  Finite (G4 z) ∧ Nat.card (G4 z) = 24 ∧
  (∀ g ∈ G4 z, IsUnit g) ∧
  (S z)^3 = 1 ∧ (T z)^3 = 1 ∧
  (S z).det = z ∧ (T z).det = z ∧ z ≠ 1 ∧
  (S z - 1).det = 0 ∧ (T z - 1).det = 0 ∧
  (S z * T z - T z * S z).det ≠ 0
end Stump
