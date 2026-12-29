import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! Scottish Book 115. Both spaces are in dimension three, with two-sided orbits. -/

open Topology

namespace Scottish115

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S3 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

variable {X : Type*} [TopologicalSpace X]

/-- Every integer time is represented, with time zero allowed on either branch. -/
def fullOrbit (f : X ≃ₜ X) (x : X) : Set X :=
  {y | ∃ n : ℕ, (f : X → X)^[n] x = y ∨ (f.symm : X → X)^[n] x = y}

def HasMinimal (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : X ≃ₜ X, ∀ x, Dense (fullOrbit f x)

def Claim : Prop := HasMinimal E3 ∧ HasMinimal {x : E3 // x ≠ 0}

/-- A punctured witness and an ambient witness with the same action there. -/
def Extension : Prop :=
  ∃ g : E3 ≃ₜ E3, g 0 = 0 ∧ (∀ x, x ≠ 0 → Dense (fullOrbit g x)) ∧
    ∃ f : {x : E3 // x ≠ 0} ≃ₜ {x : E3 // x ≠ 0},
      (∀ x, (f x).val = g x.val) ∧ ∀ x, Dense (fullOrbit f x)

/-- The choice p = q encodes a single marked point. -/
def SphereClaim : Prop :=
  ∀ p q : S3, ∃ g : S3 ≃ₜ S3, g p = p ∧ g q = q ∧
    ∀ x, x ≠ p → x ≠ q → Dense (fullOrbit g x)

end Scottish115
