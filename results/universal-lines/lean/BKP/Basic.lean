import Mathlib

/-!
# Definitions for the Bárány–Kalai–Pór `d = 4` problem

Shared definitions.  The theorem is in `Endpoint.lean`, and `Challenge.lean` states it again
from Mathlib's definitions.
-/

open Matrix Filter Topology

namespace BKP

/-- Vectors of `ℝ⁴`. -/
abbrev V4 := Fin 4 → ℝ

/-- The determinant of the `4 × 4` matrix whose columns are `x₁, x₂, x₃, x₄`. -/
noncomputable def det4 (x₁ x₂ x₃ x₄ : V4) : ℝ :=
  Matrix.det (Matrix.of fun i j => ![x₁, x₂, x₃, x₄] j i)

/-- The three heights `hᵢ = det [a tᵢ, v t₁, v t₂, v t₃]` of the lines at `t₁, t₂, t₃`. -/
noncomputable def heights (a v : ℝ → V4) (t₁ t₂ t₃ : ℝ) : Fin 3 → ℝ :=
  fun i => det4 (a (![t₁, t₂, t₃] i)) (v t₁) (v t₂) (v t₃)

/-- The heights are strictly increasing along `σ`: general position and type `σ`. -/
def HasType (h : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) : Prop :=
  h (σ 0) < h (σ 1) ∧ h (σ 1) < h (σ 2)

/-- `(a, v)` is universal of type `σ` on `I`. -/
def Universal (I : Set ℝ) (a v : ℝ → V4) (σ : Equiv.Perm (Fin 3)) : Prop :=
  ∀ t₁ ∈ I, ∀ t₂ ∈ I, ∀ t₃ ∈ I, t₁ < t₂ → t₂ < t₃ → HasType (heights a v t₁ t₂ t₃) σ

/-- The trivial types: the identity and the reversal `321`. -/
def IsTrivialType (σ : Equiv.Perm (Fin 3)) : Prop :=
  σ = 1 ∨ σ = Equiv.swap 0 2

/-- `φ_{s,t}(x) = det [a t - a s, v s, v t, x]`. -/
noncomputable def phi (a v : ℝ → V4) (s t : ℝ) (x : V4) : ℝ :=
  det4 (a t - a s) (v s) (v t) x

/-- The normal form (★). -/
def Star (I : Set ℝ) (a v : ℝ → V4) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, ∀ r ∈ I, s < t → r ≠ s → r ≠ t →
    (r < t → 0 < phi a v s t (v r)) ∧ (t < r → phi a v s t (v r) < 0)

/-- Directions at four distinct parameters are linearly independent. -/
def FourIndep (I : Set ℝ) (v : ℝ → V4) : Prop :=
  ∀ t₁ ∈ I, ∀ t₂ ∈ I, ∀ t₃ ∈ I, ∀ t₄ ∈ I,
    t₁ ≠ t₂ → t₁ ≠ t₃ → t₁ ≠ t₄ → t₂ ≠ t₃ → t₂ ≠ t₄ → t₃ ≠ t₄ →
    det4 (v t₁) (v t₂) (v t₃) (v t₄) ≠ 0

/-- Orthogonal projection of `v r` onto `(v s)ᗮ` (dot product of `ℝ⁴`). -/
noncomputable def proj (v : ℝ → V4) (s r : ℝ) : V4 :=
  v r - ((v r ⬝ᵥ v s) / (v s ⬝ᵥ v s)) • v s

/-- The Euclidean unit vector of `proj v s r`, written `n_s(r)` below. -/
noncomputable def unitDir (v : ℝ → V4) (s r : ℝ) : V4 :=
  (Real.sqrt (proj v s r ⬝ᵥ proj v s r))⁻¹ • proj v s r

/-- `s` is a smooth point of the direction curve with tangent `k`: the one-sided limits of
`n_s(r)` are `k` from the right and `-k` from the left. -/
def SmoothAt (v : ℝ → V4) (s : ℝ) (k : V4) : Prop :=
  Tendsto (unitDir v s) (𝓝[>] s) (𝓝 k) ∧ Tendsto (unitDir v s) (𝓝[<] s) (𝓝 (-k))

/-- Unit vector of a plane vector (used in the planar lemma). -/
noncomputable def unit2 (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (Real.sqrt (y ⬝ᵥ y))⁻¹ • y

/-- Orientation `det (Y - X, Z - X)` of a plane triangle. -/
def orient (X Y Z : Fin 2 → ℝ) : ℝ :=
  (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)

/-- Smooth point of a plane curve: right tangent `k`, left tangent `-k`. -/
def PlanarSmoothAt (X : ℝ → Fin 2 → ℝ) (t : ℝ) (k : Fin 2 → ℝ) : Prop :=
  Tendsto (fun r => unit2 (X r - X t)) (𝓝[>] t) (𝓝 k) ∧
    Tendsto (fun r => unit2 (X r - X t)) (𝓝[<] t) (𝓝 (-k))

end BKP
